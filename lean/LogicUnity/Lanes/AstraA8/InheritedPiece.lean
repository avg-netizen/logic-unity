import LogicUnity.Lanes.AstraA8.Split
import LogicUnity.Lanes.AstraA8.Marked

/-! The retained suffix of a crossing insertion has an actual ranked source.
The two resulting trials keep different source bounds: the preceding link's
input, or the preceding ranked target prefix. No failure is asserted to exist. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}

/-- Change only the bound on the source of a trial. The operator and its
unique tested input remain the same. -/
theorem Trial.rebase (s : Trial U K V a) (lt : TransGen (StepR rawStep) U P) :
    Trial P K V a := by
  obtain ⟨D,v,k,out,down,only⟩ := s
  exact ⟨D,v,k,out,down.trans lt,only⟩

/-- With a later cut inside the ranked prefix, the input of its copy operator
is a proper prefix of that prefix, hence a strict literal descendant. -/
theorem Failure.copy_source_strict (f : Failure T r) (hi : 3≤hd r)
    (bound : cutHi r≤T.length) :
    TransGen (StepR rawStep) ((copyOp T r).H++spanRows T r) T := by
  have u := rowAt_last f.six.1
  have b := cuts u
  have lo : 3≤cutLo r := hi.trans (head_le_cut u.increasing u.step_fits)
  have eq : (copyOp T r).H++spanRows T r=T.take (cutHi r-1) := by
    change T.take (cutLo r-1)++(T.drop (cutLo r-1)).take (cutHi r-cutLo r)=_
    rw [←List.take_add]
    congr 1
    omega
  rw [eq]
  have basePre : base<+:T.take (cutHi r-1) :=
    List.prefix_of_prefix_length_le f.pre.starts (List.take_prefix ..) (by
      rw [List.length_take]
      change 2≤_
      omega)
  exact earlier f.pre (clean_pre f.six.2.1 (List.prefix_append ..)) f.start
    basePre (List.take_prefix ..) (by rw [List.length_take];omega)

/-- A certified suffix stays certified after another insertion at or beyond
its cut. The source bound U is unchanged, and the new suffix omits inserted
rows. This does not assert preservation of the other failure hypotheses. -/
theorem Piece.reinsert (s : Piece U n (T.drop n)) (cut : n+1≤p)
    (bound : p≤T.length) (i : Insert p T d K) :
    Piece U (p+d-1) (K.drop (p+d-1)) := by
  have lower : 2≤n := by
    obtain ⟨H,D,S,f,F,_⟩ := s
    exact F.baseLen.trans F.le
  have cropped := s.drop (p-1-n) (by rw [List.length_drop];omega)
  have eq : n+(p-1-n)=p-1 := by omega
  rw [List.drop_drop,eq] at cropped
  have shifted := cropped.shift (p:=p) (by omega) (by omega) d
  rw [i.tailEq]
  convert shifted using 1 <;> omega

/-- The insertion point and the inherited suffix's first address need not
coincide. Insertion may occur inside the old context, provided the extracted
suffix begins beyond that context. -/
theorem Link.shifted_interval (v : Test o V) (l : Link o V t T r)
    (pos : 3≤c) (cut : c≤p) (cross : o.K.length<p) (bound : p≤T.length)
    (i : Insert c T d K) :
    Piece (o.H++V) (p+d-1) (K.drop (p+d-1)) := by
  have tail : K.drop (p+d-1)=(T.drop (p-1)).map (mapRow (sh c d)) := by
    have h := congrArg (List.drop (p-c)) i.tailEq
    rw [List.drop_drop,←List.map_drop,List.drop_drop] at h
    have left : c+d-1+(p-c)=p+d-1 := by omega
    have right : c-1+(p-c)=p-1 := by omega
    simpa only [left,right] using h
  obtain ⟨D,eq,s⟩ := l.piece v
  rw [eq,List.length_append] at bound
  have cropped := s.drop (p-1-o.K.length) (by omega)
  have shifted := cropped.shift pos (by omega) d
  rw [tail,eq,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
  convert shifted using 1 <;> omega

/-- A crossing insertion supplies the retained Piece required by two_sources.
Keep the actual marked successor, its whole trace, and both strict source
comparisons. The second alternative is rebased to the preceding ranked prefix
T, rather than left at the intermediate source of its relocated copy. -/
theorem Failure.inherited_sources (v : Test o V) (l : Link o V t T r)
    (f : Failure T r) (early : Earlier (src r)) (late : OnlyLate r p)
    (bound : cutHi r≤p) (le : p≤T.length) (flex : Flex p T)
    (cross : o.K.length<p) :
    ∃ d K B s W q, Insert p T d K ∧
      let a := relocate (copyOp T r) p d K
      Test a B ∧
      RawLiteralReach.Reaches ((copyOp T r).H++spanRows T r) (a.H++B) ∧
      Link a B s W q ∧ src q=p+d ∧ 3≤hd q ∧ q.1.length=6 ∧
      Supplier T r p s ∧ Flex (p+d) W ∧ Failure W q ∧
      Traced a (spanRows T r) B s W ∧
      hd q≤src r ∧ K.length<cutHi q ∧
      Piece (o.H++V) (cutLo q-1) (K.drop (cutLo q-1)) ∧
      TransGen (StepR rawStep) (a.H++B) T ∧
      let E := K.drop (cutLo q-1)
      let M := E.map (mapRow (act q))
      ∃ b, ¬Acc JumpRequest b ∧
        ((Trial (o.H++V) W M b ∧ Six (W++M)) ∨
         ∃ D, spanRows W q=E++D ∧
           Trial T (W++M) (D.map (mapRow (act q))) b ∧
           Six (W++M++D.map (mapRow (act q)))) := by
  obtain ⟨d,K,B,s,W,q,i,test,path,next,eq,hq,size,sup,flex',bad,trace⟩ :=
    f.traced early late bound le flex
  have hi := (f.wide early).1
  have u := rowAt_last f.six.1
  have cutsr := cuts u
  have len := i.len
  have srcCut : src r=cutLo r := if_neg (by omega)
  have newCut : cutLo q=p+d := by
    rwa [src,if_neg (by omega)] at eq
  have old : Piece (o.H++V) (cutLo q-1) (K.drop (cutLo q-1)) := by
    rw [newCut]
    exact l.interval v cross le i
  have gap := exit_gap (T:=T) (K:=K) (q:=q) u hi late bound le i.len
    (fun _ m=>next.image m)
  have ne : hd q≠p+d := by
    intro same
    have small := head_cut_short (rowAt_last bad.six.1) (same.trans newCut.symm)
    omega
  obtain ⟨head,up,_⟩ := bad.clean_gap (K:=K) (c:=cutLo r) next.data.1 eq
    (by omega) (by omega) gap hq ne
  have source : TransGen (StepR rawStep)
      ((relocate (copyOp T r) p d K).H++B) T := by
    have before := f.copy_source_strict hi (bound.trans le)
    rcases reflTransGen_iff_eq_or_transGen.mp path with same|down
    · simpa only [same] using before
    exact down.trans before
  obtain ⟨b,no,fromOld|⟨D,split,trial,six⟩⟩ :=
    two_sources bad hq test next (by change cutLo q≤K.length;omega) up old
  · exact ⟨d,K,B,s,W,q,i,test,path,next,eq,hq,size,sup,flex',bad,trace,
      by omega,up,old,source,b,no,.inl fromOld⟩
  exact ⟨d,K,B,s,W,q,i,test,path,next,eq,hq,size,sup,flex',bad,trace,
    by omega,up,old,source,b,no,.inr ⟨D,split,trial.rebase source,six⟩⟩

/-- The next inner insertion can be before the end of the old context.
Its new source is nevertheless beyond that context, so the actual retained
suffix has provenance. If the selected exit has a high head, its copied
failure again splits into trials on the old input and on the ranked prefix W.
The returned Flex premise remains at the earlier insertion address. -/
theorem Failure.inner_sources (f : Failure W q) (hi : 3≤hd q)
    (size : q.1.length=6) (early : Earlier c) (head : hd q≤c)
    (low : c<cutLo q) (flex : Flex (cutLo q) W)
    (v : Test o B) (l : Link o B t W q) (up : o.K.length<cutHi q) :
    ∃ j e L D z Y u, OnlyLate q j ∧ cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧
      RawLiteralReach.Reaches ((copyOp W q).H++spanRows W q) (a.H++D) ∧
      Link a D z Y u ∧ src u=j+e ∧ Origin (spanRows W q) z ∧
      hd q≤src z ∧ src z<cutLo q ∧ act q (src z)=j ∧
      (∀ x∈u.1, x<hd q ∨ x=cutLo q+e ∨ x=j+e ∨ L.length<x) ∧
      Flex (cutLo q+e) Y ∧ Failure Y u ∧
      Piece (o.H++B) (j+e-1) (L.drop (j+e-1)) ∧
      TransGen (StepR rawStep) (a.H++D) W ∧
      (3≤hd u →
        let E := L.drop (cutLo u-1)
        let M := E.map (mapRow (act u))
        ∃ b, ¬Acc JumpRequest b ∧
          ((Trial (o.H++B) Y M b ∧ Six (Y++M)) ∨
           ∃ C, spanRows Y u=E++C ∧
             Trial W (Y++M) (C.map (mapRow (act u))) b ∧
             Six (Y++M++C.map (mapRow (act u))))) := by
  obtain ⟨j,e,L,D,z,Y,u,one,bound,le,i,test,path,next,eq,origin,hs,small,acteq,
    images,flex',bad⟩ := inner f hi size early head low flex
  have cutsq := cuts (rowAt_last f.six.1)
  have old := l.shifted_interval v (by omega : 3≤cutLo q) (by omega : cutLo q≤j)
    (by omega : o.K.length<j) le i
  have source : TransGen (StepR rawStep)
      ((relocate (copyOp W q) (cutLo q) e L).H++D) W := by
    have before := f.copy_source_strict hi (bound.trans le)
    rcases reflTransGen_iff_eq_or_transGen.mp path with same|down
    · simpa only [same] using before
    exact down.trans before
  refine ⟨j,e,L,D,z,Y,u,one,bound,le,i,test,path,next,eq,origin,hs,small,acteq,
    images,flex',bad,old,source,?_⟩
  intro hu
  have newCut : cutLo u=j+e := by rwa [src,if_neg (by omega)] at eq
  have vu := rowAt_last bad.six.1
  have cutsu := cuts vu
  have gap := images (cutHi u) (end_mem (by omega) (by have := vu.step_fits;omega))
  have len := i.len
  have inherited : Piece (o.H++B) (cutLo u-1) (L.drop (cutLo u-1)) := by
    simpa only [newCut] using old
  obtain ⟨b,no,fromOld|⟨C,split,trial,six⟩⟩ :=
    two_sources bad hu test next (by change cutLo u≤L.length;omega)
      (by change L.length<cutHi u;omega) inherited
  · exact ⟨b,no,.inl fromOld⟩
  exact ⟨b,no,.inr ⟨C,split,trial.rebase source,six⟩⟩

#print axioms Trial.rebase
#print axioms Failure.copy_source_strict
#print axioms Piece.reinsert
#print axioms Link.shifted_interval
#print axioms Failure.inherited_sources
#print axioms Failure.inner_sources
end LogicUnity.Lanes.AstraA8.Transform
