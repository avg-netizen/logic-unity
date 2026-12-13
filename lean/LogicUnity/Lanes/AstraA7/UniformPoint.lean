import LogicUnity.Lanes.AstraA7.UniformLayer
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


def pointRow (h b c i j : ℕ) : R := ([h,b,c,i,j,j+1],3)

theorem point_copy {j : ℕ} {Z : Pat} (a : Safe h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[pointRow h b c i j])) (s : Stable (Z++[pointRow h b c i j])) :
    Branch (Z++[pointRow h b c i j]) (fun _=>Z++D.map (mapRow (action h b j i))) := by
  let r := pointRow h b c i j
  let f := action h b j i
  obtain ⟨T,rfl⟩ := pre
  let Z := U++D++T
  change Valid (Z++[r]) at v
  change Stable (Z++[r]) at s
  change Branch (Z++[r]) (fun _=>Z++D.map (mapRow f))
  have st := stable_prefix v s (List.prefix_append ..)
  have head : 3≤hd r := hh.le
  have span : spanRows Z r=D := by
    rw [spanRows,show cutLo r=b by rfl,show cutHi r=c by rfl]
    unfold Z
    rw [show b-1=U.length by omega,List.append_assoc,List.drop_left,
      show c-b=D.length by omega,List.take_left]
  have sub : U++D<+:Z++[r] := (List.prefix_append ..).trans (List.prefix_append ..)
  have pre : base<+:U++D := List.prefix_of_prefix_length_le v.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  have bounds := valid_suffix_bounds (v.prefix pre sub) (U:=U) (B:=D) rfl ad
  have ok (e) (he : e∈D) (x) (hx : x∈e.1) : apEntry r.1 r.2 x=some (f x) := by
    have bound : x≤c := by have := bounds _ he _ hx;omega
    have dom := (a _ he).1 _ hx
    rcases lt_trichotomy x h with lo|rfl|hi
    · simp [r,pointRow,apEntry,fromEnd,f,action,lo,show ¬c<x by omega]
    · simp [r,pointRow,apEntry,fromEnd,f,action,hb,show ¬c<x by omega]
    · simp [r,pointRow,apEntry,fromEnd,f,action,not_lt.mpr hi.le,show ¬c<x by omega,show ¬x<b by omega]
      omega
  have fit : Fits r (spanRows Z r) := by
    rw [span]
    exact fun e he x hx=>⟨_,ok _ he _ hx⟩
  have cp := copied_of_fits v head fit
  have m := Five.scheduled v st cp (by
    intro e he su mv
    rw [span] at he
    have z := (a _ he).2 su
    have lo : gapHi e<b := mv.2
    omega)
  have em : (spanRows Z r).map (mapRow (act r))=D.map (mapRow f) := by
    rw [span]
    apply List.map_congr_left
    intro e he
    exact Prod.ext (List.map_congr_left (fun x hx=>act_eq (rowAt_last v) (ok _ he _ hx))) rfl
  rw [em] at m
  have ca := high_case v head fit
  refine ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,?_⟩
  simp only [forall_const]
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by erw [moves,if_pos ca,m];rfl)


theorem Layer.point (x : Layer h b c i T) (ad : i+T.length=j) :
    Layer h b c i (T++[pointRow h b c i j]) := by
  have p := x.1
  refine ⟨by simp,fun f a D S eq l z t=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  have ci := a.ci
  have ij : f i+(tr f T).length=f j := by rw [tr_len,←a.add,ad]
  have fj := (a.inner (by omega : i<j)).lt
  have y := (z.get hh hb).1
  rw [tr_add,←List.append_assoc,show tr f [pointRow h b c i j]=
      [pointRow (f h) (f b) (f c) (f i) (f j)] by
    simp [tr,pointRow,mapRow,(a.after (by omega : i≤j)).add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact (x.2 _ a _ _ eq l z t).1 _ hr
    obtain rfl := List.mem_singleton.mp hr
    simp [pointRow,suitable];omega
  apply Live.step
  intro U u v s
  rw [←List.append_assoc] at v s
  have br := point_copy y hh hb u eq (Z:=U++(D++S++tr f T))
    (by rw [List.append_assoc D,←List.append_assoc];exact List.prefix_append ..) v s
  have k := (((x.map a).child (acted z hh hb (by omega) fj) ij).get t l).get z eq
  apply live_one _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,by simp only [List.append_assoc,tr],k⟩

def groupWord (k : ℕ) : Word := .root::List.replicate k (.ptr 3)
def groupRows (h b c k : ℕ) := rows h b c (c+1) (groupWord k)
def initialRows (h b k : ℕ) := pt h b :: cell h b (b+1) (groupWord k)

theorem group_layer (h b c k) : Layer h b c (c+1) (groupRows h b c k) := by
  induction k with
  | zero => exact root _ _ _ _
  | succ k ih =>
    have e : groupWord (k+1)=groupWord k++[.ptr 3] := by simp [groupWord,List.replicate_add]
    rw [groupRows,e,Frames.append,rows,rows]
    exact ih.point (by simp [groupRows])

theorem group_stem (h b c k) : Stem h b c (cell h b c (groupWord k)) :=
  (group_layer h b c k).get (key _ _ _) rfl

theorem initial_good (h b k) : Good h b (initialRows h b k) :=
  (group_stem h b (b+1) k).get (pointer _ _) rfl

theorem first_turn (m) : turn [.root,.ptr 3] 4 m=groupWord (2^(m+1)) := by
  suffices ∀ k,blocks 4 [.ptr 3] k=List.replicate k (.ptr 3) by
    change [.root]++blocks 4 [.ptr 3] (2^(m+1))=_
    rw [this];rfl
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks,ih,List.replicate_add];rfl

def head5 : Pat := Floor.F++[([0,1,2,3,5,6,7],3)]
def first (m : ℕ) := head5++initialRows 5 7 (2^(m+1))

theorem start_branch : Branch Floor.limit2 first := by
  apply limit_branch
  intro m
  have e := (Frames.point (w:=[.root,.ptr 3]) (p:=4) Frames.initial.1 (by decide) m).1
  rw [first_turn] at e
  exact e

theorem first_path (m) : Valid (first m) ∧ Stable (first m) ∧ Calls (first m) (Stages.startTape 2) := by
  have v : Valid (Stages.startTape 2) := valid_iff_syntax.mpr (by decide)
  have s : Stable (Stages.startTape 2) := stable_of_local (by decide)
  have r := moves_path Floor.controls.1
  have a : Calls (first m) (Stages.startTape 2) := (start_branch.call m).to_reflTransGen.trans r
  suffices ∀ T,Calls T (Stages.startTape 2) → Valid T ∧ Stable T from ⟨(this _ a).1,(this _ a).2,a⟩
  intro T path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v,s⟩
  | head e _ ih => exact ⟨raw_call_valid ih.1 e.choose_spec,raw_stable ih.1 ih.2 e⟩
#print axioms point_copy
#print axioms Layer.point
#print axioms group_layer
#print axioms group_stem
#print axioms initial_good
#print axioms first_turn
#print axioms start_branch
#print axioms first_path

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
