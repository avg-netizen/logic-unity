import LogicUnity.Lanes.AstraA8.SupplierCut

/-! Transport a source-only condition through the actual inner insertion.
The high-head descent uses the old Earlier bound throughout. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}


variable {j : ℕ}

theorem Light.insert (h : Light j W) (v : Valid W) (lo : 4<c) (l : c≤j)
    (i : Insert c W e K) : Light (j+e) K := by
  have tail := congrArg (List.drop (j-c)) i.tailEq
  rw [List.drop_drop,←List.map_drop,List.drop_drop,
    show c+e-1+(j-c)=j+e-1 by omega,show c-1+(j-c)=j-1 by omega] at tail
  unfold Light
  rw [tail]
  intro y m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have F := shift_ren (by omega : 3≤c) e
  rw [F.src _ trivial,F.head]
  intro lt
  have low := h _ mz (by unfold sh at lt;split at lt <;> omega)
  have hs := hd_src (row_mem v (List.mem_of_mem_drop mz)).choose_spec
  have bound : src z≤4 := by unfold LowSource at low;omega
  rw [sh,if_pos (by omega),sh,if_pos (by omega)]
  simpa [mapRow] using low

theorem Light.link (h : Light p o.K) (v : Test o V) (l : Link o V t W q)
    (le : p≤o.K.length) (gap : ∀ x,o.S x → o.f x<p → o.f x<4) : Light p W := by
  obtain ⟨B,rfl,d,valid,_⟩ := l.strict v
  unfold Light Op.out
  rw [List.drop_append_of_le_length (by omega)]
  intro y m g
  rcases List.mem_append.mp m with old|new
  · exact h _ old g
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
  left
  have u := (row_mem valid (List.mem_append_right _ mz)).choose_spec
  rw [v.ren.src _ (d _ mz _ (head_mem u))] at g ⊢
  exact gap _ (d _ mz _ (src_mem u)) g

theorem three_gap (v : Valid (W++[q])) (sz : q.1.length=6) (st : q.2=3)
    (hi : 3≤hd q) (one : OnlyLate q j) (jump : cutLo q<j)
    (ds : Dom q p) (low : p<cutLo q) (eq : act q p=j)
    {x : ℕ} (d : Dom q x) (lt : x<cutLo q) : act q x<hd q ∨ act q x=j := by
  have a := rowAt_last v
  have mem := (before_jump v hi one jump ds low eq).1
  have first (y : ℕ) (my : y∈q.1) (ly : y<cutLo q) : y=hd q := by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem my
    rw [cutLo,fromEnd,sz,st,List.getD_eq_getElem _ _ (by omega)] at ly
    change q.1[k]<q.1[1] at ly
    have inc := List.pairwise_iff_getElem.mp a.increasing
    rcases lt_trichotomy k 1 with small|same|big
    · rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega)]
      congr;omega
    · subst k;omega
    have := inc 1 k (by omega) hk big
    omega
  by_cases small : x<hd q
  · left
    have b := cuts a
    rw [act_eq a (x:=x) (y:=x) (by
      unfold apEntry;erw [if_neg (show ¬cutHi q<x by omega),if_pos small])]
    exact small
  have mx : x∈q.1 := by
    obtain ⟨_,h⟩ := d lt
    have := cuts a
    unfold apEntry at h
    erw [if_neg (show ¬cutHi q<x by omega),if_neg small,if_pos lt] at h
    split at h
    · assumption
    contradiction
  right
  rwa [show x=p from (first x mx lt).trans (first p mem low).symm]

/-- Keep the particular failed insertion above the old context. -/
def BrokenShift (X W : Pat) (p : ℕ) : Prop :=
  ∃ d K, Insert p W d K ∧ Six K ∧ A (K.take (p+d-1)) ∧ ¬A K ∧
    ∃ a, Trial X (K.take (p+d-1)) (K.drop (p+d-1)) a ∧ ¬Acc JumpRequest a

theorem Link.rigid_shift (v : Test o V) (l : Link o V t W q)
    (cross : o.K.length<p) (le : p≤W.length) (n : ¬Flex p W) :
    BrokenShift (o.H++V) W p := by
  unfold Flex at n
  push Not at n
  obtain ⟨d,K,i,s,ak,no⟩ := n
  have h := l.interval v cross le i
  have len := i.len
  have pc : Piece (o.H++V) (K.take (p+d-1)).length (K.drop (p+d-1)) := by
    rw [List.length_take,min_eq_left (by omega)]
    exact h
  obtain ⟨a,test⟩ := pc.trial (by simpa using s) ak
  exact ⟨d,K,i,s,ak,no,a,test,fun ok=>no (by simpa using (trial_iff test).mp ok)⟩

theorem Failure.light_inner (f : Failure W q) (hi : 3≤hd q)
    (size : q.1.length=6) (st : q.2=3) (head : hd q≤4) (low : 4<cutLo q)
    (flex : Flex (cutLo q) W)
    (light : ∀ j, OnlyLate q j → cutHi q≤j → j≤W.length → Light j W) :
    hd q=4 ∧ ∃ j e L D z Y u, OnlyLate q j ∧ cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧ Link a D z Y u ∧ src u=j+e ∧ Failure Y u ∧
      Flex (cutLo q+e) Y ∧ Light (j+e) Y ∧ Flex (j+e) Y ∧
      hd u=3 ∧ u.1.length=6 ∧ 4<cutLo u ∧ L.length<cutHi u ∧
      TransGen (StepR rawStep) (a.H++D) W ∧
      ∃ d k n, u=([3,j+e,d,k,n,n+1],3) ∧ ¬Light k Y ∧ ¬Flex k Y ∧
        BrokenShift (a.H++D) Y k ∧ BrokenShift W Y k := by
  obtain ⟨j,e,L,D,z,Y,u,one,b,le,i,test,path,next,eq,_,_,lowz,jump,_,fl,bad⟩ :=
    inner f hi size earlier_four head low flex
  have bd := cuts (rowAt_last f.six.1)
  have len := i.len
  have dz : Dom q (src z) := test.supported _ next.1 _ (src_mem
    (row_mem test.valid (List.mem_append_right _ next.1)).choose_spec)
  let a := relocate (copyOp W q) (cutLo q) e L
  have gap (x : ℕ) (sx : a.S x) : a.f x<hd q ∨ a.f x=j+e ∨ L.length<a.f x := by
    change sh (cutLo q) e (act q x)<hd q ∨ sh (cutLo q) e (act q x)=j+e ∨
      L.length<sh (cutLo q) e (act q x)
    by_cases lt : x<cutLo q
    · rcases three_gap f.six.1 size st hi one (by omega) dz lowz jump sx lt with sm|tie
      · rw [sh,if_pos (by omega)];omega
      rw [tie,sh,if_neg (by omega)];omega
    rw [(act_ren (rowAt_last f.six.1) hi).shift _ (by omega),sh,if_neg (by omega)]
    omega
  have down : TransGen (StepR rawStep) (a.H++D) W := by
    have before := f.copy_source_strict hi (by omega)
    rcases reflTransGen_iff_eq_or_transGen.mp path with same|lt
    · simpa only [same] using before
    exact lt.trans before
  have old := (light j one b le).insert f.pre low (by omega) i
  have after := Light.link (o:=a) old test next (by change j+e≤L.length;omega)
    (fun x m _=>by have := gap x m;omega)
  have ly : L.length≤Y.length := next.data.1.length_le
  have fy := after.flex (six_closed.pre bad.six (List.prefix_append ..) bad.pre.starts)
    bad.start (by omega) (by omega)
  have ims (x : ℕ) (m : x∈u.1) : x<hd q ∨ x=j+e ∨ L.length<x := by
    obtain ⟨x,d,rfl⟩ := next.image m
    exact gap _ d
  have vu := rowAt_last bad.six.1
  have hu := ims _ (head_mem vu)
  have hs := hd_src vu
  have nt := vu.nontrivial
  have cap := bad.six.2.2 u (by simp)
  have ns : ¬SmallExit (j+e) (src u) (hd u) u.1.length := fy.no_small (by omega) bad
  unfold SmallExit at ns
  have h3 : hd u=3 := by omega
  have len6 : u.1.length=6 := by
    by_contra ne
    by_cases tri : u.1.length=3
    · have a := Five.short_step vu (by omega)
      rw [src,if_neg (by omega),cutLo,a,fromEnd,tri] at eq
      have : hd u=j+e := by rwa [hd,head_getD]
      omega
    obtain ⟨_,n⟩ := (bad.nice.resolve_left (by rintro ⟨_,_,rfl⟩;contradiction)).resolve_left
      (by rintro ⟨_,_,_,_,rfl⟩;contradiction)
    simp [suitable,show u.1.length=5 by omega] at n
  have se := eq
  rw [src,if_neg (by omega)] at se
  have bu := cuts vu
  have gu := ims (cutHi u) (end_mem (by omega) (by have := vu.step_fits;omega))
  have beyond : L.length<cutHi u := by omega
  refine ⟨by omega,_,_,_,_,_,_,_,one,b,le,i,test,next,eq,bad,fl,after,fy,h3,len6,
    by omega,by omega,down,?_⟩
  obtain ⟨r,k⟩ := u
  change r.length=6 at len6
  obtain ⟨w,x,y,t,n,m,rfl⟩ : ∃ w x y t n m,r=[w,x,y,t,n,m] := by
    rcases r with _|⟨w,_|⟨x,_|⟨y,_|⟨t,_|⟨n,_|⟨m,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at len6 ⊢
  change w=3 at h3
  subst w
  have mn : m=n+1 := by
    have own : n=Y.length+1 := vu.own
    rw [own];exact vu.next
  subst m
  have asc := vu.increasing
  simp [Increasing,List.pairwise_cons] at asc
  have step : StepAllowed 6 k := vu.step
  unfold StepAllowed at step
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · change y=j+e at se
    have := ims x (by simp)
    omega
  change x=j+e at se
  subst x
  have no : ¬Flex t Y := fun g=>bad.fail ((ranked_iff_acc bad.six.1).mp
    (three_jump_flex (c:=j+e) (d:=y) (n:=n) rfl bad.six
      ((ranked_iff_acc bad.pre).mpr bad.start) g))
  have cap : n=Y.length+1 := vu.own
  have up : L.length<y := beyond
  have failed := Link.rigid_shift (o:=a) test next (by change L.length<t;omega) (by omega) no
  refine ⟨y,t,n,rfl,fun h=>no (h.flex (six_closed.pre bad.six (List.prefix_append ..)
    bad.pre.starts) bad.start (by omega) (by omega)), no,failed,?_⟩
  obtain ⟨d,K,ins,s,ak,fail,b,tr,nr⟩ := failed
  exact ⟨d,K,ins,s,ak,fail,b,tr.rebase down,nr⟩

#print axioms Light.insert
#print axioms Light.link
#print axioms three_gap
#print axioms Link.rigid_shift
#print axioms Failure.light_inner
end LogicUnity.Lanes.AstraA8.Transform
