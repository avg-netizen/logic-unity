import LogicUnity.Lanes.AstraA8.MovingRead
import LogicUnity.Lanes.AstraA8.FirstDifference

/-! A moving return ends at an actual wide copy. Its caller forces
a donor at every intermediate boundary of the old context. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem Switch.late_caller (e : Switch y x) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q := by
  obtain ⟨z,path,⟨t,W,q,o,D,Z,l,part,test,go,p,c,_,cases⟩,nd⟩ := e
  obtain ⟨H,K,f,arg,_⟩ := cases.resolve_left (fun h=>nd h.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,d,_⟩ := l
  have reach : Below x.output z.output := by
    clear * - path
    induction path with
    | refl => exact .self
    | tail _ a ih => exact Below.chain a.1.below ih
  rw [H] at li
  rw [H,f] at high
  cases part with
  | rep lo eq =>
    change _<sh (_+1) _ i at high
    rw [sh,if_pos (by exact Nat.lt_succ_of_le li)] at high
    omega
  | copy hi =>
    have u := rowAt_last w
    have b := cuts u
    have low : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
    have kw : y.op.K=W := K
    rw [kw]
    refine ⟨q,Below.chain reach d,.pre (.step .self go) (c.trans p) y.test.target.starts,
      hi,f,?_,?_⟩
    · rw [H]
      change (W.take _).length+1=_
      rw [List.length_take];omega
    rw [arg,show D=spanRows W q from test.allowed]
    exact List.take_prefix ..

theorem Growth.late_caller (e : Growth y x) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q := by
  have path := e.1
  clear e
  induction path with
  | single h => exact h.late_caller li high
  | tail _ d ih =>
    obtain ⟨q,u,v,a⟩ := ih
    exact ⟨q,Below.chain d.below u,v,a⟩

def Donors (x : Checked) (i : ℕ) (q : R) :=
  ∀ k, x.op.H.length+1≤k → k<x.op.f i →
    ∃ t∈x.op.K.drop k, ¬Lower k t q

theorem MovingName.donors (e : MovingName i y x) (bad : ¬A y.output)
    (d : Below x.output (y.op.K++[q])) (v : Below (y.op.K++[q]) y.output)
    (m : n∈q.1) (sm : n≤x.op.H.length+1)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    Donors x i q := by
  intro k lo lt
  have b := (e.used bad).2
  have init := e.initial lt (by omega) m sm lo h
  have pre : x.op.K<+:x.output := List.prefix_append ..
  have s := Below.six x.six d
  have no : ¬A (y.op.K++[q]) := fun ok=>bad (below_rank s.1 s.2.1 ok v).2.2.1
  by_contra! all
  let K := x.op.K.take k
  have len : K.length=k := by rw [List.length_take];omega
  have start : BoundedTail K.length q x.output := by
    rw [len]
    intro t mt
    rw [Checked.output,Op.out,List.drop_append_of_le_length (by omega)] at mt
    rcases List.mem_append.mp mt with a|a
    · exact all _ a
    apply init
    rw [Checked.output,Op.out,List.drop_left]
    exact a
  have pk : K<+:x.op.K := List.take_prefix ..
  have sk := six_closed.pre x.six pre x.test.right
  have ak := acc_pre sk.1 sk.2.1 x.test.start
    (List.prefix_of_prefix_length_le x.test.right pk (by
      have := x.test.ren.baseLen;change 2≤_;omega)) pk
  have l := e.1.1.1.2.2.2.1.length_le
  exact Lower.irrefl ((start.below x.six (pk.trans pre) ak d no).last (by omega))

def WideCaller (i : ℕ) (y : Checked) (q : R) :=
  Six (y.op.K++[q]) ∧ 3≤hd q ∧ q.1.length=6 ∧ Before q i ∧
  y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q ∧
  OnlyLate q (y.op.f i) ∧ cutHi q≤y.op.f i ∧ y.op.f i≤y.op.K.length

theorem MovingName.wide (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ q, WideCaller i y q ∧ Failure y.op.K q ∧ Below (y.op.K++[q]) y.output ∧
      SimpleRead x.output (y.op.K++[q]) x.op.K (x.op.f i) q ∧ Donors x i q := by
  have eq := e.1.1.2.2.2.1
  have li := e.2.1
  have high : y.op.H.length+1<y.op.f i := by
    have a := e.2.2.2.1
    have b := (e.used bad).2
    have c := e.2.2.1
    rw [x.out_len] at a
    rw [←eq];omega
  obtain ⟨q,d,v,hi,f,len,sub⟩ := e.1.1.1.late_caller (by rwa [←eq]) high
  have s := Below.six x.six d
  have u := rowAt_last s.1
  have no : ¬A (y.op.K++[q]) := fun ok=>bad (below_rank s.1 s.2.1 ok v).2.2.1
  have fail : Failure y.op.K q :=
    ⟨s.1.prefix y.test.right (List.prefix_append ..),s,y.test.start,no⟩
  have sm : hd q≤x.op.H.length+1 := by
    rw [eq,len];exact head_le_cut u.increasing u.step_fits
  have h (j) (lj : j≤y.op.H.length) (a : hd q≤y.op.f j) :
      hd q<y.op.f j ∧ y.op.f j∈q.1 := by
    rw [f] at a ⊢
    exact act_old u (by omega) a (by omega)
  refine ⟨q,?_,fail,v,e.read bad d v (head_mem u) sm h,e.donors bad d v (head_mem u) sm h⟩
  rw [len,f] at high
  rw [eq] at li
  have dom : Dom q i := by
    intro l
    unfold act at high
    rw [if_pos l] at high
    cases a : apEntry q.1 q.2 i with
    | none => rw [a] at high;exact False.elim (Nat.not_lt_zero _ high)
    | some z => exact ⟨z,rfl⟩
  have sz : q.1.length=6 := by
    have w := s.2.2 q (by simp)
    have ns : suitable q.1=false := by
      rcases fail.nice with ⟨_,_,a⟩|⟨_,_,_,_,a⟩|a
      · rw [a] at hi;contradiction
      · rw [a] at hi;contradiction
      exact a.2
    by_contra ne
    have small : q.1.length≤4 := by
      by_contra! big
      simp [suitable,show q.1.length=5 by omega] at ns
    exact high.not_ge (Five.short_image u small dom (by omega))
  obtain ⟨p,one⟩ := six_only u sz
  rw [←one i dom (by omega) high] at one
  refine ⟨s,hi,sz,before_jump s.1 hi one high dom (by omega) rfl,f,len,sub,?_⟩
  rw [f]
  exact ⟨one,past u dom high,(act_ren u hi).low dom (by omega)⟩

#print axioms Switch.late_caller
#print axioms Growth.late_caller
#print axioms MovingName.donors
#print axioms MovingName.wide
end LogicUnity.Lanes.AstraA8.Transform
