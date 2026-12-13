import LogicUnity.Lanes.AstraA8.FrozenSupport
import LogicUnity.Lanes.AstraA8.CutRestriction

/-! The external images determine an upper bound on all later rows.
A return with the same map would need a row strictly below itself. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem CutEdge.caller (e : CutEdge y x) (nd : ¬TransGen (StepR rawStep) y.input x.input) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1 := by
  obtain ⟨t,W,q,o,D,Z,l,part,v,go,pre,c,_,cases⟩ := e
  obtain ⟨H,_,f,_⟩ := cases.resolve_left (fun h=>nd h.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,d,_⟩ := l
  refine ⟨W,q,d,.pre (.step .self go) (c.trans pre) y.test.target.starts,?_⟩
  rw [H,f]
  cases part with
  | copy hi =>
    have u := rowAt_last w
    have b := cuts u
    have h : hd q≤cutLo q := head_le_cut u.increasing u.step_fits
    have len : (copyOp W q).H.length=cutLo q-1 := by
      change (W.take _).length=_;rw [List.length_take];omega
    rw [len]
    exact ⟨hd q,head_mem u,by omega,fun j l a=>act_old u (by omega) a (by omega)⟩
  | @rep p i j k S lo eq =>
    rw [eq] at w ⊢
    have u := rowAt_last w
    have lt : p<W.length+1 := by
      have t := fromEnd_strict u.increasing (by decide : 0<2) (by decide : 2<3) u.nontrivial
      rw [u.own] at t
      exact t
    refine ⟨p,by simp,?_,?_⟩
    · change p≤(W.take (p-1)).length+1
      rw [List.length_take];omega
    intro i l a
    change i≤(W.take (p-1)).length at l
    change p≤sh ((W.take (p-1)).length+1) _ i at a
    rw [sh,if_pos (by omega)] at a
    rw [List.length_take] at l
    omega

theorem Switch.caller (e : Switch y x) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1 := by
  obtain ⟨z,p,d,nd⟩ := e
  obtain ⟨W,q,u,v,a⟩ := d.caller nd
  refine ⟨W,q,Below.chain ?_ u,v,a⟩
  clear * - p
  induction p with
  | refl => exact .self
  | tail _ a ih => exact Below.chain a.1.below ih

theorem Growth.caller (e : Growth y x) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1 := by
  have path := e.1
  clear e
  induction path with
  | single h => exact h.caller
  | tail _ d ih =>
    obtain ⟨W,q,u,v,a⟩ := ih
    exact ⟨W,q,Below.chain d.below u,v,a⟩

def Uses (x : Checked) (i : ℕ) := ∃ r∈x.arg, i∈r.1

theorem Checked.frozen (a : n∈q.1) (le : n≤x.op.K.length)
    (cap : ∀ i, i≤x.op.H.length → Uses x i → n≤x.op.f i →
      n<x.op.f i ∧ x.op.f i∈q.1) : BoundedTail x.op.K.length q x.output := by
  rw [BoundedTail,BoundedFrom,Checked.output,Op.out,List.drop_left]
  intro r m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  have prop (b) (mb : b∈(mapRow x.op.f t).1) (lo : n≤b) (l : b≤x.op.K.length) :
      n<b ∧ b∈q.1 := by
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mb
    apply cap i _ ⟨t,mt,mi⟩ lo
    by_contra! h
    rw [x.test.ren.shift _ h] at l
    omega
  exact ⟨n,a,le,fun m=>(prop _ m le_rfl le).1.false,
    fun b mb d e=>(prop b mb d.le e).2⟩

theorem Checked.break_bound (bad : ¬A y.output)
    (d : Below x.output (W++[q])) (v : Below (W++[q]) y.output) :
    ¬BoundedTail x.op.K.length q x.output := by
  intro h
  have s := Below.six x.six d
  have no : ¬A (W++[q]) := fun ok=>bad (below_rank s.1 s.2.1 ok v).2.2.1
  have pre : x.op.K<+:x.output := List.prefix_append ..
  have lt := (Below.live x.six pre x.test.start d no).2.2.1
  exact Lower.irrefl ((h.below x.six pre x.test.start d no).last (by simp at lt;omega))

theorem FixedCut.changed (e : FixedCut y x) (bad : ¬A y.output) :
    ∃ i, i≤x.op.H.length ∧ Uses x i ∧ x.op.f i≠y.op.f i := by
  obtain ⟨W,q,d,v,a,m,l,h⟩ := e.1.caller
  have eq := e.2.2.2.1
  have len := e.1.2.1.length_le
  rw [Checked.input,List.length_append] at len
  obtain ⟨t,mt,_⟩ := e.2.1.1
  have pos := List.length_pos_of_mem mt
  rw [←eq] at l h
  by_contra! same
  apply Checked.break_bound bad d v
  exact Checked.frozen m (by omega) fun i le u=>by rw [same i le u];exact h i le

theorem Stationary.paid (e : Stationary y x) : A y.output := by
  by_contra bad
  obtain ⟨i,l,_,ne⟩ := e.1.1.changed bad
  exact ne (e.2 i l)

theorem stationary_wf : WellFounded Stationary := by
  constructor
  intro x
  refine .intro _ fun y e=>?_
  have a := acc_transGen_iff.mpr (Checked.switch_iff.mpr e.paid)
  clear e
  induction a with
  | intro _ _ ih => exact .intro _ fun _ d=>ih _ d.1.1.1.1

theorem after_stationary : LateClosure Six ↔
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote := by
  rw [separated_iff,and_iff_right stationary_wf]

#print axioms CutEdge.caller
#print axioms Switch.caller
#print axioms Growth.caller
#print axioms Checked.frozen
#print axioms Checked.break_bound
#print axioms FixedCut.changed
#print axioms Stationary.paid
#print axioms stationary_wf
#print axioms after_stationary
end LogicUnity.Lanes.AstraA8.Transform
