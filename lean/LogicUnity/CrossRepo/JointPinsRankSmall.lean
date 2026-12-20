import LogicUnity.CrossRepo.JointPinsRankAction

/-!
# Small initial segments of a critical rank

A point below the first moved level is fixed by rank induction.
The critical level is a limit, and no earlier level can map onto the
indices below it. The proof transports a bounded graph of the putative
surjection and asks for the old critical level in its image.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a b : (horizon ho).Arrow}
variable {i j d g : Set.Iio o} {x y c : Space o}

abbrev Cut (i : Set.Iio o) := {x : Space o // objMem x (levels o i)}

theorem level_lt : objMem (levels o i) (levels o j) ↔ i < j :=
  vonNeumann_mem_vonNeumann_iff

theorem rank_lt : objMem x (levels o i) ↔ x.val.rank < i.val := mem_vonNeumann

theorem Strong.below (_h : Strong a.val) (v : i < firstMove a) :
    a.val (levels o i) = levels o i := by
  change a.val ((horizon ho).point i) = (horizon ho).point i
  rw [←point_index,earlier a v]

theorem Strong.below_obj (h : Strong a.val) (v : objMem x (levels o (firstMove a))) :
    a.val x = x :=
  h.fix fun i r => h.below (show i.val < (firstMove a).val from r.trans_lt (rank_lt.mp v))

theorem Strong.change (_h : Strong a.val) :
    a.val (levels o (firstMove a)) ≠ levels o (firstMove a) := by
  change a.val ((horizon ho).point (firstMove a)) ≠ (horizon ho).point (firstMove a)
  rw [←point_index]
  exact (horizon ho).point.injective.ne (first_lt a).ne'

theorem Strong.prelimit (h : Strong a.val) : IsSuccPrelimit (firstMove a).val := by
  apply isSuccPrelimit_iff_succ_ne.mpr
  intro b e
  let i : Set.Iio o := ⟨b,(lt_succ b).trans (e.trans_lt (firstMove a).prop)⟩
  have u : i < firstMove a := (lt_succ b).trans_eq e
  have t : PowObj (levels o i) (levels o (firstMove a)) := by
    intro z
    rw [sub_iff]
    change z.val ∈ V_ (firstMove a).val ↔ z.val ⊆ V_ b
    rw [←e, succ_eq_add_one, vonNeumann_add_one, mem_powerset]
  have m : PowObj (a.val (levels o i)) (a.val (levels o (firstMove a))) :=
    (h.form (Form.power (0 : Fin 2) 1) ![levels o i, levels o (firstMove a)]).mp t
  rw [h.below u] at m
  exact h.change (pow_unique m t)

def CoversLevels (L : Universe o) (d g c : Space o) :=
  ∀ z, belongs L z → objMem z g → ∃ x, objMem x d ∧ read c x = z

theorem Form.coversLevels (l : J) (d g c : I) :
    Form (o := o) (fun x y => CoversLevels (y l) (x d) (x g) (x c)) := by
  unfold CoversLevels
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.member _ _) (Form.value _ _ _)

theorem Strong.omits (h : Strong a.val) (u : i < firstMove a)
    (r : ∀ x, objMem x (levels o i) → objMem (read c x) (levels o (firstMove a))) :
    ¬ CoversLevels (hierarchy o) (levels o i) (levels o (firstMove a)) c := by
  intro t
  let p := levels o (firstMove a)
  have z : objMem p (a.val p) := by
    change (horizon ho).inside ((horizon ho).point (firstMove a))
      (a.val ((horizon ho).point (firstMove a)))
    rw [←point_index,(horizon ho).ordinal]
    exact first_lt a
  have w : CoversLevels (hierarchy o) (a.val (levels o i)) (a.val p) (a.val c) :=
    (h.form (Form.coversLevels () (0 : Fin 3) 1 2) ![levels o i,p,c]).mp t
  rw [h.below u] at w
  obtain ⟨x,b,e⟩ := w p (in_hierarchy.mpr ⟨_,rfl⟩) z
  have fx : a.val x = x := h.below_obj (rank_lt.mpr ((rank_lt.mp b).trans u))
  have y : read (a.val c) (a.val x) = a.val (read c x) := Horizon.Logical.value a.prop.1 c x
  rw [fx,h.below_obj (r _ b)] at y
  have t' : objMem (read c x) p := r _ b
  rw [y.symm.trans e] at t'
  exact (lt_irrefl (firstMove a)) (level_lt.mp t')

theorem Strong.no_surjection (h : Strong a.val) (u : i < firstMove a)
    (f : Cut i → Set.Iio (firstMove a)) : ¬ Function.Surjective f := by
  classical
  let p := firstMove a
  let F := fun x : Space o => if t : objMem x (levels o i)
    then levels o (f ⟨x,t⟩).val else x
  have b (x) (t : objMem x (levels o i)) : objMem (F x) (levels o p) := by
    rw [show F x = levels o (f ⟨x,t⟩).val by simp [F,t] ]
    exact level_lt.mpr (f ⟨x,t⟩).prop
  obtain ⟨c,w⟩ := graph_code ho i p F b
  intro s
  apply h.omits (c:=c) u (fun x t => (w x t).symm ▸ b x t)
  intro z l t
  obtain ⟨j,rfl⟩ := in_hierarchy.mp l
  obtain ⟨x,e⟩ := s ⟨j,level_lt.mp t⟩
  exact ⟨x.val, x.prop, (w _ x.prop).trans (by simp [F,x.prop,e])⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.prelimit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.below_obj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.omits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.no_surjection
