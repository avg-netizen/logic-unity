import LogicUnity.CrossRepo.PointerCoverFlow

/-!
# Iteration by a sum or product of ordinals
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow

theorem rep_map {f : K → K} (n : Order.IsNormal f) (l : Order.IsSuccLimit α) :
    rep x (f α) ≤ z ↔ ∀ i < α, rep x (f i) ≤ z := by
  constructor
  · exact fun u i h => (right x (n.monotone h.le)).trans u
  intro u
  apply (rep_le (n.map_isSuccLimit l)).mpr
  intro j h
  obtain ⟨i,p,q⟩ := (n.lt_iff_exists_lt l).mp h
  exact (right x q.le).trans (u _ p)

theorem rep_add (x : X) (a b : K) : rep x (a+b) = cat (rep x a) (rep x b) := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [add_zero,rep_zero,finish]
  | add_one b ih => rw [←add_assoc,rep_succ,ih,rep_succ x b,assoc]
  | limit b l ih =>
    apply le_antisymm
    · apply (rep_map (isNormal_add_right a) l).mpr
      intro i h
      exact (ih i h).le.trans (mono le_rfl (right x h.le))
    rw [rep_lim x l,cont,lim_le]
    exact fun i h => (ih i h).symm.le.trans (right _ (by exact (isNormal_add_right a).monotone h.le))

@[simp] theorem rep_e (a : K) : rep (e : X) a = e := by
  refine le_antisymm ?_ (bot _)
  induction a using Ordinal.limitRecOn with
  | zero => exact (rep_zero _).le
  | add_one a ih => rw [rep_succ,finish];exact ih
  | limit a l ih => exact (rep_le l).mpr ih

theorem rep_mul (x : X) (a b : K) : rep x (a*b) = rep (rep x a) b := by
  by_cases p : a=0
  · simp [p]
  induction b using Ordinal.limitRecOn with
  | zero => simp
  | add_one b ih => rw [mul_add,mul_one,rep_add,ih,rep_succ]
  | limit b l ih =>
    have n := isNormal_mul_right (show 0<a from pos_iff_ne_zero.mpr p)
    exact le_antisymm ((rep_map n l).mpr fun i h => (ih i h).le.trans (right _ h.le))
      ((rep_le l).mpr fun i h => (ih i h).symm.le.trans (right _ (n.monotone h.le)))

theorem rep_ord (a b : K) : rep a b = a*b := by
  by_cases p : a=0
  · subst a
    rw [zero_mul]
    exact rep_e _
  induction b using Ordinal.limitRecOn with
  | zero => rw [mul_zero,rep_zero];rfl
  | add_one b ih => rw [rep_succ,ih,mul_add,mul_one];rfl
  | limit b l ih =>
    have n := isNormal_mul_right (show 0<a from pos_iff_ne_zero.mpr p)
    exact le_antisymm ((rep_le l).mpr fun i h => (ih i h).le.trans (n.monotone h.le))
      ((n.le_iff_forall_le l).mpr fun i h => (ih i h).symm.le.trans (right _ h.le))

def up (x : X) (a : K) := rep x (ω^a)
@[simp] theorem up_zero (x : X) : up x 0 = x := by simp [up]
theorem up_le (h : x ≤ y) (l : α ≤ β) : up x α ≤ up y β :=
  (left h _).trans (right y (opow_le_opow_right omega0_pos l))
theorem into (x : X) (a : K) : x ≤ up x a := single x (opow_pos _ omega0_pos)
theorem up_add (x : X) (a b : K) : up x (a+b) = up (up x a) b := by
  rw [up,opow_add,rep_mul];rfl

#print axioms rep_add
#print axioms rep_mul
#print axioms rep_ord
#print axioms up_add

end
end LogicUnity.CrossRepo.PointerCover.Stack
