import LogicUnity.CrossRepo.RoadWeakBaseClrOrd
/-! Do the clauses determine the order type? On the ordinals: yes, by transfinite induction. The order type of N(X), X of type a, is f a. -/
namespace Audit8
open Ordinal
theorem clauses (f : Ordinal.{0} → Ordinal.{0}) (h0 : f 0 = ω ^ (ω ^ (ω : Ordinal))) (hs : ∀ a, f (Order.succ a) = f a * f 0)
    (hl : ∀ a, Order.IsSuccLimit a → IsLUB (f '' Set.Iio a) (f a)) (a : Ordinal) : f a = ω ^ (ω ^ (ω : Ordinal) * (1 + a)) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h0, add_zero, mul_one]
  | add_one a ih => rw [← Order.succ_eq_add_one, hs, ih, h0, ← opow_add, Order.succ_eq_add_one, ← add_assoc, mul_add_one (ω ^ (ω : Ordinal)) (1 + a)]
  | limit a la ih =>
    have n : Order.IsNormal fun a : Ordinal.{0} => (ω : Ordinal) ^ (ω ^ (ω : Ordinal) * (1 + a)) :=
      (isNormal_opow one_lt_omega0).comp ((isNormal_mul_right (opow_pos _ omega0_pos)).comp (isNormal_add_right 1))
    have e : f '' Set.Iio a = (fun a : Ordinal.{0} => (ω : Ordinal) ^ (ω ^ (ω : Ordinal) * (1 + a))) '' Set.Iio a := Set.image_congr fun b hb => ih b hb
    exact (hl a la).unique (e ▸ n.isLUB_image_Iio_of_isSuccLimit la)
/-- The empty name is a name over every order, so N(∅) is not the empty union. -/
theorem zero_name {𝔐 : LogicUnity.CrossRepo.WeakBase.Model.{0}} [LogicUnity.CrossRepo.WeakBase.RCA0 𝔐] (D L : Set 𝔐.N) : (0 : 𝔐.N) ∈ LogicUnity.CrossRepo.WeakBase.NmD D L := LogicUnity.CrossRepo.WeakBase.pw_nil
#print axioms clauses
end Audit8
