import LogicUnity.CrossRepo.RoadFoothillBaseTower
import LogicUnity.CrossRepo.RoadFoothillsMinimal

/-!
# The tower of collapses over addition behind powers of `ω`

A foothill (region U, lane F, 26 December 2026; the theorem `tower` is of region L). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the
systems E and I.

`Pp x y z`: `y` is a power of `ω`, `x < y * ω`, and `z = y + x`. `tower_sums`: the hypotheses of `tower` hold for this relation. So below each `α > 0` that reaches
everything there are values for the closed terms of `n` nested collapses, for every `n`, strictly increasing. That these terms together reach the ordinal of `Π¹₁-CA₀`, and
that `Pp` gives the same `≤₁` as `0`, `+` and "is a power of `ω`", is not in Lean.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTowerSums
open Ordinal RoadFoothillBase RoadFoothillBase.Jump RoadFoothillBase.Tower
abbrev O := Ordinal.{0}

/-- `z = y + x`, for `y` a power of `ω` and `x < y * ω`. -/
def Pp (x y z : O) : Prop := (∃ a : O, y = ω ^ a) ∧ x < y * ω ∧ z = y + x

theorem tower_sums {R : O → O → Prop} (h : ResP Pp R) {α : O} (h0 : 0 < α) (hα : ∀ β, α ≤ β → R α β) (n : ℕ) (hn : 0 < n) :
    ∃ v : Tt → O, (∀ t, Wf n 0 false t → v t < α) ∧ ∀ s t, Wf n 0 false s → Wf n 0 false t → Lt s t → v s < v t := by
  refine tower (P := Pp) (R := R) ?_ h ?_ ?_ ?_ ?_ ?_ (κ₀ := 0) (fun _ => bot_le) h0 hα n hn
  · rintro x y z ⟨-, -, rfl⟩; exact le_self_add
  · rintro x x' y z z' l ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; exact add_le_add_right l y
  · rintro x x' μ y y' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩ l μ₂ y₂ y₂' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩
    exact (add_lt_add_iff_left μ₂).2 ((add_lt_add_iff_left μ).1 l)
  · rintro x x' y z ⟨h1, -, -⟩ l
    exact ⟨_, h1, l.trans_le (le_mul_of_one_le_right' one_lt_omega0.le), rfl⟩
  · intro z
    refine ⟨z + 1, lt_add_one z, ?_⟩
    rintro μ y y' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩
    exact (add_lt_add_iff_left μ).2 (lt_add_one z)
  · intro m
    obtain ⟨κ, k1, k2, k3⟩ := RoadFoothillsMinimal.universal h (fun x => ω ^ (x + 1)) m
    have κ0 : κ ≠ 0 := (bot_le.trans_lt k1).ne'
    -- `κ` is a power of `ω`
    have e : κ = ω ^ log ω κ := by
      refine le_antisymm (not_lt.1 fun l => ?_) (opow_log_le_self ω κ0)
      have l1 : log ω κ ≤ ω ^ log ω κ := right_le_opow _ one_lt_omega0
      have := k2 _ (l1.trans_lt l)
      exact absurd (lt_opow_succ_log_self one_lt_omega0 κ) (not_lt.2 this.le)
    exact ⟨κ, k1, ⟨0, κ, ⟨_, e⟩, mul_pos (pos_iff_ne_zero.2 κ0) omega0_pos, (add_zero κ).symm⟩, k3⟩

#print axioms tower_sums
end LogicUnity.CrossRepo.RoadFoothillsTowerSums
