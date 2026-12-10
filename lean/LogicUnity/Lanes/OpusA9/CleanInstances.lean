import LogicUnity.Lanes.OpusA9.CleanReach

/-!
# LogicUnity.Lanes.OpusA9.CleanInstances

* `hden_below` — the density hypothesis of `reach_block_of_clean` holds with `B = φ(ω,0)`;
  `reach_block_recovered` re-derives OpusA3's `reach_block` from the clean-density theorem.
* `gadget_not_clean` — in a gadget `a < b`, `a ≤₁ b + a`, the outer point `b = ω^β` is never
  clean; so the `b`-side move may use clean `Q < b` only, and the `a`-side (which must carry
  the atom `a ≤₁ b`) is outside the scope of every one-block move.
-/

namespace LogicUnity.Lanes.OpusA9

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3
  LogicUnity.Lanes.OpusA5

variable {allowed : ℕ → Prop} {R : Rows}

theorem opow_veblen_omega : ω ^ (veblen ω 0 : Ord) = veblen ω 0 := by
  rw [← veblen_zero_apply]; exact veblen_veblen_of_lt omega0_pos 0

theorem hden_below (hR : presents allowed true R) (h1 : allowed 1) :
    ∀ β < (veblen ω 0 : Ord), ∀ η < β, ∀ d : Ord, ω ^ (d + 1) ∣ β →
      ∃ β', η < β' ∧ β' < β ∧ ω ^ d ∣ β' ∧ Clean R β' := by
  intro β hβ η hη d hd
  obtain ⟨β', h1', h2', h3'⟩ := exists_mid hη hd
  refine ⟨β', h1', h2', h3', clean_below hR h1 ?_⟩
  rw [← opow_veblen_omega]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 (h2'.trans hβ)

/-- OpusA3's `reach_block` (exponent form) recovered from `reach_block_of_clean`. -/
theorem reach_block_recovered (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {β γ : Ord} (hβ : β < veblen ω 0) (hdiv : ω ^ γ ∣ β)
    (hβ0 : β ≠ 0) : R 1 (ω ^ β) (ω ^ β + γ) :=
  reach_block_of_clean hR h1 hal _ (hden_below hR h1) γ β hβ hdiv hβ0

/-- In a gadget the outer point is not clean. -/
theorem gadget_not_clean (hR : presents allowed true R) (h1 : allowed 1) {a β : Ord}
    (hab : a < ω ^ β) (hA : R 1 a (ω ^ β + a)) : ¬ Clean R β :=
  fun h => h a hab (row1_mono hR h1 hA hab.le le_self_add)

end LogicUnity.Lanes.OpusA9

#print axioms LogicUnity.Lanes.OpusA9.opow_veblen_omega
#print axioms LogicUnity.Lanes.OpusA9.hden_below
#print axioms LogicUnity.Lanes.OpusA9.reach_block_recovered
#print axioms LogicUnity.Lanes.OpusA9.gadget_not_clean
