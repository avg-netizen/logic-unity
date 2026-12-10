import LogicUnity.Lanes.OpusA9.BlockTransfer

/-!
# LogicUnity.Lanes.OpusA9.CleanReach

`reach_block` of lane OpusA3 at any height, with the ceiling `ω^β < φ(ω,0)` replaced by a
density hypothesis on **clean** exponents: `Clean R β'` says no `x < ω^β'` reaches `ω^β'`.
The outer point `ω^β` itself need not be clean (in the gadget, `b` is not: `a < b` reaches
`b + a`).  Cleanness of `Q` alone suffices for the move, because `x < Q ≤ a` and `x ≤₁ a`
give `x ≤₁ Q` (`row1_mono`).
-/

namespace LogicUnity.Lanes.OpusA9

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3
  LogicUnity.Lanes.OpusA5

variable {allowed : ℕ → Prop} {R : Rows}

/-- `ω^β` is not `≤₁`-reached from below. -/
def Clean (R : Rows) (β : Ord) : Prop := ∀ x < ω ^ β, ¬ R 1 x (ω ^ β)

/-- **Reach from clean density** (rows `0, 1`): suppose below the bound `B`, between any
`η < β` and `β` with `ω^(d+1) ∣ β` there is a clean `β'` with `ω^d ∣ β'`.  Then every
`β < B` with `ω^γ ∣ β`, `β ≠ 0` has `ω^β ≤₁ ω^β + γ`. -/
theorem reach_block_of_clean (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (B : Ord)
    (hden : ∀ β < B, ∀ η < β, ∀ d : Ord, ω ^ (d + 1) ∣ β →
      ∃ β', η < β' ∧ β' < β ∧ ω ^ d ∣ β' ∧ Clean R β') (γ : Ord) :
    ∀ β < B, ω ^ γ ∣ β → β ≠ 0 → R 1 (ω ^ β) (ω ^ β + γ) := by
  induction γ using Ordinal.induction with
  | h γ IH =>
  intro β hβB hdiv hβ0
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simpa using row_refl hR one_pos h1 (ω ^ β)
  have hγ : 0 < γ := pos_iff_ne_zero.2 hγ0
  have h1γ : ω ∣ ω ^ γ := by simpa using opow_dvd_opow ω (Order.one_le_iff_pos.2 hγ)
  have hβ : IsSuccLimit β := isSuccLimit_iff_omega0_dvd.2 ⟨hβ0, h1γ.trans hdiv⟩
  refine reach_block_transfer hR h1 hal hβ hγ
    (fun d hd => IH d hd β hβB ((opow_dvd_opow ω hd.le).trans hdiv) hβ0) ?_
  intro η hη d hd
  have hdiv1 : ω ^ (d + 1) ∣ β :=
    (opow_dvd_opow ω (Order.add_one_le_of_lt hd)).trans hdiv
  obtain ⟨β', hβ'1, hβ'2, hβ'3, hcl⟩ := hden β hβB (max η d) (max_lt hη (hd.trans_le
    ((right_le_opow γ one_lt_omega0).trans (Ordinal.le_of_dvd hβ0 hdiv)))) d hdiv1
  have hβ'0 : β' ≠ 0 := fun h0 => not_lt_zero (h0 ▸ hβ'1)
  have hdβ' : d < β' := (le_max_right _ _).trans_lt hβ'1
  have hQa : ω ^ β' < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ'2
  refine ⟨β', (le_max_left _ _).trans_lt hβ'1, hβ'2,
    hdβ'.trans_le (right_le_opow β' one_lt_omega0), fun δ hδ => ?_, fun x hx => ⟨hcl x hx, ?_⟩⟩
  · rcases eq_or_lt_of_le hδ with rfl | hδ'
    · exact IH δ hd β' (hβ'2.trans hβB) hβ'3 hβ'0
    · exact IH δ (hδ'.trans hd) β' (hβ'2.trans hβB)
        ((opow_dvd_opow ω hδ'.le).trans hβ'3) hβ'0
  · intro h
    exact hcl x hx (row1_mono hR h1 h hx.le hQa.le)

/-- Below `φ(ω,0)` every nonzero exponent is clean (`not_row_principal`). -/
theorem clean_below (hR : presents allowed true R) (h1 : allowed 1) {β : Ord}
    (hβ : ω ^ β < veblen ω 0) : Clean R β := fun x hx =>
  not_row_principal hR h1 one_pos h1 hx (isPrincipal_add_omega0_opow β) (hx.trans hβ)

/-- `ω^(φ(ω,0)+1) = φ(ω,0)·ω` is **not** clean: `φ(ω,0)` reaches it. -/
theorem not_clean_top (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) : ¬ Clean R (veblen ω 0 + 1) := by
  intro h
  have e := veblen_omega_mul_omega
  refine h (veblen ω 0) ?_ ?_
  · rw [← e]; exact principal_top.1
  · rw [← e]; exact reach_veblen_omega_top hR h1 hal

/-- **Gadget, `b`-side, conditional**: if clean exponents are dense below `B` (as in
`reach_block_of_clean`) and `b = ω^β` with `β < B`, `ω^a ∣ β`, then `b ≤₁ b + a`.
At `a = Γ₀` this is the half `R 1 b (b + Γ₀)` of the gadget. -/
theorem gadget_b_side_of_clean (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (B : Ord)
    (hden : ∀ β < B, ∀ η < β, ∀ d : Ord, ω ^ (d + 1) ∣ β →
      ∃ β', η < β' ∧ β' < β ∧ ω ^ d ∣ β' ∧ Clean R β')
    {a β : Ord} (hβB : β < B) (hdiv : ω ^ a ∣ β) (hβ0 : β ≠ 0) :
    R 1 (ω ^ β) (ω ^ β + a) :=
  reach_block_of_clean hR h1 hal B hden a β hβB hdiv hβ0

end LogicUnity.Lanes.OpusA9

#print axioms LogicUnity.Lanes.OpusA9.reach_block_of_clean
#print axioms LogicUnity.Lanes.OpusA9.clean_below
#print axioms LogicUnity.Lanes.OpusA9.not_clean_top
#print axioms LogicUnity.Lanes.OpusA9.gadget_b_side_of_clean
