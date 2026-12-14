import LogicUnity.CrossRepo.DeepTermCompare3Cofinal

/-! # The binary Veblen codes have order type exactly Γ₀

`L2` codes of `FiniteArityVeblenCode` (all atoms binary `φ(a, x)`) are the notation of
`DeepTermCompare3Cofinal.wo_L2_of_pend_ranked`. Here:

* `L2_lt_gamma0`: every `L2` normal form has value below Γ₀;
* `surj_L2`: every ordinal below Γ₀ is the value of an `L2` normal form (Veblen normal
  form, through Mathlib's `invVeblen₁`, `invVeblen₂` and Cantor normal form).

With `eq_spec` (normal forms are unique) the value map is an order isomorphism from the
`L2` normal forms onto Γ₀. So `wo_L2_of_pend_ranked` reads: if the patterns
`(root (pend j)).rows` are ranked, a computable notation system of order type Γ₀ is
well-ordered by its executable comparison. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code good_zero eval_zero good_atom good_node
  eval_node eval_single epsilon_iff_atom pre_of_good)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

theorem gamSeq_lt_succ (n : ℕ) : gamSeq n < gamSeq (n + 1) := by
  obtain ⟨a, _, ha, e⟩ := gamSeq_facts n
  change gamSeq n < veblen (gamSeq n) 0
  conv_lhs => rw [e]
  exact veblen_zero_lt_veblen_zero.2 ha

theorem gamSeq_lt_gamma0 (n : ℕ) : gamSeq n < Γ₀ := by
  rw [← iSup_gamSeq]
  exact (gamSeq_lt_succ n).trans_le (Ordinal.le_iSup gamSeq (n + 1))

theorem L2_lt_gamma0 (a : Code) (ha : a.Good) (l : L2 a) : cv a < Γ₀ :=
  (lt_gamSeq a ha l).trans (gamSeq_lt_gamma0 _)

/-- **Every ordinal below Γ₀ has a binary Veblen normal form.** -/
theorem surj_L2 : ∀ α : O, α < Γ₀ → ∃ a : Code, a.Good ∧ L2 a ∧ cv a = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    by_cases h0 : α = 0
    · exact ⟨.zero, good_zero, trivial, by rw [eval_zero, h0]⟩
    by_cases heps : ω ^ α = α
    · -- an ε-number below Γ₀ is `φ(a, b)` with `a, b < α`
      have hv : veblen (invVeblen₁ α) (invVeblen₂ α) = α := by
        rw [veblen_invVeblen₁_invVeblen₂, heps]
      have hb : invVeblen₂ α < α := by
        have := invVeblen₂_lt α; rwa [heps] at this
      have ha0 : invVeblen₁ α ≠ 0 := by
        intro h
        rw [h, veblen_zero_apply] at hv
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hb
        rw [hv, heps] at this
        exact lt_irrefl _ this
      have haα : invVeblen₁ α < α := by
        refine lt_of_le_of_ne (invVeblen₁_le α) fun h => ?_
        have fix : veblen α 0 = α := by
          apply le_antisymm
          · calc veblen α 0 ≤ veblen α (invVeblen₂ α) :=
                  veblen_le_veblen_iff_right.2 zero_le
              _ = α := by conv_rhs => rw [← hv]
                          rw [h]
          · exact left_le_veblen _ _
        obtain ⟨c, hc⟩ := mem_range_gamma.2 fix
        have : Γ₀ ≤ α := by rw [← hc]; exact monotone_gamma zero_le
        exact absurd hα (not_lt.2 this)
      obtain ⟨ca, ga, la, va⟩ := ih _ haα (haα.trans hα)
      obtain ⟨cb, gb, lb, vb⟩ := ih _ hb (hb.trans hα)
      have ca0 : ca ≠ .zero := by rintro rfl; rw [eval_zero] at va; exact ha0 va.symm
      have val : cv (.atom [ca] cb) = α := by rw [eval_single, va, vb, hv]
      refine ⟨.atom [ca] cb, good_atom.2 ⟨?_, gb, ca0, ?_, ?_⟩, ⟨la, lb⟩, val⟩
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact ga
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; rw [val, va]; exact haα
      · rw [val, vb]; exact hb
    · -- Cantor normal form: `α = ω^e·n + r`, `e < α`
      set e := log ω α
      have hpos := div_opow_log_pos ω h0
      obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt α one_lt_omega0)
      have hr : α % ω ^ e < ω ^ e := mod_lt α (opow_pos e omega0_pos).ne'
      have hdec : ω ^ e * n + α % ω ^ e = α := by rw [← hn]; exact div_add_mod α (ω ^ e)
      have he : e < α := by
        refine lt_of_le_of_ne (log_le_self ω α) fun h => heps ?_
        apply le_antisymm
        · have := opow_log_le_self ω h0; change ω ^ e ≤ α at this; rwa [h] at this
        · exact right_le_opow α one_lt_omega0
      have hrα : α % ω ^ e < α := lt_of_lt_of_le hr (opow_log_le_self ω h0)
      obtain ⟨ce, ge, le, ve⟩ := ih _ he (he.trans hα)
      obtain ⟨cr, gr, lr, vr⟩ := ih _ hrα (hrα.trans hα)
      have npos : 0 < n := by rw [hn] at hpos; exact_mod_cast hpos
      refine ⟨.node ce n cr, good_node.2 ⟨ge, gr, npos, by rw [vr, ve]; exact hr, ?_⟩, ⟨le, lr⟩,
        by rw [eval_node, ve, vr, hdec]⟩
      rintro ⟨hat, h1, hr0⟩
      have fix := (epsilon_iff_atom (pre_of_good ge)).2 hat
      subst h1 hr0
      rw [ve] at fix
      rw [eval_zero] at vr
      have : α = e := by rw [← hdec, ← vr, Nat.cast_one, mul_one, add_zero, fix]
      exact he.ne this.symm

/-- The `L2` normal forms enumerate exactly the ordinals below Γ₀. -/
theorem L2_range (α : O) : α < Γ₀ ↔ ∃ a : Code, a.Good ∧ L2 a ∧ cv a = α :=
  ⟨surj_L2 α, fun ⟨a, ha, l, e⟩ => e ▸ L2_lt_gamma0 a ha l⟩

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.surj_L2
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.L2_range
