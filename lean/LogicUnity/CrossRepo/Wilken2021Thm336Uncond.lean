import LogicUnity.CrossRepo.Wilken2021Thm336UncondEval
/-!
# W21 — Theorem 3.36 is not closed; its last hypothesis is refuted by a configuration

Umbrella module of round W21.

W20 proved Theorem 3.36 of [Wilken 2021] from any one of `MuCruxAll`, `MtsRejectAll`,
`MtsLexMaxAll`. W21 shows that this cannot be completed as planned:

* `Wilken2021Thm336UncondCrux`: one four-point configuration `CruxConfig T c y u w` refutes
  **all three** hypotheses (`crux_hypotheses_fail_of_config`).
* `Wilken2021Thm336UncondEval`: over base `1`, the same configuration plus three localization
  facts (`EvalConfig`) gives `o(c, u, w) = o(y, u, w)` for two distinct `TS` sequences.
  So **Theorem 3.36(2) and (3) themselves fail** (`EvalConfig.thm_3_36_full_fails`).

The status is summarized in `thm_3_36_status` below. **No unconditional `thm_3_36_full`
is claimed.** The names `thm_3_36_full`, `thm_3_36_acc`, `thm_3_36_1`, `thm_3_36_2`,
`thm_3_36_3_iff` and `thm_3_36_3_cont` are deliberately left undefined.

What is not in Lean: the existence of an `EvalConfig`. `REPORT.md` gives an explicit
candidate, `c = ϑ(Ω₁·λ)` with `ι_{1,c}(λ) = u`, `y = ϑ^c(Ω₁·ϑ₁(Ω₂²·ω+1))`,
`u = ϑ^y(Ω₁²·ω)`, `w = ω^{u·ω}`, checked by hand against Def. 3.6, Def. 2.32 and
Lemma 6.5 of [10].
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- The full statement of Theorem 3.36, in W20's shape. -/
def Thm336Full : Prop :=
  (∀ s, IsExtTS s → Acc EvalCall s) ∧
  (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
  (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
  (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
  (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
    (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
    evalO (r ++ [β]) =
      sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}))

/-- An `EvalConfig` is in particular a four-point configuration over base `1`. -/
theorem EvalConfig.toCrux {c y u w : TSOrd} (E : EvalConfig c y u w) :
    ∃ T c y u w, CruxConfig T c y u w := ⟨1, c, y, u, w, E.crux⟩

/-- **The W21 status of Theorem 3.36.**

1. (W20) Any one of the three hypotheses gives the full theorem.
2. (W21) One four-point configuration refutes all three hypotheses.
3. (W21) One evaluation configuration over base `1` refutes the theorem itself. -/
theorem thm_3_36_status :
    ((MuCruxAll ∨ MtsRejectAll ∨ MtsLexMaxAll) → Thm336Full) ∧
    ((∃ T c y u w, CruxConfig T c y u w) → ¬ MuCruxAll ∧ ¬ MtsRejectAll ∧ ¬ MtsLexMaxAll) ∧
    ((∃ c y u w, EvalConfig c y u w) →
      ¬ Thm336Full ∧ ¬ MuCruxAll ∧ ¬ MtsRejectAll ∧ ¬ MtsLexMaxAll) := by
  refine ⟨?_, crux_hypotheses_fail_of_config, ?_⟩
  · rintro (h | h | h)
    · exact thm_3_36_full_of_crux h
    · exact thm_3_36_full_of_reject h
    · exact thm_3_36_full_of_lexMax h
  · rintro ⟨c, y, u, w, E⟩
    exact ⟨E.thm_3_36_full_fails, crux_hypotheses_fail_of_config E.toCrux⟩

/-- **Consistency of the W20 reduction with the W21 configuration**: an `EvalConfig` and any of
W20's three hypotheses together prove `False`. -/
theorem evalConfig_absurd {c y u w : TSOrd} (E : EvalConfig c y u w)
    (h : MuCruxAll ∨ MtsRejectAll ∨ MtsLexMaxAll) : False :=
  E.thm_3_36_full_fails (thm_3_36_status.1 h)

#print axioms EvalConfig.toCrux
#print axioms thm_3_36_status
#print axioms evalConfig_absurd
end LogicUnity.CrossRepo.Wilken2021
