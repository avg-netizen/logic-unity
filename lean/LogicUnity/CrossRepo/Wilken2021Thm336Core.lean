import LogicUnity.CrossRepo.Wilken2021Thm336Step
/-!
# W18 — Theorem 3.36 from the core obligations of Def. 3.35

`CoreOK` collects what Def. 3.35 owes at a node `s = α⌢β` beyond the shape obligations
already discharged in `Wilken2021Thm336Step`. `thm_3_36_full_of_core` proves that `CoreOK`
at every node of `TS` gives **all of Theorem 3.36**: termination of `o` on all of `TS`, (1), (2),
and both halves of (3).

`CoreOK`, by case of Def. 3.35:
* case 2 (`β₁ ≤ αₙ`): the lift `ts(o(α)·β) = α⌢β`. **Discharged** in
  `Wilken2021Thm336Case2Lift` (`core_case2`).
* case 3: `h_{β₂}(α⌢β₁) ∈ λ-TS`, and the lift `ts(o(h)·β') = α⌢β`;
* case 4, `n₀ = 0`: `ts(β) = α⌢β`;
* case 4, `n₀ > 0`: `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS`, `<lex α⌢β`, and the lift.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- What Thm. 3.36(2) needs at a node `s = α⌢β`, by case of Def. 3.35, beyond the shape
obligations proved in `Wilken2021Thm336Step`. -/
def CoreOK (l : TSOrd) (s : List TSOrd) : Prop :=
  ∀ p b, s = p ++ [b] →
    (EvalC2 p b → ∀ x, IsAddPrincipal x → tsExt x = p → tsExt (x * b) = p ++ [b]) ∧
    (¬ EvalC2 p b → EvalC3 p b →
      IsLamTS l (hOp (evalSecond b) p (mnfHead b)) ∧
      ∀ x, IsAddPrincipal x → tsExt x = hOp (evalSecond b) p (mnfHead b) →
        tsExt (x * mnfTail b) = p ++ [b]) ∧
    (¬ EvalC2 p b → ¬ EvalC3 p b →
      (evalFourth p b = none → tsExt b = p ++ [b]) ∧
      ∀ r, evalFourth p b = some r → IsLamTS l r ∧ SeqLexLT r (p ++ [b]) ∧
        ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b])

/-- The shape obligations are discharged, so `CoreOK` is all that `StepOK` needs. -/
theorem stepOK_of_core {l : TSOrd} {s : List TSOrd} (hs : IsLamTS l s) (H : CoreOK l s) :
    StepOK l s := by
  obtain ⟨p, b, rfl⟩ := snoc_of_ne (lamTS_ne_nil hs)
  obtain ⟨H2, H3, H4⟩ := H p b rfl
  by_cases c2 : EvalC2 p b
  · obtain ⟨e, hp, lt, pb⟩ := step_case2 hs c2
    refine ⟨fun c ec => (by rw [e] at ec; simp at ec), fun r c ec => ?_⟩
    rw [e] at ec
    simp only [Prod.mk.injEq, Option.some.injEq] at ec
    obtain ⟨rfl, rfl⟩ := ec
    exact ⟨hp, lt, pb, H2 c2⟩
  by_cases c3 : EvalC3 p b
  · obtain ⟨e, lt, pc⟩ := step_case3 hs c2 c3
    obtain ⟨T, L⟩ := H3 c2 c3
    refine ⟨fun c ec => (by rw [e] at ec; simp at ec), fun r c ec => ?_⟩
    rw [e] at ec
    simp only [Prod.mk.injEq, Option.some.injEq] at ec
    obtain ⟨rfl, rfl⟩ := ec
    exact ⟨T, lt, pc, L⟩
  · obtain ⟨e, pb⟩ := step_case4 hs c2 c3
    obtain ⟨S, G⟩ := H4 c2 c3
    refine ⟨fun c ec => ?_, fun r c ec => ?_⟩
    · rw [e] at ec
      simp only [Prod.mk.injEq] at ec
      obtain ⟨hF, rfl⟩ := ec
      exact ⟨pb, S hF⟩
    · rw [e] at ec
      simp only [Prod.mk.injEq] at ec
      obtain ⟨hF, rfl⟩ := ec
      obtain ⟨T, lt, L⟩ := G r hF
      exact ⟨T, lt, pb, L⟩

/-- `CoreOK` at every node of `TS`. -/
def CoreAll : Prop := ∀ l s, IsLamTS l s → CoreOK l s

/-- Termination of `o` and Thm. 3.36(2) on all of `TS`, from `CoreAll`. -/
theorem thm_3_36_2_of_core (H : CoreAll) :
    ∀ s, IsExtTS s → Acc EvalCall s ∧ tsExt (evalO s) = s := by
  rintro s ⟨l, hs⟩
  exact thm_3_36_of_steps (fun s hs => stepOK_of_core hs (H l s hs)) s hs

/-- **All of Theorem 3.36, from `CoreAll`**:
`o` terminates on `TS`; `ts ∘ o = id` on `TS`; `o ∘ ts = id` on `P`; `o` is a `(<lex, <)`
order isomorphism; and `o` is continuous in its last argument. -/
theorem thm_3_36_full_of_core (H : CoreAll) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) := by
  have H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s := fun s hs => (thm_3_36_2_of_core H s hs).2
  refine ⟨fun s hs => (thm_3_36_2_of_core H s hs).1, H2,
    fun a pa => thm_3_36_1_of_2 H2 pa, fun s u hs hu => ⟨thm_3_36_3_mono_of_2 H2 hs hu, ?_⟩,
    fun r β hr hs wβ lim => thm_3_36_3_cont_of_2 H2 hr hs wβ lim⟩
  intro lt
  rcases SeqLexLT.trichotomy s u with h | rfl | h
  · exact h
  · exact absurd lt (lt_irrefl _)
  · exact absurd (thm_3_36_3_mono_of_2 H2 hu hs h) (not_lt.mpr lt.le)

#print axioms stepOK_of_core
#print axioms thm_3_36_2_of_core
#print axioms thm_3_36_full_of_core
end LogicUnity.CrossRepo.Wilken2021
