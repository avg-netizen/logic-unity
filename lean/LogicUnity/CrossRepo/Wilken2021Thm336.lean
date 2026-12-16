import LogicUnity.CrossRepo.Wilken2021Thm336Case2Lift
/-!
# W18 — Theorem 3.36 of Wilken 2021: what is closed, and the exact remaining gap

Umbrella module of round W18. It imports
* `Wilken2021Thm336Wf` — **`<lex` is well-founded on every `λ-TS`** (`lamTS_acc`), with no
  length bound. This replaces the `lSeq ∈ [h]^{≤h}` measure of Def. 3.35, whose uniform
  bound `h = ht(α₁)+1` (Lemma 3.5 of [17]) is not in Lean.
* `Wilken2021Thm336Step` — the induction of Thm. 3.36(2) along `<lex` (`thm_3_36_of_steps`), the
  one-step unfolding of `o` (`evalO_of_go`, `evalO_of_stop`), and the shape obligations that
  hold unconditionally (`step_case2`, `step_case3`, `hOp_shape`).
* `Wilken2021Thm336Core` — `CoreOK`, and **all of Thm. 3.36 from `CoreOK`** (`thm_3_36_full_of_core`).
* `Wilken2021Thm336Case2`, `Wilken2021Thm336Case2Lift` — **Def. 3.35 case 2 is inverted by `ts`
  on all of `TS`** (`core_case2`, Thm. 3.20 case 2 of [59]).

What remains is `CoreRest`, i.e. cases 3 and 4 of Def. 3.35. `thm_3_36_full_of_rest`:
`CoreRest` at every node gives all of Theorem 3.36.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **The exact open part of Thm. 3.36**: Def. 3.35 cases 3 and 4 (the `h`-insertions). -/
def CoreRest (l : TSOrd) (s : List TSOrd) : Prop :=
  ∀ p b, s = p ++ [b] →
    (¬ EvalC2 p b → EvalC3 p b →
      IsLamTS l (hOp (evalSecond b) p (mnfHead b)) ∧
      ∀ x, IsAddPrincipal x → tsExt x = hOp (evalSecond b) p (mnfHead b) →
        tsExt (x * mnfTail b) = p ++ [b]) ∧
    (¬ EvalC2 p b → ¬ EvalC3 p b →
      (evalFourth p b = none → tsExt b = p ++ [b]) ∧
      ∀ r, evalFourth p b = some r → IsLamTS l r ∧ SeqLexLT r (p ++ [b]) ∧
        ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b])

theorem coreOK_of_rest {l : TSOrd} {s : List TSOrd} (hs : IsLamTS l s) (H : CoreRest l s) :
    CoreOK l s := by
  intro p b e
  subst e
  exact ⟨core_case2 hs, (H p b rfl).1, (H p b rfl).2⟩

/-- **All of Theorem 3.36 from `CoreRest`** (cases 3 and 4 of Def. 3.35), with case 2,
termination, and the shape obligations discharged. -/
theorem thm_3_36_full_of_rest (H : ∀ l s, IsLamTS l s → CoreRest l s) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_core fun l s hs => coreOK_of_rest hs (H l s hs)

/-- **Unconditional: Thm. 3.36(2) and termination propagate along Def. 3.35 case 2.**
If `α⌢β ∈ λ-TS`, `β₁ ≤ αₙ`, and the theorem holds at `α`, it holds at `α⌢β`. -/
theorem thm_3_36_2_snoc_case2 {l : TSOrd} {p : List TSOrd} {b : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c2 : EvalC2 p b)
    (H : Acc EvalCall p ∧ tsExt (evalO p) = p) :
    Acc EvalCall (p ++ [b]) ∧ tsExt (evalO (p ++ [b])) = p ++ [b] := by
  obtain ⟨v, A⟩ := evalO_of_go (by simp) (step_case2 hs c2).1 (lamTS_last_principal hs) H.1
  exact ⟨A, by rw [v]; exact core_case2 hs c2 _ (evalO_isAddPrincipal p) H.2⟩

/-- **Unconditional: Thm. 3.36(1) propagates along every product `x·β` whose tracking sequence
is a Def. 3.35 case-2 extension** of `ts(x)`. -/
theorem thm_3_36_1_snoc_case2 {l : TSOrd} {p : List TSOrd} {b x : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c2 : EvalC2 p b) (px : IsAddPrincipal x) (hx : tsExt x = p)
    (H : evalO (tsExt x) = x ∧ Acc EvalCall (tsExt x)) :
    evalO (tsExt (x * b)) = x * b ∧ Acc EvalCall (tsExt (x * b)) := by
  rw [core_case2 hs c2 x px hx]
  rw [hx] at H
  obtain ⟨v, A⟩ := evalO_of_go (by simp) (step_case2 hs c2).1 (lamTS_last_principal hs) H.2
  exact ⟨by rw [v, H.1], A⟩

#print axioms coreOK_of_rest
#print axioms thm_3_36_full_of_rest
#print axioms thm_3_36_2_snoc_case2
#print axioms thm_3_36_1_snoc_case2
end LogicUnity.CrossRepo.Wilken2021
