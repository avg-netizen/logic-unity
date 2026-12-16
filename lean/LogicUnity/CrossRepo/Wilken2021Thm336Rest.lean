import LogicUnity.CrossRepo.Wilken2021Thm336RestCase4Zero
/-!
# W19 — Theorem 3.36: `CoreRest` reduced to Def. 3.35 case 4 with `n₀ > 0`

Umbrella module of round W19. W18 reduced all of Theorem 3.36 to `CoreRest` (Def. 3.35 cases 3
and 4). W19 discharges, unconditionally and on all of `λ-TS`:

* **case 3** (`core_case3`, Thm. 3.20 case 3 of [59]): TS-membership of
  `h_{β₂}(α⌢β₁) = α⌢sk_{β₂}(β₁)`, and the lift `ts(x·β') = α⌢β`;
* **case 4, `n₀ = 0`** (`core_case4_zero`, Thm. 3.20 case 4.1): `ts(β) = α⌢β`;
* **case 4, `n₀ > 0`, the order drop** (`case4_lex`): `h_{β₁}(α↾_{n₀-1}⌢γ) <lex α⌢β`.

What remains is `CoreRest42`: for `n₀ > 0`, the TS-membership of `h_{β₁}(α↾_{n₀-1}⌢γ)` and the
lift `ts(x·β) = α⌢β` (Thm. 3.20 case 4.2). `thm_3_36_full_of_rest42` gives all of
Theorem 3.36 from it.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **The exact open part of Thm. 3.36 after W19**: Def. 3.35 case 4 with `n₀ > 0`, i.e. the
TS-membership of `h_{β₁}(α↾_{n₀-1}⌢γ)` and the lift (Thm. 3.20 case 4.2 of [59]). -/
def CoreRest42 (l : TSOrd) (s : List TSOrd) : Prop :=
  ∀ p b, s = p ++ [b] → ¬ EvalC2 p b → ¬ EvalC3 p b →
    ∀ r, evalFourth p b = some r → IsLamTS l r ∧
      ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b]

/-- `CoreRest` from the case-4.2 obligations alone: cases 3 and 4.1, and the case-4 order drop,
are discharged. -/
theorem coreRest_of_rest42 {l : TSOrd} {s : List TSOrd} (hs : IsLamTS l s) (H : CoreRest42 l s) :
    CoreRest l s := by
  intro p b e
  subst e
  refine ⟨fun _ c3 => core_case3 hs c3, fun c2 c3 => ⟨core_case4_zero hs c2 c3, fun r hr => ?_⟩⟩
  obtain ⟨T, L⟩ := H p b rfl c2 c3 r hr
  exact ⟨T, case4_lex (lamTS_last_principal hs) c3 hr, L⟩

/-- **All of Theorem 3.36 from `CoreRest42`** (Def. 3.35 case 4 with `n₀ > 0`):
termination of `o` on `TS`, 3.36(2), 3.36(1), and both halves of 3.36(3). -/
theorem thm_3_36_full_of_rest42 (H : ∀ l s, IsLamTS l s → CoreRest42 l s) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_rest fun l s hs => coreRest_of_rest42 hs (H l s hs)

/-- **Unconditional: Thm. 3.36(2) and termination propagate along Def. 3.35 case 3.**
If they hold at `h_{β₂}(α⌢β₁)`, they hold at `α⌢β`. -/
theorem thm_3_36_2_snoc_case3 {l : TSOrd} {p : List TSOrd} {b : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c2 : ¬ EvalC2 p b) (c3 : EvalC3 p b)
    (H : Acc EvalCall (hOp (evalSecond b) p (mnfHead b)) ∧
      tsExt (evalO (hOp (evalSecond b) p (mnfHead b))) = hOp (evalSecond b) p (mnfHead b)) :
    Acc EvalCall (p ++ [b]) ∧ tsExt (evalO (p ++ [b])) = p ++ [b] := by
  obtain ⟨e, _, pc⟩ := step_case3 hs c2 c3
  obtain ⟨v, A⟩ := evalO_of_go (by simp) e pc H.1
  exact ⟨A, by rw [v]; exact (core_case3 hs c3).2 _ (evalO_isAddPrincipal _) H.2⟩

/-- **Unconditional: Thm. 3.36(2) at every fixed point of `o`** (Def. 3.35 case 4, `n₀ = 0`):
`o(α⌢β) = β`, the evaluation terminates, and `ts(o(α⌢β)) = α⌢β`. -/
theorem thm_3_36_2_case4_zero {l : TSOrd} {p : List TSOrd} {b : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c2 : ¬ EvalC2 p b) (c3 : ¬ EvalC3 p b)
    (hF : evalFourth p b = none) :
    evalO (p ++ [b]) = b ∧ Acc EvalCall (p ++ [b]) ∧ tsExt (evalO (p ++ [b])) = p ++ [b] := by
  obtain ⟨v, A⟩ := evalO_stop' (lamTS_last_principal hs) c2 c3 hF
  exact ⟨v, A, by rw [v]; exact core_case4_zero hs c2 c3 hF⟩

/-- **Unconditional: Thm. 3.36(1) at every `x·β'` whose tracking sequence is a case-3 lift.**
If `ts(x) = h_{β₂}(α⌢β₁)` for a case-3 node `α⌢β ∈ λ-TS`, then `ts(x·β') = α⌢β`. -/
theorem thm_3_36_1_lift_case3 {l : TSOrd} {p : List TSOrd} {b x : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c3 : EvalC3 p b) (px : IsAddPrincipal x)
    (hx : tsExt x = hOp (evalSecond b) p (mnfHead b)) : tsExt (x * mnfTail b) = p ++ [b] :=
  (core_case3 hs c3).2 x px hx

#print axioms coreRest_of_rest42
#print axioms thm_3_36_full_of_rest42
#print axioms thm_3_36_2_snoc_case3
#print axioms thm_3_36_2_case4_zero
#print axioms thm_3_36_1_lift_case3
end LogicUnity.CrossRepo.Wilken2021
