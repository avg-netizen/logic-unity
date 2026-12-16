import LogicUnity.CrossRepo.Wilken2021Thm336FinalCrux
/-!
# W20 — Theorem 3.36: `CoreRest42` reduced to the rejection at `γ₂,…,γ_m`

Umbrella module of round W20. W19 reduced all of Theorem 3.36 to `CoreRest42`, i.e. Def. 3.35
case 4 with `n₀ > 0` ([59] Thm. 3.20 case 4.2).

W20 proves, **unconditionally and on all of `λ-TS`**:

* Part 1, reachability: `mts_γ(β₁)` reaches `β₁`. Here `ts_γ(β₁) = (α_{n₀},…,αₙ,β₁)` for a chain
  pivot and `(β₁)` for a final pivot (`case42_final`, `case42_chain`, `reach_cov`, `mts_split`).
* Part 2, TS-membership: `h_{β₁}(α↾_{n₀-1}⌢γ) ∈ λ-TS` (`case42_lamTS`).
* Part 3, the lift, except the rejection at `γ₂,…,γ_m`. The `δ`-part rejects, Def. 3.20.2.1 is
  excluded, `γ₁` accepts, and the later MNF factors merge (`lift42_base`, `join_after`,
  `core42_of_data`).

What remains is one statement, in three equivalent-in-use forms, each proved sufficient in Lean:

* `MtsRejectAll`: the rejection itself, `head ts^{γᵢ}(β₁) > µ_{γ_{i-1}}` for `2 ≤ i ≤ m`.
* `MtsLexMaxAll` (`rejectAll_of_lexMaxAll`): Lemma 3.29(3) of [Wilken 2021], i.e. `mts` is the
  lexicographically maximal µ-covering. This is the paper's route.
* `MuCruxAll` (`rejectAll_of_crux`): a four-point µ-statement about `c < y ≤ µ_c`,
  `w ≤ µ_y`, and the first entry of `ts^y(w)`. This is the brief's laminarity route.

`thm_3_36_full_of_reject`, `…_of_lexMax`, and `…_of_crux` give all five clauses of
Theorem 3.36 from any one of them.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- **All of Theorem 3.36 from the rejection at `γ₂,…,γ_m`** (`MtsRejectAll`). -/
theorem thm_3_36_full_of_reject (H : MtsRejectAll) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_rest42 (core_rest42_of_reject H)

/-- **All of Theorem 3.36 from Lemma 3.29(3)** (lex-maximality of `mts`). -/
theorem thm_3_36_full_of_lexMax (H : MtsLexMaxAll) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_reject (rejectAll_of_lexMaxAll H)

/-- **All of Theorem 3.36 from the four-point µ-statement** `MuCrux`. -/
theorem thm_3_36_full_of_crux (H : MuCruxAll) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_reject (rejectAll_of_crux H)

/-! ### The five clauses, individually (each from `MtsRejectAll`) -/

/-- Termination of `o` on `TS`. -/
theorem thm_3_36_acc_of_reject (H : MtsRejectAll) : ∀ s, IsExtTS s → Acc EvalCall s :=
  (thm_3_36_full_of_reject H).1

/-- Thm. 3.36(2): `ts(o(α⌢β)) = α⌢β` on `TS`. -/
theorem thm_3_36_2_of_reject (H : MtsRejectAll) : ∀ s, IsExtTS s → tsExt (evalO s) = s :=
  (thm_3_36_full_of_reject H).2.1

/-- Thm. 3.36(1): `o(ts(α)) = α` on `P`. -/
theorem thm_3_36_1_of_reject (H : MtsRejectAll) : ∀ a, IsAddPrincipal a → evalO (tsExt a) = a :=
  (thm_3_36_full_of_reject H).2.2.1

/-- Thm. 3.36(3), first half: `o` is a `(<lex, <)`-isomorphism on `TS`. -/
theorem thm_3_36_3_iff_of_reject (H : MtsRejectAll) :
    ∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u) :=
  (thm_3_36_full_of_reject H).2.2.2.1

/-- Thm. 3.36(3), second half: `o` is continuous in the last entry. -/
theorem thm_3_36_3_cont_of_reject (H : MtsRejectAll) :
    ∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) :=
  (thm_3_36_full_of_reject H).2.2.2.2

/-- **Unconditional: Thm. 3.36(2) and termination propagate along Def. 3.35 case 4.2, given the
rejection at that node.** If `α⌢β ∈ λ-TS` has `n₀ > 0`, `MtsRejectAll` holds, and the theorem
holds at `h_{β₁}(α↾_{n₀-1}⌢γ)`, then it holds at `α⌢β`. -/
theorem thm_3_36_2_snoc_case42 {l : TSOrd} {p : List TSOrd} {b : TSOrd}
    (hs : IsLamTS l (p ++ [b])) (c2 : ¬ EvalC2 p b) (c3 : ¬ EvalC3 p b) {r : List TSOrd}
    (hF : evalFourth p b = some r) (H : MtsRejectAll)
    (IH : Acc EvalCall r ∧ tsExt (evalO r) = r) :
    Acc EvalCall (p ++ [b]) ∧ tsExt (evalO (p ++ [b])) = p ++ [b] := by
  have pb := lamTS_last_principal hs
  have hacc : Acc EvalCall (p ++ [b]) := by
    refine .intro _ fun q e => ?_
    have e' : evalStep (p ++ [b]) = (evalFourth p b, b) := by
      simp [evalStep, evalLast, evalPlan, c2, c3]
    rw [EvalCall, e', hF] at e
    cases e
    exact IH.1
  have v := evalO_case4 pb c2 c3 (fun r' hr' => by rw [hF] at hr'; cases hr'; exact IH.1)
  rw [hF] at v
  refine ⟨hacc, ?_⟩
  rw [v]
  exact (core42_split l _ hs p b rfl c2 c3 r hF).2 H _ (evalO_isAddPrincipal r) IH.2

#print axioms thm_3_36_full_of_reject
#print axioms thm_3_36_full_of_lexMax
#print axioms thm_3_36_full_of_crux
#print axioms thm_3_36_acc_of_reject
#print axioms thm_3_36_2_of_reject
#print axioms thm_3_36_1_of_reject
#print axioms thm_3_36_3_iff_of_reject
#print axioms thm_3_36_3_cont_of_reject
#print axioms thm_3_36_2_snoc_case42
end LogicUnity.CrossRepo.Wilken2021
