# Row 35 (`pattern-order` §§8–9): Multi-Point Parameterized LSR, Soundness of `(D, W, R, T, T⁺, LSR₁)`, and Order-3 Candidate Pair `(P*, B*)`

## Main Lean Statements (with all hypotheses) `[Lean]`

Module: `LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete`
File: `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdLSRIncomplete.lean` (1,625 lines; compiles with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, 0 errors, 0 warnings, no `sorry`, no `native_decide`, does not import `RoadFiniteProofOrder`).

```lean
theorem limit_source_reflection_param {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) {m : ℕ} (hm : 3 ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {k : ℕ}
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (ha01 : a₀ < a₁) (ha12 : a₁ < a₂)
    (hRm : R m a₀ a₁) (hR1 : R 1 a₁ a₂)
    (b : Fin k → O) (hb_lo : ∀ i, a₀ < b i) (hb_hi : ∀ i, b i < a₁)
    (hb_R2 : ∀ i, R 2 (b i) a₁) :
    ∃ (p₀ : O) (b' : Fin k → O),
      bnd < p₀ ∧ p₀ < a₀ ∧
      (∀ i, p₀ < b' i ∧ b' i < a₀) ∧
      (∀ i j, b i < b j → b' i < b' j) ∧
      R 2 p₀ a₀ ∧ (∀ i, R 2 (b' i) a₀) ∧
      ∀ d : O, a₀ ≤ d → R 2 a₀ d →
        ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ ∀ i, R 2 (b' i) δ

theorem isClosure_LSR1 : IsClosure lsd.apply (RawLSR1 lsd)

theorem derivesLSR_iff_covered {P Q : Pat 3} :
    DerivesLSR P Q ↔ ∃ S, StageLSR P S ∧ Covered Q S

theorem derivesLSR_sound {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {P Q : Pat 3} (hd : DerivesLSR P Q) {γ : O} (hc : HasPatCoverLe R P γ) :
    HasPatCoverLe R Q γ

theorem hasPatCoverTop_PStar_iff_BStar {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r) (γ : O) :
    HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ

theorem PStar_not_derivesLSR_plus_BStar : ¬ DerivesLSR PStar (plus BStar)
```

## Scope Verdict

This settles **part of** the Row 35 question (`lanes/main/agents-2026-12-23/pattern-order/NOTE.md` §§8–9, `BLOCKED-OPUS56.md` Row 35): it proves the general multi-point parameterized limit-source reflection law (`m ≥ 3`, arbitrary `k`), soundness and D-and-W-last for the 1-point `LSR₁`-extended order-3 calculus `(D, W, R, T, T⁺, LSR₁)`, semantic equivalence `P* ≡ B*` across all pure and additive presentations, and the semantic half `P* ⊬_{LSR₁} B* ⊕ •`, while leaving the syntactic half `B* ⊬_{LSR₁} P*` open `[Lean]`.

## What Is Still Open

1. **Syntactic half `¬ DerivesLSR BStar PStar`** `[conj]`: Proving `¬ DerivesLSR BStar PStar` would immediately yield `¬ DecidesLSR` and `¬ CN_LSR` (showing that adding 1-point `LSR₁` still leaves order-3 pattern derivations incomplete).
   - **Exact progress and remaining gap** `[hand][computation]`: By `derivesLSR_iff_covered`, it suffices to find an invariant of `StageLSR BStar` excluding `Covered PStar S`. Exhaustive depth-1 (61 states) and depth-2 (18,819 states) enumeration from `BStar` under `(R, T, T⁺, LSR₁)` finds 0 counterexamples to an 8-part invariant anchored at the unique `B*`-bottom `a₀` `[computation]`:
     - Components 1–6 (`No3_3`, `TopInLe2`, `No3IntoA0`, `NoBStarBelow`, `UniqBStar`, `No2AboveA0ToTop`) are closed under both `StepData` and `LSRData` `[hand]`.
     - Component 8 (`InvC`: `u < v < w < c`, `a ≤ v`, `S.rel a c = 3`, `S.rel u w = 3`, `2 ≤ S.rel v w → S.rel w c < 2`) is closed under both `StepData` and `LSRData` `[hand]`.
     - **Exact sticking point** `[hand]`: Closing Component 7 (`InvA0`, excluding `(u, v, w)` with `v < a₀`, `S.rel u w = 3`, `2 ≤ S.rel v w`, and `w` reaching `≥ a₀`) under `StepData` requires either:
       (a) handling `T⁺` copying `w = sd.Y k < a₀` past `a₀` (`u < v < sd.a < sd.Y k < a₀ < sd.d`, `2 ≤ S.rel sd.a sd.d`) when `InvA0` only restricts `w`, or
       (b) handling `c' = sd.ins kc` (`x < p < sd.a ≤ sd.Y kc < y < sd.d`) if `InvA0`/`InvC` use jumping reachability `Reaches2`/`Reaches2Below`.
2. **Higher-arity / parameterized `LSR_k` calculus** `[conj]`: Even after `¬ DerivesLSR BStar PStar` is formalized, whether adding the full multi-point rule `LSR_k` (justified semantically by `limit_source_reflection_param`) makes order-3 derivations complete remains open `[source]`.

## `#print axioms` Output (verbatim) `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.limit_source_reflection_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.LSRData.isClosure_LSR1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.derivesLSR_iff_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.derivesLSR_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.hasPatCoverTop_PStar_iff_BStar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.PStar_not_derivesLSR_plus_BStar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Summary of Constructions & Proof Structure

- **General law (`limit_source_reflection_param`)** `[Lean]`: Extends `GeminiPatOrdHigherLSR` / `GeminiPatOrdPairPA` from 0 parameters to arbitrary `k : ℕ` parameters `b : Fin k → O` inside `(a₀, a₁)` with `R 2 (b i) a₁`, valid for all `m ≥ 3` in every pure or additive presentation `presents A bb R` (`∀ r, 1 ≤ r → r ≤ m → A r`).
- **Rule `LSR₁` & Soundness (`LSRData`, `isClosure_LSR1`, `derivesLSR_iff_covered`, `derivesLSR_sound`)** `[Lean]`: Formalizes 1-point `LSR₁` (`a < c < d`, `a ≤₃ c`, `c ≤₁ d`, `a ≤ u`, `a ≤₂ u`, inserting `p₀ < emb a` and `δ < emb u` with `p₀ ≤₂ emb a`, `p₀ ≤₃ δ`), proves `lsd.lsrRel` is the exact pattern closure `IsClosure`, proves D-and-W-last (`derivesLSR_iff_covered`), and proves soundness (`derivesLSR_sound`) in every presentation `presents A bb R` (`A 1 ∧ A 2 ∧ A 3`).
- **Order-3 pair `(PStar, BStar)`** `[Lean]`: `BStar` (size 4: `0 ≤₃ 1, 0 ≤₃ 2, 1 ≤₂ 2, 0 ≤₂ 3, 1 ≤₁ 3, 2 ≤₁ 3`) and `PStar` (size 7: `BStar` extended by `p₀ < b' < a₀` and `δ ∈ (a₁, a₂)` from `limit_source_reflection_param` with `k = 1`). Proves `DerivesLSR PStar BStar`, `HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ`, realizability `BStar_realizable` via `(0, 1, 3, 4)` in `patternQ 4 4` (`RoadPatOrdNotCN` / `GeminiPatOrdRefuteAllCN` `[source]`), and `¬ DerivesLSR PStar (plus BStar)`.
