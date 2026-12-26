# Row 35 (`pattern-order`, §§8–9): Incompleteness of `(D, W, R, T, T⁺, LSR₁)` at Order 3

## Main Lean Statements (with all hypotheses) `[Lean]`

Module: `LogicUnity.CrossRepo.GeminiPatOrdLSRRefute`
File: `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdLSRRefute.lean` (1,208 lines; compiles with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, 0 errors, 0 warnings, no `sorry`, no `native_decide`, does not import `RoadFiniteProofOrder`).
Imports `LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete` (where `BStar`, `PStar`, `DerivesLSR`, `DecidesLSR`, `CN_LSR`, `PStar_derivesLSR_BStar`, and `PStar_not_derivesLSR_plus_BStar` are defined and proved `[source]`).

```lean
theorem BStar_not_derivesLSR_PStar : ¬ DerivesLSR BStar PStar

theorem BStar_not_derivesLSR_plus_PStar : ¬ DerivesLSR BStar (plus PStar)

theorem PStar_BStar_undecided_LSR :
    DerivesLSR PStar BStar ∧ ¬ DerivesLSR PStar (plus BStar) ∧ ¬ DerivesLSR BStar PStar

theorem not_decidesLSR : ¬ DecidesLSR

theorem not_CN_LSR : ¬ CN_LSR
```

(No additional hypotheses: `BStar`, `PStar : Pat 3`, `DerivesLSR`, `DecidesLSR`, and `CN_LSR` are closed definitions in `LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete`.)

## Scope Verdict

This settles the Row 35 question for the 1-point `LSR₁`-extended order-3 pattern calculus `(D, W, R, T, T⁺, LSR₁)` (`pattern-order/NOTE.md` §§8–9, `BLOCKED-OPUS56.md` Row 35) in the negative—completing the syntactic half `B* ⊬_{LSR₁} P*` left open in `GeminiPatOrdLSRIncomplete` and proving `¬ DecidesLSR` and `¬ CN_LSR`—while leaving open whether higher-arity parameterized rules `LSR_k` (or another finite rule set) make order-3 derivations complete `[Lean]`.

## What Is Still Open

1. **Higher-arity / parameterized `LSR_k` calculus** `[conj]`: `GeminiPatOrdLSRIncomplete.limit_source_reflection_param` justifies an `LSR_k` rule family for arbitrary `k : ℕ` parameters `b_i ∈ (a₀, a₁)` with `b_i ≤₂ a₁` `[source]`. Whether adding `LSR_k` (for all `k`, or even `k = 1`) makes order-3 pattern derivations complete—or whether an even stronger reflection / multi-point rule is still missing—remains open `[source]`.
2. **Higher orders `N ≥ 4`** `[conj]`: The counterexample pair `(P*, B*)` is at order `N = 3`; whether `LSR₁` (or `LSR_k`) fails similarly at `N ≥ 4` is not formalized here `[hand]`.

## `#print axioms` Output (verbatim) `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.BStar_not_derivesLSR_PStar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.BStar_not_derivesLSR_plus_PStar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.PStar_BStar_undecided_LSR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.not_decidesLSR' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.not_CN_LSR' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Architecture `[Lean]`

By `derivesLSR_iff_covered` (`GeminiPatOrdLSRIncomplete` `[source]`), `DerivesLSR BStar PStar` implies `∃ S, StageLSR BStar S ∧ Covered PStar S`. Tracking the image `a₀ : Fin S.size` of `0 : Fin 4` in `BStar` through `sd.emb` (`StepData`) and `lsd.emb` (`LSRData`), define a triangle `Tri S u v w := u < v ∧ v < w ∧ S.rel u w = 3 ∧ 2 ≤ S.rel v w`. We prove by induction on `StageLSR BStar S` (`stageLSR_BStar_inv`) a 9-part invariant `Inv S a₀`:

1. `No3_3`: no chain `x < y < z` with `S.rel x y = 3` and `S.rel y z = 3`.
2. `TopInLe2`: `x < S.top → S.rel x S.top ≤ 2`.
3. `A0Le1`: `a₀ ≤ y → 1 ≤ S.rel a₀ y`.
4. `No2AboveA0ToTop`: `a₀ < x < S.top → S.rel x S.top ≤ 1`.
5. `NoTriTopLe2`: `Tri S u v w → w < d → S.rel w d ≤ 1`.
6. `TriUniqMid`: `Tri S u v w → v < q < w → S.rel q w ≤ 1` (each triangle has a unique middle witness).
7. `InvH`: `Tri S a q c → a < x < q < y → 1 ≤ S.rel q y → S.rel x y ≤ 1` (closed under `StepData` and `LSRData` using only `No3_3`; immediately implies `triangleG_inside`, excluding nested triangles `a ≤ v < q < w < c`).
8. `BStarAtA0Top`: every `B*`-configuration `(x, y, z, w)` (`Tri S x y z`, `z < w`, `1 ≤ S.rel z w`, `2 ≤ S.rel x w`) satisfies `x = a₀ ∧ w = S.top`.
9. `TriangleJ`: no triangle `(u, v, w)` spans a point `q` (`v < q ≤ w`) with `q = a₀` or (`q < a₀ ∧ 2 ≤ S.rel q a₀`).

Key structural steps: under `No3_3`, `LSRData` creates zero new triangles (`lsr_no_new_tri`), and `StepData` creates only four triangle types (`OO`, `II`, `OI`, `OII`, `step_tri_cases`), each lifting to a triangle in `S`. Given `Covered PStar S` via `f : Fin 7 → Fin S.size`, applying `BStarAtA0Top` to `{f 2, f 3, f 4, f 6}` forces `f 2 = a₀`, and applying `TriangleJ` to the triangle `(f 0, f 1, f 5)` with `q = f 2 = a₀` yields `False`.
