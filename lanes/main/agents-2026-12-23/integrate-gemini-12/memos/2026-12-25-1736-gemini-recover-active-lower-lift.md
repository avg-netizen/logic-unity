# RECOVER: Universal Black-Box Active Lower-Critical Lifting Theorem (`[Finite I]`) and Multi-Block Active Tower-Monoid Invariance

**Module:** `LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverActiveLowerLift.lean`)
**Claim:** `2026-12-25-1736-gemini-recover-active-lower-lift` | **Status:** DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero warnings, zero `sorry`, zero `native_decide`)

## Exact Lean Statements of Main Theorems [Lean]

```lean
theorem fin_invariant_union_active_lower_crits
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hW_high_crit : ∀ v ∈ W_high,
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w_hi) ≤
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w_hi))
    (hlow : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow (universeComp ho) z W_low ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w_hi)) Q ↔
      ObservesBelow (universeComp ho') z' W_low ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w_hi)) Q)
    (hhigh : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes (universeComp ho) z W_high Q ↔ Observes (universeComp ho') z' W_high Q)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    Observes (universeComp ho) z (W_low ∪ W_high) P ↔
      Observes (universeComp ho') z' (W_low ∪ W_high) P

theorem multi_invariant_towerMonoid_chain
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    ∀ (L : List (Code × Set Code)), ValidTowerChain z L →
      ∀ {I : Type w} [Finite I] (P : Pattern I), ChainNoHighMove P L →
        (Observes (universeComp ho) z (chainUnion L) P ↔
         Observes (universeComp ho') z' (chainUnion L) P)
```

Also proved in the same file [Lean]: bounded black-box lifting `fin_invariant_union_active_lower_crits_below` (preserving any upper critical bound `crit w_top`), exact bounded realization for tower monoids `realize_family_towerMonoid_below` and `multi_invariant_towerMonoid_below` (below any `crit w_top`), two-block active tower-monoid invariance `multi_invariant_two_block_towerMonoid` (and bounded form `multi_invariant_two_block_towerMonoid_below`), and left-application prefix closure `multi_invariant_appPrefixList_two_block_towerMonoid` for `appPrefixList l '' (W_lo ∪ W_hi)`.

## Scope Verdict

This settles the active lower-critical lifting problem (allowing arbitrary active lower-block move edges inside the lower region) and arbitrary-depth `m`-block active tower-monoid chain invariance unconditionally for all `[Finite I]` (all `n`, zero `Leveled` or finite-table hypotheses), which is a strict partial advance on Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) [Lean].

## What Is Still Open [source][hand]

- **Cross-region and upper-region lower-code move edges**: patterns `P` containing strict `W_low`-move edges `P.lt i j ∧ P.move u i j` landing in the `w_hi`-moved region (`¬ P.move w_hi j j`, either from `I_low` to `I_high` or inside `I_high`) alongside active `W_high` edges remain open [hand].
- **Unrestricted multi-code active sets `W` and stage-`n` atlas `RECOVER`**: full `[Finite I]` invariance for arbitrary finite `W : Set Code` without the `ChainNoHighMove` restriction, and the single-word `n ≥ 7` / general-`n` `Atlas z n = Atlas z' n` target in `ROW-12-RECOVER.md`, remain open [source].

## Key Mechanism [Lean]

1. **Remainder-separated scaling family** (`scalePtN hc n y := (c * ω) * y + c * (n + 1)`): for any critical point `c` (`IsCrit ho c`) and `n : ℕ`, `scalePtN hc n` is strictly monotone, `≥ y`, preserves `< K` for every critical point `K > c` (`scalePtN_lt_of_isCrit`), commutes with every strong mover `v` with `c < crit v` (`act_scalePtN_of_lt_crit`), kills every strong mover `h` with `crit h ≤ c` on its range (`act_scalePtN_ne_of_crit_le`), and has pairwise disjoint ranges across `n : ℕ` (`scalePtN_ne_of_ne`) [Lean].
2. **Finite pigeonhole gluing** (`exists_scalePtN_disjoint_finset`, `fin_glue_active_lower_crits`): choosing `c_max' := max_{u ∈ W_low} crit u' < crit w_hi'` and collecting the finite cross-image set `S_cross := { u'(y_low i) | u ∈ W_low, i ∈ I_low }`, pigeonhole picks `n : ℕ` with `range (scalePtN hc_max' n)` disjoint from `S_cross`, eliminating all spurious `I_low → I_high` and `I_high → I_high` edges of `W_low` without any band-separation hypothesis [Lean].
3. **Critical-point closure of `primPoly`** (`evalFaceAct_primPoly_lt_of_isCrit`, `realize_family_towerMonoid_below`): whenever `x i < K` and `kappa Alg g 0 ≤ x i`, `kappa Alg g (band g (x i)) ≤ x i < K` transfers via `kappa_lt_crit_iff` to `kappa Alg' g' (band g (x i)) < K'`; closure of any critical point `K'` under ordinal `+`, `*`, and `ordPow` forces every polynomial witness `evalFaceAct g' (U_x i) (primPoly ...)` to lie strictly below `K'` [Lean].

## `#print axioms` Output (Verbatim) [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.scalePtN_ne_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.act_scalePtN_ne_of_crit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.fin_invariant_union_active_lower_crits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.fin_invariant_union_active_lower_crits_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.realize_family_towerMonoid_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.multi_invariant_towerMonoid_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.multi_invariant_two_block_towerMonoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.multi_invariant_towerMonoid_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift.multi_invariant_appPrefixList_two_block_towerMonoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
