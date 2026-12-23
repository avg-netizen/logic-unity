# CROSS-ROOT: Computable fuel bounds for walk-with-cuts navigators, `endpointE`, and `qiNormalizeC`

**Date:** 2026-12-22 23:39 CST  
**Roadmap target:** Queue — `CROSS-ROOT` (components 3, 4, 6; "Missing for more: ... fuel bounds" / "Still not done: ... fuel bounds")  
**Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2329-gemini-cross-root-nav-fuel-bounds.md`  
**Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNavFuelBounds.lean` (`LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds`)  

## Summary

In the existing `CROSS-ROOT` walk-with-cuts stack (`RoadCrossRootWalkCut`, `RoadCrossRootWalkHalt`, `RoadCrossRootWalkEnd`, `RoadCrossRootWalkNormal`) `[Lean]`, halting and completeness of `nav`, `nameFor`, `navD`, `navT`, `endpointE`, `leastRootC`, and `qiNormalizeC` are proved only existentially (`∃ fuel, ...`), via `Acc` well-foundedness of `StepR rawStep`.

This deliverable proves explicit, primitive-recursive fuel bounds depending only on target tape length (no existential fuel search) for all four layers `[lane]`, yielding fuel-free total computable deciders `navDTotal` (cone-name existence) and `endpointETotal` (chain-cone membership) and a fuel-free total computable least-root normalizer `qiNormalizeTotal` `[lane]`.

## Method & Main Results `[lane]`

1. **Cardinality bound on valid tapes of length `≤ L`**  
   - `validBound (L : ℕ) : ℕ := (L + 1) * (2 ^ (L + 3) * (L + 4)) ^ L`.
   - Every `Valid P` with `P.length ≤ L` has at each index `i < P.length` a strictly increasing row `P[i].1` whose last entry is `i + 2` (`RowAt (i + 1) P[i]`), so all row entries lie in `Fin (L + 3)` and the row is uniquely determined by its `Finset (Fin (L + 3))`. Moreover `StepAllowed P[i].1.length P[i].2` implies `P[i].2 ≤ P[i].1.length ≤ i + 3 < L + 4`.
   - `nodup_valid_length_le`: any duplicate-free list `ps : List Pat` of `Valid` tapes of length `≤ L` satisfies `ps.length ≤ validBound L` `[lane]`.

2. **Strict descent + no consecutive cuts + `child_exists` branch bound**  
   - Every step of `cwalk P ms` from `Root P` descends strictly in `Relation.TransGen (StepR rawStep)` (`cstep_trans` `[Lean]`). By `Acc` irreflexivity on `(raw_calls_accessible ra).transGen`, the list `callTapes P ms` of tapes at `.call` steps is duplicate-free (`callTapes_nodup`) `[lane]`.
   - Whenever `lcp P U + 1 < P.length`, cutting to `P.take (lcp P U + 1)` preserves `lcp` (`lcp_take_eq`), so `nav`, `navD`, and `navT` never emit two consecutive `.cut` steps (`NoConsecCut`), giving `ms.length ≤ 2 * (callTapes P ms).length + 1` (`length_le_two_mul_callTapes`) `[lane]`.
   - At every `.call` step, `P.length ≤ U.length + 1` (for `nav` / `navD`) or `P.length ≤ X.length` (for `navT`), and `child_exists` (`RoadCrossRootWalkHalt` `[Lean]`) forces the chosen call index `m` to satisfy `m ≤ target.length` (`pick_le_target_len`, `pickT_le_target_len`) `[lane]`.

3. **Explicit fuel bounds and fuel-free total functions `[lane]`**
   - **`nav` / `nameFor`:** `navFuel L := 2 * validBound (L + 1) + L + 2`.
     - `nav_bounded`: if `Root P` and `nav f P U = some ms`, then `nav (navFuel U.length) P U = some ms`.
     - `nameFor_bounded`: if `Jumps T F` and `nameFor T f n U = some ms`, then `nameFor T (navFuel U.length) n U = some ms`.
     - `nameFor_complete_bounded`: every cut-named tape `nameCut T i = some U` is found by `nameFor T (navFuel U.length) i.1 U`.
   - **`navD` (cone-name decider):** `navDFuel L := 2 * validBound (L + 1) + 2`.
     - `navD_bounded`: for every `Root P` and every `U`, `∃ r, navD (navDFuel U.length) P U = some r`.
     - `navDTotal P U := (navD (navDFuel U.length) P U).join`, with `navDTotal_sound`, `navDTotal_decides` (`navDTotal P U = none ↔ ¬ ∃ Q, Reaches P Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U`), and `navDTotal_names`.
   - **`navT` / `endpointE` (chain-cone membership decider):** `navTFuel L := 2 * validBound L + L + 2`.
     - `navT_bounded`: if `Root P` and `navT f P X = some ms`, then `navT (navTFuel X.length) P X = some ms`.
     - `endpointE_bounded`: if `Jumps T F` and `endpointE T f X = some i`, then `endpointE T (navTFuel X.length) X = some i`.
     - `endpointETotal T X := endpointE T (navTFuel X.length) X`, with `endpointETotal_sound` and `endpointETotal_iff` (`(endpointETotal T X).isSome = true ↔ ∃ n, Reaches (family T n) X`).
   - **`leastRootC` / `qiNormalizeC` (least-root normalizer):**
     - `leastRootFuel T i := navFuel (family T i.1).length`, `normFuel T i := navFuel (max (family T i.1).length ((nameCut T i).getD []).length)`.
     - `leastRootC_bounded`: for `Jumps T F` and any `i : CutAddr`, `∃ r, leastRootC T (leastRootFuel T i) i = some r`.
     - `qiNormalizeTotal T i := qiNormalizeC T (normFuel T i) i`, with `qiNormalizeC_bounded` (halting for every `denotesC T i a`), `qiNormalizeTotal_sound`, `qiNormalizeTotal_unique`, and `qiNormalizeTotal_iff` (`qiNormalizeTotal T i = qiNormalizeTotal T j ↔ a = b`).

## Limitations (Stated Plainly)

- **Theoretical, not runtime-practical fuel:** `validBound L = (L + 1) * (2 ^ (L + 3) * (L + 4)) ^ L` is super-exponential in `L`. It eliminates existential fuel witnesses (`∃ f, ...`) and establishes primitive-recursive decidability/totality, not a practical execution budget for concrete tapes.
- **Does not cover `digitsOf` / `readT` / `treeD` leaf budgets:** The tape-length pigeonhole bound applies to the walk-with-cuts navigators (`nav`, `nameFor`, `navD`, `navT`, `endpointE`) and `leastRootC` / `qiNormalizeC`, where every `.call` tape has length bounded by `target.length (+ 1)`. It does **not** bound the fuel of `digitsOf` (`dloop` in `RoadCrossRootDigitsOf`) or `treeD` / `readT` leaf budgets, where finite coefficients can grow without a tape-length bound.
- **Conditional on `Jumps T F` (or `Root P`):** All chain theorems (`nameFor_bounded`, `endpointETotal_iff`, `qiNormalizeTotal_*`) inherit the `Jumps T F` support hypothesis from `RoadCrossRootWalk*`, and `nav_bounded` / `navDTotal_decides` / `navT_bounded` inherit `Root P` (which includes `Ranked P`). This does not address rank existence (`∀ P, Valid P → Ranked P`) or prime-limit coverage (`mstar`).

## Verification

Compiled cleanly with zero errors and zero warnings via:

```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNavFuelBounds.lean
```

No `sorry`, no `native_decide`, no custom axioms. Verbatim `#print axioms` output:

```text
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nodup_valid_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nav_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nameFor_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nameFor_complete_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navD_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_sound' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_names' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navT_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointE_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointETotal_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointETotal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.leastRootC_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeC_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
