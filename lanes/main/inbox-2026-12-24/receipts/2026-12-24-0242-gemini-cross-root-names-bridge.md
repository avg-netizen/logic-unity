## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Exact Bridge Between Rank Naming (`NamesC`, `NamesA`, `MainQuestion`) and Comparison / Arithmetic

- **Date:** 2026-12-24 02:42 CST
- **Target:** Row 1 of `lanes/main/BLOCKED-OPUS56.md` (`RoadCrossRootMainOpen.lean` §1: `MainQuestion`, `NamesA`, `NamesC`, and `Names Wide.OrdW`; bridging to §4: `CompareC`, `CompareA`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0242-gemini-cross-root-names-bridge.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNamesBridge.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootNamesBridge`)

## Honest Scope Statement

This deliverable **does not** unconditionally prove `MainQuestion`, `NamesA`, `NamesC`, or `Names Wide.OrdW` — all four remain open. What it does prove (100% Lean-checked, zero `sorry`, standard axioms only) is the **exact computability-theoretic equivalence** between rank naming (`Names K`) and partial-recursive rank comparison (`ComparesAgainstCones K` / `ComparesOn K`), the **direct implications** `CompareC → NamesC`, `CompareA → NamesA`, and `CompareA → Names Wide.OrdW` (connecting §4 to §1 of `RoadCrossRootMainOpen.lean`, where previously only `MainQuestion → NamesA → NamesC` was formalized), and the **exact reductions** of `NamesC` and `NamesA` to computable `CutAddr` multiplication/exponentiation (plus `WideT` naming for `NamesA`) or a full computable `AtomsOk` table.

## Summary of Results (All Graded)

### 1. Exact Equivalence Between `Names` and Partial-Recursive Comparison (`Lean-checked`)

Let `InChainCone Q := ∃ n, Reaches (RoadCrossRoot.family epsStep n) Q`, let `ComparesAgainstCones K` assert the existence of a `Partrec` function `g : Pat × Pat →. Ordering` comparing valid tapes of `K` (of rank `< height εF`) against all chain-cone tapes, and let `ComparesOn K` assert the existence of a `Partrec` function comparing any two valid tapes of `K` with ranks `< height εF`.

- **`names_iff_comparesAgainstCones`** (`Lean-checked`): For every class `K : Pat → Prop`,
  `Names K ↔ ComparesAgainstCones K`.
  - Forward (`→`): compute a `CutAddr` for `P ∈ K` via `f`, compute a `CutAddr` for the chain-cone tape `Q ∈ OrdK` via `run (nameCl tabS)`, and compare them using the computable `ord3` comparison (`RoadCrossRootPlainArithNames`).
  - Backward (`←`): dovetail over pairs `(m, b)` where `m` decodes to a valid `CutAddr` `i` (`nm i = true`, walk tape `Q_i = cwalk (family epsStep i.1) i.2 ∈ InChainCone`) and `b` is the step bound for `c.evaln` of a `Nat.Partrec.Code` for `g` on `(P, Q_i)`; return `i` when `evaln` outputs `Ordering.eq`. Surjectivity of `CutAddr` below `height εF` (`Compose.named_iff epsilon_jump`) guarantees termination; single-valuedness of `g` guarantees soundness.
- **`names_iff_comparesOn`** (`Lean-checked`): Whenever `K` contains all chain-cone tapes (`∀ Q, InChainCone Q → K Q`), `Names K ↔ ComparesOn K`.
- **`namesC_iff_comparesOn`** (`Lean-checked`): `NamesC ↔ ComparesOn OrdC`.
- **`namesA_iff_comparesOn`** (`Lean-checked`): `NamesA ↔ ComparesOn Wide.OrdA`.
- **`mainQuestion_iff_comparesOn`** (`Lean-checked`): `MainQuestion ↔ ComparesOn (fun _ => True)`.

### 2. Direct Bridges from §4 (`CompareC`, `CompareA`) to §1 (`NamesC`, `NamesA`) (`Lean-checked`)

- **`compareC_implies_namesC`** (`Lean-checked`): `CompareC → NamesC`.
- **`compareA_implies_namesA`** (`Lean-checked`): `CompareA → NamesA`.
- **`compareA_implies_names_ordW`** (`Lean-checked`): `CompareA → Names Wide.OrdW`.

*Note on direction:* `CompareC` and `CompareA` refer to the specific library algorithms `cmpC tabS` and `Wide.cmpJ tabS`, so `CompareC → NamesC` and `CompareA → NamesA` are one-way implications (whereas `NamesC ↔ ComparesOn OrdC` and `NamesA ↔ ComparesOn Wide.OrdA` are exact equivalences for *arbitrary* partial-recursive comparisons).

### 3. Computable `AtomsOk` Tables (`Lean-checked`)

- **`nameCl_computable_of`** (`Lean-checked`): For any computable table `A : ℕ → Pat`, `Computable₂ (nameCl A)` (generalizing `Comp.nameCl_computable` from `tabS` to arbitrary computable tables via `r_Calc_Gen_nameCl`).
- **`names_namedC_of_computable`** (`Lean-checked`): For any computable `A : ℕ → Pat` with `AtomsOk epsStep A`, `Names (NamedC A)`.
- **`namesC_of_full_table`** (`Lean-checked`): If there exists a computable `A : ℕ → Pat` with `AtomsOk epsStep A` covering every epsilon number below `height εF` (`∀ a, ε_ a < height εF → ∃ k, Block (A k) (ε_ a)`), then `Cl A` covers all ordinals below `height εF`, `NamedC A = OrdC`, and `NamesC` holds.

### 4. Exact Reduction of `NamesC` and `NamesA` to `CutAddr` Multiplication & Exponentiation (`Lean-checked`)

Let `HasNameMulPow` assert the existence of computable `mulN, powN : CutAddr × CutAddr → CutAddr` computing ordinal multiplication and exponentiation on `denotesE epsStep`. (Note that `RoadCrossRootPlainArithNames` already proves computable addition, finite multiples, `· * ω`, subtraction, and leading `ω^(log ω x)` on `CutAddr`, while full multiplication and exponentiation on `CutAddr` remain open.)

- **`namesC_of_mul_pow`** (`Lean-checked`): `HasNameMulPow → NamesC`.
  - Built by replacing `opR epsStep A` in `blkNm` with `mulN`/`powN` (`blkNmOp`), proving computability via `rel_rec`, and plugging into `Joint.nameJ` via `r_Joint_nameJ`.
- **`namesA_of_mul_pow_and_wideT`** (`Lean-checked`): `HasNameMulPow → Names (fun P => ∃ U, P = stem ++ U ∧ Wide.WideT U) → NamesA`.
  - Extends `leafN` on `LeafC` with a step-bounded evaluator for the `WideT` namer, canonicalized via `canO`, covering all of `Wide.LeafA` and hence all of `Wide.BlkA` and `Wide.OrdA`.
- **`namesA_of_mul_pow_and_ordW`** (`Lean-checked`): `HasNameMulPow → Names Wide.OrdW → NamesA`.

### 5. Union Closure Under Partial-Recursive Tests (`Lean-checked`)

- **`names_union_of_test`** (`Lean-checked`): If `K₁` has a partial-recursive test on valid ranked tapes (such as `OrdK`, `OrdC`, `Wide.OrdW`, `Wide.OrdA`), then `Names K₁ → Names K₂ → Names (fun P => K₁ P ∨ K₂ P)`.
- **`names_ordC_union_ordW`** (`Lean-checked`): `NamesC → Names Wide.OrdW → Names (fun P => OrdC P ∨ Wide.OrdW P)`.

## Verification & `#print axioms`

Compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNamesBridge.lean` (`EXIT=0`, zero errors, zero warnings, no `sorry`, no `native_decide`):

```text
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_iff_comparesAgainstCones' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_iff_comparesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_iff_comparesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_iff_comparesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.mainQuestion_iff_comparesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareC_implies_namesC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareA_implies_namesA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.compareA_implies_names_ordW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.nameCl_computable_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_namedC_of_computable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_of_full_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesC_of_mul_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_of_mul_pow_and_wideT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.namesA_of_mul_pow_and_ordW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_union_of_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNamesBridge.names_ordC_union_ordW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
