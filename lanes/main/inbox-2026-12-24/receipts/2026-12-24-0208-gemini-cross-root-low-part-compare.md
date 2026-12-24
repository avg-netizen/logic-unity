## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Decidable Rank Comparison (`cmpL`), Normal-Form Bridge (`toLAt`), and Arbitrary-Word Walk Naming for Nested Low-Part Descriptors

**Date:** 2026-12-24 02:20 CST
**Target:** Open follow-up sub-items of `BLOCKED-OPUS56.md` item #9 (`low-part-names`, `2026-12-23-2009-gemini-cross-root-low-part-names.md` §3 items 4–5), `ROADMAP.md` Queue → `CROSS-ROOT` (components 3, 4, 6).
**Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0208-gemini-cross-root-low-part-compare.md`
**Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartCompare.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare`, self-contained against repo `.olean`s: imports only `LogicUnity.CrossRepo.GeminiCrossRootNonExprParts` and `LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms`).

---

## 1. Summary of Results (All Graded)

Every theorem below is **Lean-checked** against the unmodified repository via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartCompare.lean` (`EXIT=0`, zero errors, zero warnings, no `sorry`, no `native_decide`, axioms restricted to `[propext, Classical.choice, Quot.sound]`). No numerical values strictly below $\varepsilon_0$ are asserted (`R1Calculator` applies below $\varepsilon_0$; the ordinal ranks treated here are cross-root ranks in $[\varepsilon_0, \mathrm{height}(\varepsilon_F))$).

### 1.1 Normal-Form Embedding & Decidable Rank Comparison on Nested Low-Part Descriptors (`LDesc`)

- **`toLAt : LDesc → LAt` and `toLAt_spec`** (*Lean-checked*): Embeds every valid nested low-part descriptor `L : LDesc` (`L.Ok`) into a normal-form term in `GeminiCrossRootLowPartTerms.LAt`:
  `(toLAt L).Nf ∧ (toLAt L).val = L.rank`.
  - Base descriptors `LDesc.base D` embed via `ofWideAt (ofD D)` (for `D.rank ≥ coreBound`) and `LAt.low m` (for `D = .low m`).
  - Nested part steps `LDesc.part k Dp Dq J` embed via `LAt.inj k (toLAt Dp) (toLAt Dq) (ofWideTm (Wide.ofCnf J))`, with normal-form side conditions (`J < rank`, `coreBound < rank`, fine level bounds) discharged directly from `L.Ok`.
- **`LDesc.rank_lt_height`** (*Lean-checked*): Every valid `L : LDesc` satisfies `L.rank < height εF`, inherited from `(toLAt L).Nf`.
- **`cmpL : LDesc → LDesc → Ordering` and `cmpL_spec`, `cmpL_lt_iff`, `cmpL_eq_iff`, `cmpL_gt_iff`** (*Lean-checked*): Defines `cmpL A B := cmpA (toLAt A) (toLAt B)` and proves `(cmpL A B).Compares A.rank B.rank` for all `A.Ok`, `B.Ok`.
- **`toLAt_eq_iff`** (*Lean-checked*): Canonical normal-form uniqueness: for `A.Ok` and `B.Ok`, `toLAt A = toLAt B ↔ A.rank = B.rank`.
- **`lt_part_iff` and `core_lt_part_iff`** (*Lean-checked*): Decidable kernel-computable characterisations of the `LDesc.Ok` strict inequalities (`cnfVal εF J < sectionAfter ...` and `coreBound < sectionAfter ...`) via `cmpTA` / `cmpA`.
- **`cmpL_ofPDesc`** (*Lean-checked*): Exact agreement with `GeminiCrossRootNonExprParts.cmpP` on all `PDesc` descriptors lifted via `ofPDesc`.

### 1.2 General Non-Epsilonness of `opAmt` Increments & Arbitrary-Word Walk Naming

- **`singleton_not_eps`** (*Lean-checked*): No single-term `Cnf` `[(q, g)]` with `0 < g.repr` evaluates to an epsilon number (`ω ^ cnfVal εF [(q, g)] ≠ cnfVal εF [(q, g)]`).
  - For `q = none`, uses `onote_lt_opow_self` (`o.repr < ω ^ o.repr` for all `o.NF`).
  - For `q = some w`, uses `w.val εF = ω ^ w.val εF` and `g.repr < coreBound ≤ w.val εF` to show `ω ^ (w.val εF + g.repr) = w.val εF * ω ^ g.repr ≥ w.val εF + w.val εF > w.val εF + g.repr`.
- **`add_opow_not_eps`** (*Lean-checked*): For any ordinals `x, α`, if `ω ^ α` is not an epsilon number then `x + ω ^ α` is not an epsilon number (using additive principality of `ω ^ α`: either `x < ω ^ α` so `x + ω ^ α = ω ^ α`, or `x ≥ ω ^ α` so `x + ω ^ α` is not additively principal).
- **`add_singleton_lt_section` and `add_opAmt_lt_section`** (*Lean-checked*): For every non-open operation `o ≠ .opn` (both `.cls` and `.inn`), any valid word increment `c` with `opAmt o c = some d`, and **any** ordinal `x`:
  `x + cnfVal εF d < sectionAfter (stage εF k) a b (x + cnfVal εF d)`.
  This removes the `Wrd.one` / `o = .cls` restriction from `2026-12-23-2009-gemini-cross-root-low-part-names.md` (which only proved `J < sectionAfter` for `+ ω^1` on closing words).
- **`lowPart_word_named`** (*Lean-checked*): Unified constructive walk-naming theorem lifting `lowPart_closing_named` to **arbitrary closing and interior words** (`o ≠ .opn`, arbitrary `e : Wrd` with `e.inc = some c`, `Digs (Fine k) c`) over any described base `D₀` with `coreBound ≤ D₀.rank`, with arbitrary `GDesc` parts `Dp, Dq` (handling all four regimes: both `≥ C`, left `< C`, right `< C`, and both `< C`), producing a valid `L : LDesc` with `L.Ok`, exact `Block` witnessing, and `nameL L = toLAt L` (so `(toLAt L).Nf ∧ (toLAt L).val = L.rank`).

### 1.3 Concrete Witnesses & Kernel-Verified Ordering Chain

- **`witnessBothLowInn_block`** (*Lean-checked*): Concrete **interior-row** (`o = .inn`) both-low witness `witnessBothLowInn` over `factorRows` with `Dp = Dq = .low 0` and index `J = [(some .seed, 0), (none, omegaNote)]` (value `C + ω^ω`, since `opAmt .inn [(none, 0)] = some [(none, omegaNote)]`), verified to be the exact `Block` rank of `opRows .inn factorRows (Wrd.one.den (inscribe (atBlock (tape 0)) (tape 0) (lifted epsStep 0)) (slot factorRows))`.
- **`witness_strict_chain`** (*Lean-checked*, every `<` proved by `rfl` via `cmpL_lt_iff`):
  $$\mathrm{witnessEps0} < \mathrm{witnessCore} < \mathrm{witnessBothLow} < \mathrm{witnessBothLowInn} < \mathrm{witnessLowPosL} < \mathrm{witnessNestedLow} < \mathrm{height}(\varepsilon_F).$$

---

## 2. Plain Statement of Scope & Limitations

To avoid overstating what is proved:

1. **Base and target regime:** `lowPart_word_named` still requires `coreBound ≤ D₀.rank` on the base block and produces a target with `coreBound < L.rank`. Words whose base is strictly below `coreBound` or whose target stays `≤ coreBound` are not covered.
2. **Operation restriction (`o ≠ .opn`):** `add_opAmt_lt_section` and `lowPart_word_named` cover closing (`.cls`) and interior (`.inn`) operations. Open (`.opn`) rows do not have a positive `opAmt` increment (`amount_op` requires `o ≠ .opn`) and remain separate.
3. **Part grammar (`GDesc` vs. nested `LDesc` inputs to `lowPart_word_named`):** While `LDesc`, `toLAt`, and `cmpL` support arbitrarily deeply nested low-part descriptors (e.g. `witnessNestedLow`), `lowPart_word_named` takes `GDesc` parts (`Dp, Dq : Gen.Desc`) because `lowBlock` / `nonExpr_word_row` / `bothLow_word_row` operate on `Reads` for `Gen.Desc`. Lifting `Reads` and `lowPart_word_named` recursively to arbitrary `LDesc` parts (beyond single-step `GDesc` parts) is a natural next step.
4. **Constructivity vs. Mathlib `Partrec`:** `toLAt` and `cmpL` are total, kernel-reducible Lean functions (witnessed by `rfl` in `witness_strict_chain`), not yet packaged as Mathlib `Nat.Partrec` / `Primrec` codes on a Gödel numbering.
5. **Self-contained copy of `LDesc`:** Because `GeminiCrossRootLowPartNames.lean` lives in the inbox rather than the compiled repo `.olean` tree, `GeminiCrossRootLowPartCompare.lean` defines `LDesc` and its `lowBlock` machinery directly against the repo-compiled `GeminiCrossRootNonExprParts` and `GeminiCrossRootLowPartTerms` so it compiles standalone against the repo as-is.

---

## 3. Verbatim `#print axioms` Output

Command:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartCompare.lean
```

Output (`EXIT=0`, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.toLAt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.LDesc.rank_lt_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_lt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_gt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.toLAt_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.lt_part_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.core_lt_part_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.cmpL_ofPDesc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.singleton_not_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_opow_not_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_singleton_lt_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.add_opAmt_lt_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.lowPart_word_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.witnessBothLowInn_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartCompare.witness_strict_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
