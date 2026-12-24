## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Full Recursive Closure of Low-Part Naming (`MDesc`/`MCnf`) Under Arbitrary Closing and Interior Words

- **Date**: 2026-12-24
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0223-gemini-cross-root-low-part-closure.md`
- **Target**: Remaining open sub-item of item #9 (`low-part-names`, `2026-12-24-0208-gemini-cross-root-low-part-compare.md` §2 item 3) in `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`ROADMAP.md` Queue → `CROSS-ROOT`, components 3, 4, 6).
- **Lean Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartClosure.lean` (`LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure`, 1,555 lines).
- **Build Command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartClosure.lean`
- **Build Result**: `EXIT_CODE=0`, zero errors, zero warnings, zero `sorry`, zero `native_decide`, zero custom axioms. No repository files under `/srv/vault/projects/logic-unity/` were edited.

---

## 1. Summary of Results & Grades

Every claim below is **Lean-checked** unless explicitly labeled otherwise.

| Claim / Component | Location in `GeminiCrossRootLowPartClosure.lean` | Grade |
|---|---|---|
| Mutually recursive nested low-part descriptors `MDesc` and CNF index sums `MCnf` (`base : Gen.Desc` or `part k Mp Mq J` where summands of `J : MCnf` may themselves be arbitrary `MDesc` terms with `coreBound ≤ u.rank`), with `MDesc.rank`, `MCnf.val`, `MFine`/`MFineSum`, `MDesc.Ok`/`MCnf.Ok`, and embeddings `MCnf.ofCnf` / `MDesc.ofExpr`. | Section 1 (`MDesc`, `MCnf`, `MDesc.Ok`, `MCnf.Ok`, `MCnf.ofCnf_ok`, `MDesc.ofExpr_ok`) | **Lean-checked** |
| Normal-form embedding `(toLAt : MDesc → LAt, toLTm : MCnf → LTm)` into `GeminiCrossRootLowPartTerms` preserving `Nf` and exact ordinal value (`toLAt_spec`, `toLTm_spec`), plus `rank_lt_height` (`M.rank < height εF`), exact decidable rank comparison `cmpM`/`cmpMC` (`cmpM_spec`, `cmpMC_spec`), and CNF addition `MCnf.add` (`MCnf.add_spec`, `MCnf.add_fine`). | Section 2 (`toLAt_spec`, `toLTm_spec`, `cmpM_spec`, `cmpMC_spec`, `MCnf.add_spec`) | **Lean-checked** |
| Structural relative-index calculation `(idM, idMC)` (plus `idExpr` on `Expr` to avoid `.idx` termination cycles), proven equivalent to `idA`/`idT` on normal forms (`idM_toLTm_eq`, `idMC_toLTm_eq`), preserving `Ok` and `MFineSum k` (`idM_ok_fine`, `idMC_ok_fine`), and satisfying the exact `LNear` offset bracket `offset (stage εF k) M.rank ∈ [t.val, t.val + 1]` (`idM_near`). | Section 3 (`idM`, `idMC`, `idM_toLTm_eq`, `idM_ok_fine`, `idM_near`) | **Lean-checked** |
| Runnable mutual block compiler `(mBlock : MDesc → Pat × List Line, mWrite : MCnf → Pat × List Line)` yielding `Recorded` for every `M.Ok` with `coreBound ≤ M.rank` (`mBlock_hits`) and `Written` for every `J.Ok` (`mWrite_hits`), together with sound and total chain-name compiler `nameM : ℕ → MDesc → Option CutAddr` (`nameM_sound`, `nameM_total`). | Section 4 (`mBlock`, `mWrite`, `mBlock_hits`, `mWrite_hits`, `nameM`, `nameM_sound`, `nameM_total`) | **Lean-checked** |
| **Headline recursive closure theorem `mPart_word_named`**: For any `MReads`-realized base `U₀` for `M₀` with `coreBound ≤ M₀.rank`, any `MReads`-realized parts `P, Q` for `Mp, Mq : MDesc` (`MFine k Mp`, `MFine k Mq`), any `o ≠ .opn`, and any valid word `e : Wrd` (`e.inc = some c`, `Digs (Fine k) c`), the resulting row `opRows o U₀ (e.den (inscribe (atBlock P) P (lifted epsStep k)) (slot U₀))` is `MReads`-realized by the new `MDesc.part k Mp Mq (MCnf.add (idM k Mp Mq M₀) (MCnf.ofCnf d))`, strictly exceeds `coreBound`, embeds into normal-form `LAt` below `height εF`, and has a sound, total chain name via `nameM`. | Section 5 (`MReads`, `mPart_word_named`) | **Lean-checked** |
| **Concrete nested-index witness**: Two-stage closing starting from `factorRows` (`coreBound`) with `P = Q = tape 0` (`ε_0`), first at stage `k = 1` (`witnessStage1`, rank `sectionAfter (stage εF 1) ε_0 ε_0 ω`) and then at stage `k = 0` (`witnessNestedIdx`, whose index sum `MCnf` contains `some witnessStage1` as a nested non-`GDesc` summand followed by `(none, nOne)`), both `MReads`-realized and named by `nameM` (`witnessNestedIdx_realized`), with kernel-verified (`rfl`) strict chain `ε_0 < C < witnessStage1 < witnessNestedIdx` (`witness_chain_cmpM`, `witness_chain_ranks`). | Section 5 (`witnessStage1`, `witnessNestedIdx`, `witnessNestedIdx_realized`, `witness_chain_cmpM`, `witness_chain_ranks`) | **Lean-checked** |

---

## 2. Architecture & Key Technical Points

Prior work (`GeminiCrossRootNonExprParts.lean`, `GeminiCrossRootLowPartTerms.lean`, `GeminiCrossRootLowPartCompare.lean`) established single-step low-part naming (`LDesc`, whose index `J : Cnf` could only contain `Expr` summands) and the `LAt`/`LTm` normal-form comparison/offset theory (`idA`/`idT`). What remained open in `BLOCKED-OPUS56.md` #9 was closing the descriptor language, the runnable block/name compiler, and the word-application step under **arbitrary nesting**—so that a newly closed low-part descriptor can itself serve both as a base/part (`Mp`, `Mq`, `M₀`) and as a summand inside the CNF index `J` of subsequent low-part closings.

1. **Mutual Descriptor & Index Algebra (`MDesc`, `MCnf`)**:
   - `MDesc` has two constructors: `.base (D : Gen.Desc)` (covering low stages `.low n` and `Expr`-based `.idx c`) and `.part (k : ℕ) (Mp Mq : MDesc) (J : MCnf)`.
   - `MCnf` is a mutual CNF list whose heads are `(Option MDesc, NONote)` rather than `(Option Expr, NONote)`, allowing arbitrary nested `MDesc` closings (with `coreBound ≤ u.rank`) to appear as summands in `J`.
   - `MDesc.Ok` requires `Dq.rank < sectionAfter (stage εF k) Dp.rank Dq.rank J.val` directly (alongside `J.val < sectionAfter ...` and `coreBound < sectionAfter ...`), which cleanly subsumes both nonempty `J` and the `s = []` case when embedding `Expr.move` via `MDesc.ofExpr`.

2. **Normal-Form Bridge & Structural Relative Index (`toLAt`, `toLTm`, `idM`, `idMC`)**:
   - `toLAt` / `toLTm` map `(MDesc, MCnf)` into the existing `(LAt, LTm)` calculus of `GeminiCrossRootLowPartTerms`, preserving `Nf` and exact ordinal rank (`toLAt_spec`, `toLTm_spec`). This immediately yields decidable total ordering `cmpM`/`cmpMC` certified by `cmpM_spec`/`cmpMC_spec`.
   - `idM` / `idMC` compute the relative index directly in `MCnf` (with a helper `idExpr` structurally recursive on `Expr` to avoid non-structural cycles through `.base (.idx c)`). `idM_toLTm_eq` proves `toLTm (idM k Mp Mq M) = idA k (.at (toLAt Mp) .z) (.at (toLAt Mq) .z) (toLAt M)`, transferring `idA_near` directly to `idM_near : LNear (stage εF k) M.rank (toLTm (idM k Mp Mq M))`.

3. **Runnable Mutual Block & Name Compiler (`mBlock`, `mWrite`, `nameM`)**:
   - `mBlock` and `mWrite` compile `(MDesc, MCnf)` mutually into `(Pat × List Line)` blocks using `chooseBaseR` (for `.part`, via the self-contained lemma `choose_specR_any` which handles arbitrary `(a, b)` including `a < coreBound` whenever `coreBound < y` via `core_diag` at `factorRows`) and `writeAmt`/`writeSum` steps for `MCnf` summands.
   - `mName` and `nameM` compile any `M.Ok` (both `< coreBound` via `lowName` and `≥ coreBound` via `mBlock` + `search`) to `Option CutAddr`, with `nameM_sound` and `nameM_total`.

4. **Unified Recursive Closure (`mPart_word_named`)**:
   - `MReads U M` packages `M.Ok`, `len : 0 < U.length`, `stepOf_row`, `row_bound`, and `row_rank` (`U.rank = M.rank`).
   - Given `MReads U₀ M₀` with `coreBound ≤ M₀.rank`, `MReads P Mp` and `MReads Q Mq` with `MFine k Mp` and `MFine k Mq`, any `o ≠ .opn`, and any `e : Wrd` with `e.inc = some c` and `Digs (Fine k) c`, `mPart_word_named` computes `d` with `opAmt o c = some d`, constructs `M' := .part k Mp Mq (MCnf.add (idM k Mp Mq M₀) (MCnf.ofCnf d))`, and proves `MReads U' M'`, `coreBound < M'.rank`, `(toLAt M').Nf ∧ (toLAt M').val = M'.rank`, `M'.rank < height εF`, and both `nameM_sound` and `nameM_total` for `M'`.
   - Because the output carries `MReads U' M'` and `coreBound < M'.rank`, it satisfies the exact preconditions of `mPart_word_named` again, as demonstrated concretely by the two-step nested-index witness `witnessNestedIdx_realized`.

---

## 3. Scope, Limitations, and Honest Assessment

In keeping with project standards, note plainly what this module does **not** prove:

1. **Closing and interior words only (`o ≠ .opn`)**: `mPart_word_named` handles closing and interior operations (`o ≠ .opn`, where `opAmt o c` produces a non-zero CNF increment `d` and strictly increases rank above `M₀.rank`). Open operations (`o = .opn`), which open a new unclosed slot without immediately producing a closed `sectionAfter` rank, are outside the scope of `mPart_word_named`.
2. **Base threshold (`coreBound ≤ M₀.rank`)**: `mPart_word_named` requires the base row `U₀` to satisfy `coreBound ≤ M₀.rank` (satisfied at the initial `factorRows` base and preserved automatically by every subsequent step via `coreBound < M'.rank`). Parts `Mp, Mq`, however, are unrestricted and may be arbitrarily low (`< coreBound`, e.g., `ε_0`, `ε_n`) or arbitrarily high nested `MDesc` closings.
3. **Structured `MReads` discipline, not raw `Pat` parsing**: `mPart_word_named` operates on structured `(U, M)` pairs tracked by `MReads U M` across word applications; it does not provide an inverse parser from arbitrary unannotated `Pat` tapes back into `MDesc`.
4. **No numerical claims below `ε₀`**: All ordinals constructed here are `≥ ε₀` (`ε_0`, `coreBound`, and `sectionAfter` values above `coreBound`), so `R1Calculator` checks below `ε₀` are not applicable. The finite structural ordering check `witness_chain_cmpM` is verified directly in the Lean kernel by `rfl`.

---

## 4. Verbatim `#print axioms` Output

From `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootLowPartClosure.lean` (`EXIT_CODE=0`, zero warnings, zero errors):

```text
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.toLAt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.cmpM_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.cmpMC_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.idM_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mBlock_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mWrite_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.nameM_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.nameM_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.mPart_word_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witnessNestedIdx_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witness_chain_cmpM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure.witness_chain_ranks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
