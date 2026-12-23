# CROSS-ROOT: Closings with Non-Expression Described Parts

- **Date:** 2026-12-22
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2149-gemini-cross-root-nonexpr-parts.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNonExprParts.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootNonExprParts`, 1,572 lines; compiles cleanly against the unmodified repo via `/srv/vault/projects/gemini-mcp/bin/lean -j2` with zero warnings, zero `sorry`, zero `native_decide`)
- **Roadmap target:** CROSS-ROOT — *"closings with a part or letter that is not an expression value"* (Components 3, 4, 6), directly extending past the `Gen.Desc` boundary characterized by `RoadCrossRootGenExact.small_parts_outside` and `RoadCrossRootGenIff.describable_iff`.

---

## 1. Summary of Results (All Graded)

Every theorem below is **Lean-checked** in `LogicUnity.CrossRepo.GeminiCrossRootNonExprParts` (imports: `RoadCrossRootGenIff`, `RoadCrossRootGenName`, `DotCrossRootGapAll`).

### 1.1 General Part Index Extraction and Rank Law (Sections 1–2)
For any well-formed `Dp, Dq : Gen.Desc` with `PartsGeCore Dp Dq` (`coreBound ≤ Dp.rank ∨ coreBound ≤ Dq.rank`) and any stage `k : ℕ`:
- **`section_ge_core`** (**Lean-checked**): `coreBound ≤ sectionAfter (stage εF k) Dp.rank Dq.rank c` for every `c`.
- **`desc_rank_gt_one`** / **`desc_rank_pos`** (**Lean-checked**): `1 < D.rank` and `0 < D.rank` for every `D : Gen.Desc` (since every `ε_ x ≥ ε_ 0 > 1`).
- **`idxP` / `idxP_spec`** and **`idxDP` / `idxDP_spec`** (**Lean-checked**): Computable index extraction for `sectionAfter (stage εF k) Dp.rank Dq.rank` generalizing `idxS`/`idxDS` from `Fine k` expression parts `(u, v)` to arbitrary `Gen.Desc` parts `(Dp, Dq)` satisfying `PartsGeCore Dp Dq` (including `.low f` with rank `< coreBound` and non-expression `.idx c` with rank `≥ coreBound`).
- **`nonExpr_rank_law`** (**Lean-checked**): For `Dp.Ok`, `Dq.Ok`, `PartsGeCore Dp Dq`, `D.Ok`, and any non-empty `Gen.Good` `d` with `Digs (Fine k) d` and `Pos d`, setting `J := cnfAdd (idxDP k Dp Dq D) d`:
  $$\mathrm{level}(Dp.\mathrm{rank}, \mathrm{stage}_{\varepsilon}(k), Dq.\mathrm{rank})(\mathrm{offset}(\dots, D.\mathrm{rank}) + \mathrm{cnfVal}(\varepsilon, d)) = \mathrm{sectionAfter}(\mathrm{stage}_{\varepsilon}(k), Dp.\mathrm{rank}, Dq.\mathrm{rank}, \mathrm{cnfVal}(\varepsilon, J))$$
  with `Gen.Good J`, `FineSum k J`, `Pos J`, `J ≠ []`.
- **`nonExpr_word_row`** (**Lean-checked**): Lifts `nonExpr_rank_law` to actual tape blocks: for `Gen.Reads U D`, `Gen.Reads P Dp`, `Gen.Reads Q Dq`, `PartsGeCore Dp Dq`, any word `e : Wrd` with `e.inc = some c` and `Digs (Fine k) c`, and any closing or interior operation `o ≠ .opn`, the resulting row `opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U))` is a `Block` of exact rank `sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxDP k Dp Dq D) d))`.

### 1.2 Extended Canonical Description `PDesc` (Section 3)
`PDesc` extends `Gen.Desc` by a single constructor for non-expression-part closings:
- `.base (D : Gen.Desc)` — existing general descriptions (`.low f` and `.idx c`).
- `.part (k : ℕ) (Dp Dq : Gen.Desc) (J : Cnf)` — rank `sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)`, well-formed (`PDesc.Ok`) when:
  1. `Dp.Ok`, `Dq.Ok`, `PartsGeCore Dp Dq`,
  2. `¬ (isFineExprB k Dp = true ∧ isFineExprB k Dq = true)` (at least one part is not a `Fine k` expression),
  3. `Gen.Good J`, `FineSum k J`, `Pos J`, `J ≠ []`, and
  4. `cnfVal εF J < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)` (non-fixed point, ruling out collapse onto an expression fixed point `w`).
- **`partP` / `partP_spec`** (**Lean-checked**): Computable normalization of `(k, Dp, Dq, J)` into `PDesc` — collapsing onto `pureD w` when `J = [(some w, 0)]` and `isFixedByPartB k Dp Dq w = true`, and otherwise producing `.part k Dp Dq J` with `Ok` and exact rank preservation.
- **`PDesc.part_ne_base`** (**Lean-checked**): Strict disjointness — no well-formed `.part` has the rank of any `Gen.Desc`. This gives a clean, canonical partition `PDesc = base ⊔ part` directly matching the negative boundary of `describable_iff`.

### 1.3 Computable Exact Comparison and Canonical Uniqueness (Section 4)
- **`lexCmp` / `lexCmp_lt_iff` / `lexCmp_eq_iff` / `lexCmp_gt_iff`** (**Lean-checked**): Computable lexicographic comparator on `(k, Dp, Dq)`.
- **`cmpPartExpr` / `cmpPartExpr_spec`**, **`cmpPartBase` / `cmpPartBase_spec`**, **`cmpPartLt` / `cmpPartLt_spec`** (**Lean-checked**): Exact strict comparisons between `.part` and `Expr`, `.base`, and higher-lex `.part`.
- **`cmpP` / `cmpP_spec`** (**Lean-checked**): Total computable exact comparator `(cmpP A B).Compares A.rank B.rank` for all `A.Ok`, `B.Ok`.
- **`PDesc.unique`** (**Lean-checked**): Canonical uniqueness — `A.Ok → B.Ok → A.rank = B.rank → A = B`.

### 1.4 Constructive Walk-Name Compilation with Zero `Far` Gap (Section 5)
- **`history_eps`** (**Lean-checked**): `History E epsStep εF k log x → History E epsStep εF k log (ε_ x)` (proving via `sec_zero_coef` and `stage_mono` that every `Barrier (stage εF j) a b t` with `0 < t` is a fixed point of `ε_`).
- **`tape_here`** (**Lean-checked**): Every `DotCrossRootGapCompile.tape f` satisfies `Here (ceilingRows epsStep n) (tape f) (ε_ f.repr)` for all `n : ℕ`.
- **`descBlock` / `descBlock_hits`** (**Lean-checked**): Compiles any `D : Gen.Desc` with `D.Ok`, `FineDesc k D`, `lastDesc D ≤ n` into a `Here`-block and `History` log in `ceilingRows epsStep n`.
- **`partName` / `partName_hits`** (**Lean-checked**): For any `(PDesc.part k Dp Dq J).Ok` with `coreBound ≤ Dp.rank`, `FineDesc k Dp`, and `FineDesc k Dq`, constructs a walk `m : List Step` with `denotesC epsStep (partStage k Dp Dq J, m) (PDesc.part k Dp Dq J).rank`.
- **`nameP` / `nameP_sound` / `nameP_total`** (**Lean-checked**): Sound and **unconditionally total** (zero `Far` hypothesis) walk-name compiler for all `P : PDesc` satisfying `P.Nameable`.
  - **`nameP_total_base`**: Unconditional totality for every `Gen.Desc` (eliminating `Far` from `RoadCrossRootGenName.nameG_total` by routing `.low f` through `DotCrossRootGapCompile.name`).
  - **`nameP_total_part_zero`**: At `k = 0`, `FineDesc 0 D` holds automatically for every `D.Ok`, so `nameP_total_part_zero` requires only `okP` and `coreBound ≤ Dp.rank`.

### 1.5 Concrete Witnesses Outside `Gen.Desc` (Section 6)
Three concrete `PDesc.part` witnesses are verified strictly outside `Gen.Desc`, with `cmpP`-certified ordering:
1. **`witnessLowCoeff`** (`k = 0`, `Dp = pureD .seed` of rank $C$, `Dq = .low 0` of rank $\varepsilon_0 < C$, `J = [(none, nOne)]` of value $\omega$):
   - `witnessLowCoeff_block` (**Lean-checked**): Realized by the explicit closing row `opRows .cls factorRows (Wrd.one.den (inscribe (atBlock factorRows) (DotCrossRootGapCompile.tape 0) (lifted epsStep 0)) (slot factorRows))`.
   - `witnessLowCoeff_outside` (**Lean-checked**): Rank $\neq D.\mathrm{rank}$ for every `D.Ok`.
   - `witnessLowCoeff_named` (**Lean-checked**): Constructively named by `nameP`.
2. **`witnessNonExprIdx`** (`k = 0`, `Dp = pureD .seed` of rank $C$, `Dq = .idx [(some .seed, nOne)]` of rank $\varepsilon_{C \cdot \omega} > C$, non-expression, `J = [(none, nOne)]`):
   - `witnessNonExprIdx_outside` (**Lean-checked**): Rank $\neq D.\mathrm{rank}$ for every `D.Ok`.
   - `witnessNonExprIdx_named` (**Lean-checked**): Constructively named by `nameP`.
3. **`witnessLowPos`** (`k = 0`, `Dp = .low 0` of rank $\varepsilon_0 < C$, `Dq = pureD .seed` of rank $C$, `J = [(none, nOne)]`):
   - `witnessLowPos_outside` (**Lean-checked**): Rank $\neq D.\mathrm{rank}$ for every `D.Ok`.
4. **`witnesses_ordered`** (**Lean-checked**): `witnessLowPos.rank < witnessLowCoeff.rank < witnessNonExprIdx.rank`, proved directly by evaluating `cmpP` and applying `cmpP_spec`.

---

## 2. Scope Limits and Honest Caveats

This result is strictly a **one-step extension** over `Gen.Desc` with `PartsGeCore`, and does not yet close the entire CROSS-ROOT space:
1. **Both parts below `coreBound` (`Dp.rank < coreBound ∧ Dq.rank < coreBound`):** Not covered. `PartsGeCore Dp Dq` requires `coreBound ≤ Dp.rank ∨ coreBound ≤ Dq.rank` so that `sectionAfter (stage εF k) Dp.rank Dq.rank c ≥ coreBound` and offsets against `Gen.Desc` align with $\varepsilon$-fixed points.
2. **Walk-name compilation side-conditions (`PDesc.Nameable`):** `partName_hits` and `nameP_total` require:
   - `coreBound ≤ Dp.rank` (because `choose_specR` anchors against `factorRows` via `from_axis`, which needs `coreBound ≤ a`; thus `witnessLowPos` is described, canonical, and ordered by `cmpP`, but is **not** yet covered by `nameP_total`).
   - `FineDesc k Dp ∧ FineDesc k Dq` (automatic for all `.low f` at every `k`, and automatic for all `D.Ok` at `k = 0`, but non-trivial for `.idx c` parts at `k ≥ 1`).
3. **One-step vs. recursive nesting:** `PDesc.part` takes `Gen.Desc` parts `Dp, Dq` and a `Gen.Good` CNF `J`. Iterated closings whose parts or CNF letters are themselves `.part` values require promoting `PDesc` to a mutually recursive description type and extending `writeFS` to `.part` digits.
4. **Raw-tape recognition:** `nonExpr_word_row` and `partP` operate on already-described parts (`Gen.Reads`); no `symD`-style raw-tape parser into `PDesc` is built here.

---

## 3. Verbatim `#print axioms` Output

Run command:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootNonExprParts.lean && echo LEAN_OK
```

Exact output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nonExpr_rank_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nonExpr_word_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.partP_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.PDesc.part_ne_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.cmpP_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.PDesc.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.partName_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nameP_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nameP_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessNonExprIdx_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessNonExprIdx_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowPos_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnesses_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
LEAN_OK
```
