# CROSS-ROOT: Computable Epsilon Table with `AtomsOk epsStep` up to `φ(ω + 1, 0)` (Rows 13 & 25)

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2048-gemini-cross-root-eps-omega-plus-one.md`
- **Target**: Rows 13 & 25 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (Queue target `CROSS-ROOT` / `NamesC` in `ROADMAP.md`)
- **Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsPhiOmegaPlusOne.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne`, 579 lines)
- **Verification**: Compiled cleanly (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`) against the repository as-is via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsPhiOmegaPlusOne.lean`.

---

## 1. Summary of Results & Claim Grading

This note advances `LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite` (which covered all epsilon numbers below $\varphi(\omega, \varphi(\omega, 0))$) up to the first fixed point of $\varphi(\omega, \cdot)$, namely
$$\varphi(\omega + 1, 0) = \mathrm{deriv}\;\varphi(\omega, \cdot)\;0 = \sup_{m < \omega} \varphi(\omega, \mathrm{stairOm}\;0\;2^{m+1}) < \mathrm{coreBound},$$
narrowing the remaining `NamesC` gap to $[\varphi(\omega + 1, 0), \mathrm{coreBound})$.

| Claim | Grade | Formal statement / witness |
|---|---|---|
| `φ(ω + 1, 0) := deriv fVebOm 0` is a positive fixed point of `fVebOm = φ(ω, ·)` and equals `⨆ m, fVebOm (stairOm 0 (2^(m+1)))` where `stairOm a (n+1) = stairOm a n + fVebOm (stairOm a n)` | **Lean-checked** | `fVebOm_fix_phiOmPlusOne`, `phiOmPlusOne_pos`, `iSup_fVebOm_stairOm` |
| The 4-row segment `nextOmSeg p := stepOmPure p ++ [back p (p + 3)]` is a `Segment` advancing `Block U (fVebOm a)` to `Block (U ++ nextOmSeg (slot U)) (fVebOm (a + fVebOm a))`, and descends in place to `U ++ segOmPure U (slot U)` | **Lean-checked** | `nextOmSeg_segment`, `nextOmSeg_rank`, `inplace_nextOmSeg` |
| The `n`-th iterate `omegaIter n := Product.sequence omegaBase (nextOmSeg 8) n` has exact rank `fVebOm (stairOm 0 n)` | **Lean-checked** | `omegaIter_rank` |
| The 9-row tape `phiOmPlusOneTape := closeAt omegaBase (nextOmSeg 8)` has exact rank `φ(ω + 1, 0)` | **Lean-checked** | `phiOmPlusOneTape_rank` |
| A 19-step literal walk `phiOmPlusOneWalk` reaches `stem ++ phiOmPlusOneTape` from both `stem ++ factorRows` and `rawStep (stem ++ factorRows) 0`, yielding `InPlace factorRows phiOmPlusOneTape`, `InPlace factorRows (omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n)))` for all `n`, and `φ(ω + 1, 0) < coreBound` | **Lean-checked** | `phiOmPlusOneTape_walk`, `phiOmPlusOneTape_from_fs0`, `phiOmPlusOneTape_place`, `omegaIter_seg_place`, `core_entries_phiOmPlusOne`, `phiOmPlusOne_lt_core` |
| `phiOmPlusOneTab` is a computable `ℕ → Pat` table satisfying `AtomsOk epsStep phiOmPlusOneTab` (in fact `AtomsOk T` for every supported base `Jumps T F`) and containing a block for every `ε_ a < φ(ω + 1, 0)` | **Lean-checked** | `phiOmPlusOneTab_computable`, `phiOmPlusOneTab_ok`, `phiOmPlusOneTab_all`, `phiOmPlusOneTab_spec` |
| Joining `phiOmPlusOneTab` with `tabW` gives `tabOmPlusOne`, a computable `AtomsOk epsStep` table covering all `ε_ a < height εF` outside `[φ(ω + 1, 0), coreBound)`, settling product and power on all names below `φ(ω + 1, 0)`, preserving `NamedC tabW`, and giving `Open.Names (NamedC tabOmPlusOne)` | **Lean-checked** | `tabOmPlusOne_spec`, `op_below_phiOmPlusOne`, `named_tabOmPlusOne`, `names_tabOmPlusOne` |
| `NamesC` reduces to constructing a computable `AtomsOk epsStep` table for `[φ(ω + 1, 0), coreBound)` | **Lean-checked** | `namesC_of_phiOmPlusOne_gap` |

*Note on numerical standards*: Every ordinal in this module is $\ge \varepsilon_0$ (`φ(ω, 0)`, `φ(ω + 1, 0)`, `coreBound`), so no sub-$\varepsilon_0$ numerical values (and no `R1Calculator` `endpoint`/`intervalCheck` checks) arise. No values from Wilken's papers are used.

---

## 2. Construction Details

### 2.1 The 4-Row Iteration Segment `nextOmSeg` and 9-Row Witness `phiOmPlusOneTape`
Building directly on `GeminiCrossRootEpsTransfinite`:
- `stepOmPure p` (3 rows) lifts `Block U (fVebOm a)` to `Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1))`.
- Appending the single back-pointer row `back p (p + 3)` gives the 4-row segment `nextOmSeg p := stepOmPure p ++ [back p (p + 3)]`.
  - By `back_block` and `lift_rankOm`, `U ++ nextOmSeg (slot U)` has exact rank `fVebOm (a + fVebOm a)`.
  - By `inplace_back`, `U ++ nextOmSeg (slot U)` descends in place to `U ++ segOmPure U (slot U)`.
- Iterating `nextOmSeg 8` over `omegaBase` (`slot omegaBase = 8`, rank `φ(ω, 0)`) gives `omegaIter n := Product.sequence omegaBase (nextOmSeg 8) n` of exact rank `fVebOm (stairOm 0 n)`.
- Closing the loop gives the 9-row tape `phiOmPlusOneTape := closeAt omegaBase (nextOmSeg 8) = omegaTop ++ [nodeRow 8 12]`, whose rank is `⨆ m, fVebOm (stairOm 0 (2^(m+1))) = deriv fVebOm 0 = φ(ω + 1, 0)`.

### 2.2 Factored 19-Step Kernel Walk (`walkA ++ walkB ++ walkC`)
The 19-step walk `phiOmPlusOneWalk`:
```lean
[.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8,
 .call 0, .call 0, .call 0, .cut 11,
 .call 0, .call 0, .call 0, .call 0, .call 0, .cut 12]
```
is factored into `walkA` (9 steps), `walkB` (4 steps), and `walkC` (6 steps) through explicit intermediate literal tapes `fs0Tape`, `mid9`, and `mid13`, and recombined via `cwalk_append`. Factoring avoids call-by-name re-reduction of `rawStep (stem ++ factorRows) 0` inside `decide +kernel`, keeping verification fast (~15s total).

### 2.3 Computable Table `phiOmPlusOneTab`
For any `ε_ a ∈ [φ(ω, 0), φ(ω + 1, 0))`, since `⨆ m, fVebOm (stairOm 0 (2^(m+1))) = φ(ω + 1, 0)`, there exists `idx : ℕ` with `fVebOm (stairOm 0 idx) ≤ ε_ a < fVebOm (stairOm 0 (idx + 1))`. Since `stairOm 0 (idx + 1) = stairOm 0 idx + fVebOm (stairOm 0 idx)`, `vebOm_interval` yields `y < fVebOm (stairOm 0 idx)` with `fVebOm (stairOm 0 idx + y) ≤ ε_ a < fVebOm (stairOm 0 idx + y + 1)`.
- `hiOmIterTab n` decodes `idx := n.unpair.1`, constructs `omegaIter idx`, applies `stepEmitOm` to reach `fVebOm (stairOm 0 idx + y)`, and then either stops (if `ε_ a = fVebOm (stairOm 0 idx + y)`) or applies `stepEmit` + `descend` through the finite Veblen levels `fVeb k` down to `ε_ a`.
- Computability of `omegaIter` is proved via the extensionally equal primitive-recursive helper `omegaIterRec` (`c_omegaIterRec`, `c_omegaIter`), avoiding unfolding `Product.sequence` inside `comp`.
- Zipping `phiOmTab` (below `φ(ω, 0)`) and `hiOmIterTab` (on `[φ(ω, 0), φ(ω + 1, 0))`) gives `phiOmPlusOneTab`.

---

## 3. Scope, Limitations & What Remains

Plainly stated, this result is **not** yet a full resolution of `NamesC` (Row 25):
- `phiOmPlusOneTab` covers `[0, φ(ω + 1, 0))` and `tabOmPlusOne` covers `[0, φ(ω + 1, 0)) ∪ [coreBound, height εF)`.
- The remaining gap is **`[φ(ω + 1, 0), coreBound)`**, which still lies below `φ(ω + 2, 0)`, `φ(ω · 2, 0)`, `Γ₀`, and `coreBound` (`ψ₀(Ω^Ω)` / Bachmann-Howard core).
- Advancing past `φ(ω + 1, 0)` to `φ(ω + 1, α)` and `φ(ω + k, 0)` (and ultimately toward `Γ₀` and `coreBound`) will require iterating the `closeAt` / `nextOmSeg` construction uniformly as a parameterized segment (just as `feed k` parameterized the finite Veblen levels) and proving in-place reachability of the resulting nested closures from `factorRows`.

---

## 4. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootEpsPhiOmegaPlusOne.lean
```

Output (`EXIT=0`):
```text
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTape_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOne_lt_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.omegaIter_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.omegaIter_seg_place' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_computable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.tabOmPlusOne_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.op_below_phiOmPlusOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.named_tabOmPlusOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.names_tabOmPlusOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.namesC_of_phiOmPlusOne_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
