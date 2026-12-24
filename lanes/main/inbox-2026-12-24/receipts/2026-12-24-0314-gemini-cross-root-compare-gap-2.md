## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: `GeminiCrossRootCompareGap2` builds and passes the joint audit. Refuting CompareA/CompareC repeats Codex's repaired `GeminiCrossRootCompareGap` (2026-12-23 filing); the new part is the extra bridge lemmas.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Refutation of `Open.CompareC` and `Open.CompareA`, and a strictly larger sound comparison (`cmpExt`)

- **Date:** 2026-12-24 03:20 CST
- **Target:** Item #17 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`Open.CompareC` and `Open.CompareA` in `LogicUnity.CrossRepo.RoadCrossRootMainOpen`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0314-gemini-cross-root-compare-gap-2.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootCompareGap2.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootCompareGap2`, compiles cleanly against the repo as it is via `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`).
- **Context note:** An earlier claim (`2026-12-23-1450-gemini-cross-root-compare-gap.md`, >12 hours old) left an unfinished draft `GeminiCrossRootCompareGap.lean` with compile errors in §§4–5 and no memo. This work delivers a fresh, clean, compiling module `GeminiCrossRootCompareGap2` with additional general bridge theorems and leaves the earlier draft and all repository files untouched.

---

## 1. Summary of Results (Graded)

1. **`¬ Open.CompareA` (`not_compareA`) — [Lean-checked].**
   `Wide.cmpJ tabS` does not answer on all pairs of `Wide.OrdA`. Specifically, the 24-row tape `Wide.newA ∈ Wide.OrdA` (of rank `Calc.zr εF 1`) has neither a term (`newA_not_hasT : ¬ HasT Wide.newA`, and `Wide.newA_outW`) nor a `tabS`-name (`newA_not_hasN : ¬ HasN tabS Wide.newA`). Hence `Wide.cmpJ tabS f Wide.newA Q = none` and `Wide.cmpJ tabS f Q Wide.newA = none` for every tape `Q` and every budget `f` (`cmpJ_none_newA`).

2. **`¬ Open.CompareC` (`not_compareC`) — [Lean-checked].**
   `cmpC tabS` does not answer on all pairs of `OrdC`. The 19-row tape
   $$
   \mathrm{badC} := \mathrm{stem} \mathbin{++} \mathrm{product}\;\mathrm{zetaRows}\;(\mathrm{Calc.pb}\;\mathrm{epsStep}\;0)
   $$
   belongs to `OrdC` (`badC_ordC`), has rank `Calc.zr εF 1` (`badC_rank`, via `mul_absorb` since `0 < deriv ε 0 < coreBound < Calc.zr εF 1`), lies outside `Wide.OrdW` (`badC_not_ordW`) and `HasT` (`badC_not_hasT`), and has no `tabS`-name (`badC_not_hasN : ¬ HasN tabS badC`, `badC_not_namedC : ¬ NamedC tabS badC`). The obstruction is that `zetaRows` has rank `deriv ε 0 ∈ (ε_(ε₀), coreBound)` (`eps_e0_lt_zeta`, `zeta_lt_core`), which lies outside `Cl tabS` (`zeta_not_cl`), so `opR_only` prevents `blkNm tabS` from naming any product/power with left factor `zetaRows`. Consequently, both `cmpC tabS` and `Wide.cmpJ tabS` return `none` on `(badC, Q)` and `(Q, badC)` for every tape `Q` and every budget `f` (`cmpC_none_badC`, `cmpJ_none_badC`).

3. **Literal mixed `OrdW`-vs-`OrdK` silent pair (`stubP_selfT_silent`) — [Lean-checked].**
   `Wide.stubP ∈ Wide.OrdW` (rank `ε_(coreBound + ω^ω)`, `stubP_rank`) has neither a `tabS`-name (`stubP_not_hasN`) nor an `OrdP` term (`stubP_not_hasT`), while `selfT 0 ∈ OrdK` (rank `Calc.zr εF 1`) lies outside `Wide.OrdW`. Because `Wide.cmpJ tabS` only bridges `OrdP` (not `Wide.OrdW`) to `HasN tabS` via `MidT`, `Wide.cmpJ tabS f Wide.stubP (selfT 0) = none` and `Wide.cmpJ tabS f (selfT 0) Wide.stubP = none` for every budget `f`.

4. **A strictly larger sound comparison `cmpExt` — [Lean-checked].**
   We define a pure budget-indexed comparison `cmpExt A f P Q` adding two sound mechanisms on top of `Wide.cmpJ A`:
   - **Epsilon-absorption in block naming (`cutAbsorb`, `blkNmExt`, `clauseExt`, `nameExt`):** if `U = product V W` with `V ∈ Wide.BlkA`, `W` named by `j` of epsilon rank `y` (checked soundly via `isEpsN` using `expR_eps`), and `0 < rank(stem ++ V) < y` certified by `cmpWToN`, then `j` soundly names `U` via `mul_absorb`.
   - **General `OrdW`-to-named middle-tape bridge (`cmpWToN`):** compares any `P ∈ Wide.OrdW` against any named ordinal `j` by searching for a middle tape `R ∈ Wide.OrdW ∩ HasN A` between them.

   Proved properties:
   - **Soundness on all ranked tapes:** `cmpExt_spec` — every answer `cmpExt A f P Q = some o` satisfies `o.Compares x y` for `HasRankRaw P x` and `HasRankRaw Q y`.
   - **Extension of `Wide.cmpJ` and `cmpC`:** `cmpExt_extends_cmpJ` and `cmpExt_extends_cmpC`.
   - **General `OrdW`-vs-`nameExt` bridge:** `cmpExt_answers_ordW_named` — answers in both directions on `(P, Q)` whenever `P ∈ Wide.OrdW`, `Q` has a `nameExt tabS` name, and some middle tape `R ∈ Wide.OrdW ∩ HasN tabS` has rank between `P` and `Q`.
   - **Strict enlargement on all exhibited silent pairs:** `cmpExt tabS` answers on `(badC, badC)`, `(badC, selfT 0)` (`cmpExt_answers_badC`), `(Wide.newA, Wide.newA)`, `(Wide.newA, selfT 0)`, `(badC, Wide.newA)` (`cmpExt_answers_newA`), and both orientations of `(Wide.stubP, selfT 0)` (`cmpExt_answers_stubP_selfT`, using the middle tape `midTape := stem ++ tapeW ((pureD .seed).add [(some .seed, 0)]) ∈ OrdZ ⊆ Wide.OrdW ∩ HasN tabS` of rank `ε_(coreBound + coreBound)`).

---

## 2. Plain Statement of Limitations (Where This Is Weaker Than It Looks)

1. **`cmpExt` is NOT proved total on `OrdC` or `OrdA` — [hand / open].**
   - `cutAbsorb` only handles products `product V W` where `W` has an epsilon rank strictly above `rank(stem ++ V)`. Products where epsilon absorption does not apply — e.g., `stem ++ product (Calc.pb epsStep 0) zetaRows` (rank `Calc.zr εF 1 * deriv ε 0`) or `stem ++ product zetaRows zetaRows` (rank `(deriv ε 0)^2`) — are still not named by `nameExt tabS`, because `deriv ε 0 ∉ Cl tabS`.
   - Similarly, `cmpWToN` requires a middle tape in `Wide.OrdW ∩ HasN tabS` between the two ranks; if two tapes straddle a gap containing no `OrdW ∩ HasN tabS` tape (or if one tape has neither a `Wide.OrdW` term nor a `nameExt` name), `cmpExt` remains silent.
   - Thus Item #17 is resolved negatively for the library's `Open.CompareC` and `Open.CompareA`, and positively for constructing a strictly larger sound comparison, while the broader question of whether *some* partial recursive comparison answers on all of `OrdC` or `OrdA` (or `NamesC`/`NamesA`) remains open.

2. **Formal `Computable` / `Partrec` proof for `cmpExt` — [open / not formalized here].**
   `cmpExt` is written as an ordinary computable Lean function with budget parameter `f : ℕ`, built from the same computable primitives (`Wide.cmpJ`, `Wide.valWF`, `nameJ`, `expR`, `cmpE`, `Wide.blkAQ`, `firstSome`, `nthT`) as `RoadCrossRootMainCompWide`, but we did not formalize `Computable (fun p => cmpExt tabS p.1 p.2.1 p.2.2)` in Mathlib's `PartrecCode` framework.

---

## 3. Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootCompareGap2.lean
```

Output (exit code 0, zero warnings/errors):
```text
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.not_compareA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.not_compareC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpJ_none_newA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpC_none_badC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpJ_none_badC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.stubP_selfT_silent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_extends_cmpJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_extends_cmpC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_ordW_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_badC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_newA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_stubP_selfT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
