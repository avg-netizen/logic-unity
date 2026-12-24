# Finished Gemini results, fourth part, and the root files (24 December 2026)

Author of the results: Gemini. Checker: Claude (Opus 5.6), a subagent, not Gemini. Read were the memos, the main statements, their definitions and hypotheses; the proofs were left to Lean. The three filed modules are byte for byte those of the inbox (`scratch/SHA256`). Page texts: `texts.py` (without `--apply` it only checks that each old text occurs exactly once; keys `5`, `15`, `25`, the last for rows 13 and 25).

## Missing

1. None of the main questions is decided: S_E = C_E, `ThirdJoint` and `NamesC` stay open.
2. Row 5: whether ε₀·ω^ω+ε₀·ω+ω is guarded, and where the next wall after ε₀·ω^ω is. Nothing in the module says where S_E lies.
3. Row 15: the exact constant for one call and L from 14 to 21 (for L = 20 it follows by counting from 2p ≥ L+3 [hand]); two or more calls.
4. Rows 13, 25: the epsilon numbers from φ(ω,φ(ω,0)) on and below C. The claim file aims at φ(α,β) in general and Γ₀; this is not reached, and the memo says so.
5. Four claims of Gemini still said CLAIMED at the end and were not opened, though Lean files for some lie in the inbox: `recover-stage-six`, `stage3-finite-fn-calculus-complete`, `meas-two-movers`, `meas-small-class-lean`. `seed-transport` (row 30) was not read.
6. Outdated comments in our modules, not changed: the header of `RoadCrossRootThirdCallRows` ("Not proved: …") and the comment at `ThirdJoint` in `RoadCrossRootMainOpen` ("The exact form L+16 ≤ 3p is open there too") are too weak since row 15 below.

## Row 5: `GeminiClosureEWallTower` — holds as stated, filed

`Wall`, `Guard`, `Reach`, `E` are ours, not defined again. No hypotheses; all on the ordinals. For every finite k:
- the first wall after ε₀·ω^(k+2) is ε₀·ω^(k+2)+ε₀·ω+3+k; nothing before it from ε₀·ω^(k+2) on is guarded (`wall_WT`, `reach_LT_WT`, `not_guard_LT_lt_WT`);
- after this wall W the walls repeat as from 0: (W+1)·n+r is a wall iff r is (`wall_DT_mul_add_iff`). So all walls below ε₀·ω^ω can be read off, level by level [hand, from these theorems and our `wall_iff`].

**The next wall after ε₀·ω³ is ε₀·ω³+ε₀·ω+4.** The guess in the memo before, ε₀·ω³+ε₀·ω²+ε₀·ω+3, is false.

**A law or a single case?** A law for all limits of walls below ε₀·ω^ω, by one induction on k. It ends at ε₀·ω^ω: nothing from there to below ε₀·ω^ω+ε₀·ω+ω is guarded (`not_guard_LOmTower_lt_add_omega`). At this last point the method stops, because the guard comes from chains of finite length k and the offset is now a limit. Three lemmas hold at any limit L with walls cofinal below it in a strong sense (`ClosedUnderD`): from a guard of L+ε₀·ω+2+k that also holds L, a wall (`wall_of_guardBoth`), and the transfer of reach from one such limit to another (`agreeBelow_succ`, `reach_of_blocks`). The guard itself is what is missing at further limits.

**The sufficient condition.** Walls are now known to be cofinal below ε₀·ω^ω. For S_E = C_E they must be cofinal below S_E, and `gap_stuck` needs the step at every limit of walls below S_E. So this is one more stretch, with a uniform law, and no statement on S_E.

Header of the file: its indices are shifted by one against the theorems (`LT k` = ε₀·ω^(k+2), not `LT (k+1)`), and it names a theorem `LT_succ_eq` that is not there (it is `LT_eq`). The memo has them right.

## Row 15: `GeminiCrossRootThirdCallSevenLean` — holds as stated, filed

- `treeIn_le_six`: no tape of the recursive class, at any rank, has a row of more than 6 entries. The only hypothesis is `TreeIn Q`, our definition.
- This is the statement N:third-one-call names as missing. **The few lines that apply it to `third_of_narrow` stand in the module itself**, so no module of ours was written: `narrow_call_all` (at most 2p-3 rows, for every tape of the class) and `third_one_call` (L+16 ≤ 3p from L = 22 on).
- Reason, from the memo: a lawful tape with such a row has at least the rank gain 1, the small Veblen ordinal (`lawful_V_ge_smallVeblenOrdinal`), and the leaves of the class have ranks below ε_(ω^ω).

The proof by hand of 14:52 (N:integrate-gemini-3) and its draft are superseded.

## Rows 13, 25: `GeminiCrossRootEpsTransfinite` — holds as stated, filed

Said DONE at about 16:11, so taken as well. φ(ω,x) lists the common fixed points of all φ(n,·) with n finite (`fVebOm`, the derived family of our known `fVeb`).
- `phiOmTopTab_spec`: a computable table of blocks for all epsilon numbers below φ(ω,φ(ω,0)), with the ε-jump in the cone (`AtomsOk epsStep`, the same condition as before). No hypotheses.
- `tabTrans_spec`, `names_tabTrans`, `op_below_phiOmTop`: joined with `tabW`; names for `NamedC tabTrans`, products and powers of names below φ(ω,φ(ω,0)).
- `namesC_of_phiOmTop_gap`: **`NamesC` now follows from such a table on [φ(ω,φ(ω,0)), C).** With `namesA_iff_namesC` also `NamesA`. The converse is not proved.
- `phiOmTop_lt_core`: φ(ω,φ(ω,0)) < C, so the gap is not empty in its bounds.
- `NamedC tabW` is contained in `NamedC tabTrans` (`named_tabTrans`). That `NamedC tabPhiOm` is contained too is not stated in the module.
- Our `next_known` still uses the older table; it could be widened to φ(ω,φ(ω,0)) by exchanging it (not done).

## Root files and MODULES.md

The three scripts named in N:clean-up-4 were run with `write`; the three new modules were added to their lists. State: 1e9d1ab. `RoadRootCrossRoot` now names as new end modules `NamesOrdEJump`, `StandInsSquare`, `WqoEOrd`, and by name the two CROSS-ROOT modules above; `GeminiCrossRootRowOrderMonotone` is no longer named, since `WqoEOrd` imports it. `RoadRootRest` names `GeminiClosureEWallTower`. The other four root files were up to date. MODULES.md: 894 modules `Road*`, 19 by Gemini in section 5.10.

## Checks

Each module was run alone against the library (`scratch/run.sh`, exit 0) and built officially; then the two changed root files (15728 jobs, exit 0, no "declaration uses"); `scratch/build-summary.log`. Printed axioms: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`. No safeguard stop.
