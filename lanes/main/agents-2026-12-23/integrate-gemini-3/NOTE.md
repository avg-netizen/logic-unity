# Finished Gemini results, third part (24 December 2026)

Author of the results: Gemini. Checker: Claude (Opus 5.6), a subagent, not Gemini. Read were the memos, the main statements, their definitions and hypotheses; the proofs were left to Lean. The filed modules are byte for byte those of the inbox (`scratch/SHA256`). Page texts: `texts.py` (old and new; without `--apply` it only checks that each old text occurs exactly once; `texts.py --apply 4` writes one row; `27` stands for rows 2, 8 and 27).

## Missing

1. **`seed-transport` (row 30) was not read, and nothing is said about it here.** The checker's own lane had been stopped on this row earlier in the day, with a notice not to go on with it. Another reader is needed; the question about the five statements of `seed_criterion` is not answered.
2. **`third-call-seven` (row 15) is not checked.** It is a proof by hand; the Lean draft was run once here and does not compile.
3. None of the main questions is decided: S = K, (F), RECOVER, `ThirdJoint` stay open.
4. Two further claims of Gemini on these rows still said CLAIMED when this was written, and were not opened beyond the claim: `gemini-recover-stage-six` and `gemini-third-call-seven-lean`.
5. No root file imports the four new modules yet.

## Row 4: `GeminiClosureILastCutHeads` — holds as stated, filed

S is a positive core in all statements on failures. Compared with ours:

| Statement | Against ours |
|---|---|
| `posCore_lastCut_changed_row`: last cut a, S < K. Then one fixed row with head p, a ≤ p < S, changes its truth value for signed copies arbitrarily late below S. p is a positive core, or S is its second next positive stage, only the last point of the row is S or later, and the direction is known (next line) | **new outside class I.** In class I it is our `core_head_row`. Our `last_cut_row` covers all cases, but for positive copies, and the head may be S or later |
| `noncore_changed_cofinal_dichotomy`: if a fixed row with a head that is no positive core changes for copies arbitrarily late, it is false at S and true cofinally below S, or true at S and false cofinally below S | **new** at a last cut. If cuts are cofinal below S, only the first occurs (`not_oscillates_of_cutLimit`), as in our `changed_gains` |
| `posCore_lastCut_eq_iff_kept`: exact form of S = K at a last cut | our `eq_iff_heads_kept`, **a little sharper**: finite sets from a on suffice, and of the rows with a head that is no positive core only those with one point at S or later |
| `eq_iff_exists_lateCoherent_agrees`, `classI_eq_iff_exists_lateCoherent_agrees`: S = K iff some ultrafilter of late copies gives the right truth values on these rows | **the same condition in other words** (`eq_iff_heads_kept`, `eq_iff_core_heads_kept`), one ultrafilter in place of all finite sets |
| `SplitRow.mem_b_of_eq_stepUp`, `lastObstruction_step_b_mem_or_limit` | our remark by hand in N:closure-i-head, now in Lean |

So it goes beyond our three modules in one respect: what was known for class I now holds at every last cut with S a positive core. No case is excluded, and S = K is no nearer to a decision.

Over-claims in the memo, not in the Lean statements:
- "`PosCoreI p`, so p = a, since `LastCut a S` forbids positive cores in (a, S)". The theorem says a ≤ p. `LastCut` speaks of cuts, not of positive cores.
- "If S ≠ K and `CutLimit S`, every V disagrees on some `Broken` row." `lateCoherent_disagrees_of_gap` has no `CutLimit`, and gives a row of one of the two kinds above, not a broken one.

## Rows 2, 8, 27: `GeminiWitnessForwardSplitBoundComplete` — holds as stated, filed

**The three results announced in the header of `…SplitBound` are proved here**, on the raised family, most of them under `Leveled` and for heights below 2^(q+8d), with 4d ≤ q:
1. Lower bound for bad rows. `split_low_gt_floor_threshold` says: if the triple exists, there **is** a bad low row with the bound. The header said that **every** bad row obtained by `Range.split` has it; the statement for a given row is `split_dot_retract_gt_jump`, whose hypotheses describe how the row was obtained. Also `floor_good_lift_residue_lt_bad`.
2. `cut_crossing_base_forces_triple` with its cases m = 0, 1, and `good_cut_crossing_at_firstFork_spawns_bad`.
3. `exists_firstBreak`, `exists_firstSeedLift` and the order between these heights; `strict_separation_blocks_good_firstFork_lift`.

They describe rows and close one way to a counterexample of (F). They settle no new case of (F); the memo says so.

## Rows 2, 8, 27: `GeminiWitnessForwardFirstCase` — holds as stated, filed

Let tower k = 2^(2^k). `Force.short k` asks whether the triple tower k ↦ tower (k+1) ↦ tower (k+2) exists.
- k = 0: no (`not_triple_2_4_16`). k = 1: yes (`triple_4_16_256`). k = 2: no (`not_triple_16_256_65536`). No hypotheses. k ≥ 3 is open; that the answer is no there is a conjecture of the memo.

**For the first open case n = 4d** the test at D = 2^d goes one way only: if D ↦ D² ↦ D⁴ exists, so does the triple of the family.
- d = 2 (k = 1): the triple of the family exists (`fork_d2`, q ≥ 8). This has no content for (F): no tape of the family with d = 2 has a request, since the requests i satisfy 2 ≤ i < d. The memo says that `Window` is empty here.
- d = 4 (k = 2), the smallest case with content, for example q = 32, n = 16: the test fails, so it says **nothing**. Whether 2^36 ↦ 2^40 ↦ 2^48 exists is open. Only the shortcut is gone.
- For general d, `window_four_iff_slice` (under `Leveled`, 4d ≤ q) is our reading of `window_four_iff` with rows `Slice` in place of `Low`; `bad_at_four_forces_firstFork`: a bad row at this height forces the triple.

So the first open case is still n = 4d, d ≥ 4, and still in two steps: does the triple exist, and if it does, the comparison at one height.

## Row 24: `GeminiRecoverTwoPoints` — holds as stated, filed

Statements read, nothing more. The movers z, z' are arbitrary, at any two limit ranks. Proved for two points:
- the same patterns, if the two points are equal (`two_invariant_of_eq`, any W); if no word of the finite set W sends one to the other (`two_invariant_of_no_edge`); for every W with a single word, of any depth (`two_invariant_singleton`);
- critical names are not enough: for a set of three words one pattern occurs for every mover, but never on its critical names (`two_not_named_witness`);
- all patterns of z over all finite W occur for z' **if and only if** `EqBandAtlas z n ⊆ EqBandAtlas z' n` for all n (`two_recover_iff_eqBandAtlas`). An entry of this finite table notes a word, between which critical points x and its image y lie, and which words also send x to y.

**Up to which stage:** the tables are equal for all n ≤ 5 (`eqBandAtlas_eq_through_five`). **Open from n = 6 on:** exactly this inclusion for every n ≥ 6 (`two_recover_iff_from_six`), so the question of row 24 is not answered in general; the memo says so. For patterns with words of index at most 5 and points below the critical point number 5 the transfer is proved (`two_invariant_below_gamma_five`).

The case n ≤ 5 rests on `GeminiRecoverAtlasBridge`, `…UnrelatedMovers`, `…2`, which are in the library and compile; the last two are not checked by us (of the first only the statement used, `atlas_eq_through_five`, was read here; it has no hypotheses on the movers).

## Row 15: `third-call-seven` — provisional, not checked

Claim of the memo: no tape of the recursive class has a row of 7 entries. With our `narrow_call` and `third_of_narrow` this would give the exact bound L+16 ≤ 3p for one call, for L ≥ 22. This is the statement that N:third-one-call names as missing. The memo itself leaves open 14 ≤ L ≤ 21 and two or more calls.
State: a proof by hand, sections 1 to 5 of the memo, not read here. The Lean draft contains only the first lemma (a comparison of two ordinals) and does not compile (`scratch/GeminiCrossRootThirdCallSeven.log`: unknown names, and two rewrites that fail). It is kept in `scratch/`, not in the library. The memo stays in the inbox: `2026-12-24-1452-gemini-third-call-seven.md`. Nothing may be built on it yet.

## Checks

Each of the four modules was run alone against the library (`scratch/run.sh`, exit 0), then one official build (`scratch/build-summary.log`). Printed axioms: propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.
