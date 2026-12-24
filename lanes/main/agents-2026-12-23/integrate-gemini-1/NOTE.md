# Finished Gemini results, checked and filed (24 December 2026)

Author of the results: Gemini. Checker: Claude (Opus 5.6), a subagent, not Gemini. Read were the memos, the main statements, their definitions and hypotheses; the proofs were left to Lean. The filed files are byte for byte those of the inbox (`scratch/SHA256`). Page texts: `texts.py` (old and new; without `--apply` it only checks that each old text occurs exactly once; `texts.py --apply 25` writes the texts of one row).

## Row 25: `GeminiCrossRootEpsLevel` — holds as stated, filed

What is proved, without hypotheses:
- `phiOmTab_spec`: `phiOmTab : ℕ → Pat` is `Computable`; every entry is a block of some ε_a whose ε-jump is reached from a tape of the standard chain (`AtomsOk epsStep`); every ε_a < φ(ω,0) is the rank of an entry. φ(ω,0) is the usual one: `⨆ k, fVeb k 0` with `fVeb 0 = ε`, `fVeb (k+1) = deriv (fVeb k)`.
- `emitK_spec`, the index rule for every finite level k: from a block of rank φ(k+1,a) and digits of y < φ(k+1,a) a block of rank φ(k+1,a+y). Its hypotheses (the block with its segment lies in place below the block of C) are met by all blocks of the table, so it is not empty.
- `tabPhiOm_spec`, `names_tabPhiOm`, `named_tabPhiOm`: joined with our `tabW`, a table for all epsilon numbers below H outside [φ(ω,0), C), and names for all of `NamedC tabPhiOm`, which contains `NamedC tabW`. That it is strictly larger is not stated.
- `op_below_phiOm`: product and power on names below φ(ω,0).
- `namesC_of_phiOm_gap`: `NamesC`, if there is a computable table with allowed entries for the epsilon numbers in [φ(ω,0), C). This is a hypothesis; nobody has such a table.

Against the question (blocked row 25: a general rule for *all* epsilon numbers below C): done for the finite levels, open from φ(ω,0) on. `NamesC` stays open. The memo says so itself; no over-claim. Gemini has a claim on the rest since 15:32 (`2026-12-24-1532-gemini-cross-root-eps-transfinite`).

Added by us, `RoadCrossRootNamesPhiOm`: `namesA_of_phiOm_gap` (the same table gives `NamesA`, by `namesA_of_namesC`); `zetaOm_lt_phiOm` (ζ_ω < φ(ω,0), so the new gap is smaller); `phiOm_mem_gap` (φ(ω,0) is an epsilon number below C, so the gap is not empty).

Build: `scratch/build-summary.log`; both exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`. Root file: `RoadRootCrossRoot` should import `RoadCrossRootNamesPhiOm` (brings in three modules, the third `GeminiCrossRootFreeBaseVeblen`); its counts are written by `check-gemini-3/scratch/roots.py`, so better run that again than edit by hand.

## Row 23: `GeminiWeakBaseAnyStepCover` — holds as stated, filed

Question: is "the first row begins with 3" needed for unique reading over a base step? **No.** `AnyStep.Base0` is our `Bat.Base` without the field `fst`; what is left: T is a function of the model, the number of rows is constant and not 0, and T(j) is a tape of rows for j ≥ 4. The definitions of the rows, tapes, order and covering are ours word for word with `Base0` for `Base` (compared by script: `Tb`, `Lb`, `mvR`, `RR`, `prt`, `Tp`, `tLt`, `tap`, `Rc`, `Cvr`, `rLt`). On old steps the tapes are the same (`prt_ofBase`).
- In every model of RCA₀: `unique_reading`, `prt_iff`, `tLt_prt`, `tp_lin`, `change`, `carry`, `tp_set`, `tp_Lin`; with KT(Σ) `tp_wo`, `tp_WO`; covering `Cvb.tree_rows`, `rows_change`, `cvr_change`, `cvr_clash`, with KT(Σ) `cvr_good`.
- Nine sentences `stp0…Sent` with the step as a set variable, their meaning in a model (`tru_stp0…`), derived in RCA₀; `kt_stp0WO_prv` and `kt_stp0Good_prv` from KT(Σ). Derivations by completeness, as in our older modules.
- On ℕ for the library's own `emitTape B`, every B ≠ [] (`emit_can0`, `emit_iff0`, `emit_wo0`); not empty: `badHeadB`, whose first row begins with 0.

Over-claim in the memo: the well-order is announced "in RCA₀"; the hypothesis KT(Σ) is in the Lean statement, but not in the memo's table. Not in Lean: the memo's remark that our old lemma `NB` is false without the condition. Not treated: a number of rows that changes with the place.

`GeminiWeakBaseAnyStep.lean` is not filed on its own: its whole text stands word for word in `…Cover`, with the same names, so the two could never be imported together.

## Row 14: `GeminiCrossRootRestDecided` — holds as stated, filed

`restDecided : Open.RestDecided` is literally our open statement. More than asked: `restK_computable : ComputablePred RestK`, for all tapes, without "valid" or "with a rank". `ordR_test`: a partial recursive test for `OrdR` that halts on all valid tapes with a rank. `RestK` is not empty (`innT_rest`, ours). No bound for the running time; `restKB` is not a program that Lean can run. Nothing follows for `NamesC`, `NamesA`, `MainQuestion`; the memo says so. The comment "OPEN" at `RestDecided` in `RoadCrossRootMainOpen` is now out of date (not touched).

## Row 26: `GeminiClosureEFirstLimit` — holds as stated, filed

Read and checked only, no work of our own. On the ordinals (`Ordinal.{0}`), no hypotheses, `Wall`, `Guard`, `E` are ours. With D = ε₀·ω+3 and l = D·ω: `not_guard_l`, `not_wall_l`; `next_guarded_eq_l_add_D` (l+D is the least guarded point from l on); `no_moved_between_l_and_l_add_D`; `wall_l_add_D`, `next_wall_eq_l_add_D`; `wall_l_add_D_add` (l+D+1+q is a wall iff q is). All three questions of row 26 are answered. For limits of walls in general only: rows with roof c do not move, and c reaches c+1 (`row_eq_at_limit_of_walls`, `reach_succ_of_limit_of_walls`). S_E = C_E stays open.

## Row 28: `GeminiTrackAExactTransfer` — holds as stated, filed

Read and checked only, no work of our own. All statements on pairs are under total F (`Leveled`).
- Yes at (0,9), (0,10), (0,12), (2,12), (2,16) and (2, `nStar`), 16 < `nStar` < κ₄. These are the five pairs that our table search had seen, now proved, and one more. (0,11) holds iff (0,7) holds.
- `no_rangeU_0_transfer_above_12`, `no_rangeU_1_transfer_above_7`: below κ₄ no element uᵢ·c, c any element of the algebra, sends a smaller m to an n ≥ 13 (i = 0) or n ≥ 8 (i = 1). This limits one method; it does not say that the pairs fail. For i = 2 there is no such statement.
- Only by computation, not in Lean: `nStar` ≥ 23.

`Limit.Exact` stays open; (0,7) is still the first pair not settled. "Unique smallest open pair" in the memo is again too strong a phrase for what is proved.

## Checks for rows 23, 14, 26, 28

Checked one by one against the library (`scratch/run.sh`), then one official build of the four, exit 0 (`scratch/build-summary.log`). All printed axioms among propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`. No root file imports the four yet.
