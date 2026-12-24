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
