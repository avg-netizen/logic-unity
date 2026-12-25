# What waits for Lean (24 December 2026, 21:25)

The main machine comes first. The T14, a second computer, is for runs that would wait here more than about 5 minutes: `tools/t14.sh` (its first lines explain it); at 22:16 its processor was held at 400 MHz, about 12 times slower than here. On the main machine `check.sh` and `build.sh` go through `tools/guard.sh`: one run of ours at a time, 18 GB available at the start, stopped below 8 GB; no other way there. A file `tools/PAUSE` stops new runs.

In this order:

1. **mlSent ⟹ covcSent: done**, 24 December, 22:17 (d0c168f; claim `cover-upper`). `Uni.ml_covc`, `Uni.covc_iff_ml`, `Gts.SepKG.full_covc'` are built on the main machine; axioms propext, Classical.choice, Quot.sound.
2. **The full build: done**, 24 December, 22:26, at e6750b9 (2af48cc; `last-build/NOTE.md`): 16705 jobs, 2063 own modules in one import, no name clash. It includes 1, 4 and 5, not 3.
3. **Patterns of order 2: done**, 24 December (871025c, 03d9d82; `patterns-lean/NOTE.md`), after the full build and not in it.
4. **The form with h does not give the one for tapes: done**, 24 December, 22:18 (fcc5c55, 11f3b5f; claim `finite-tapes-h`). `FinTap.flm_sep`, `flm_sep_pa` are built on the main machine.
5. **The two highest separations: done**, 24 December, 22:25 (1da1043, fef2b01, e6750b9; claim `kt-order`), from the well-orders of M_Γ and F, not from the sentences. `Gts.OrdAG.full`, `Gts.OrdBG.full` are built on the main machine; axioms propext, Classical.choice, Quot.sound.

Nothing in a draft may be cited before Lean has accepted it.
