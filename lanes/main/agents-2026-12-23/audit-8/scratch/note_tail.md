
## (f) Checks
- `tools/build.sh`: the five new modules built in the official folder, EXIT 0 (`scratch/build8.log`, `build8b.log`: summary in `build-summary.log`).
- `scratch/Axioms8.lean`: every constant of the five new and the six audited modules uses at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
- `scratch/names8.py`: every theorem name in the texts of slow-growing and in the new headers is declared.
- Not done: proofs were not read; the statements of modules that no text names were not read; older lanes before 22 December were not searched.

## (g) Corrections, old and new text (`scratch/fix8.py`)
