# L7: port of the December 13 results into logic-lineages (main thread, 2026-12-13/14)

Declaration-subset port into `logic-lineages/lean/Proofs/Dec12/I1/`, on top
of the ports L5 (seven general reductions) and L6 (rank of p_BO). Record on
the Lineages side: `notes/original-problems-2026-12-12/I1-CALIBRATION-UNITY.md`.
Record here: `tracks/A-reflection-algebra/notes/A-R984.md`.

| file | what |
| --- | --- |
| `ConeDec13.lean` | roots and constant traversal (labels CALIB, CLOSE, GEN, BO4, ALL7, UNION) |
| `cone_dec13_output.txt` | its output on the compiled files of commit `ceeb726` (not tracked; 1.9 MB; regenerate with the command in A-R984's Lineages record) |
| `port_dec13.py` | the generator: L6's `port_bo.py` with the changes listed in its docstring |
| `port_log_*.txt` | generator logs (dry run and real run) |
| `verify_dec13.py`, `verify_output.txt` | text comparison of every ported file with its source |
| `superseded/gen01/` | the eleven earlier files that were extended, as they were (tracked) |
| `superseded/gen02..04/` | files of this generator's own first run, replaced when the port was regenerated (not tracked) |

The L5 splitter is loaded from its source and patched in memory for four
constructs the earlier cones did not contain (`omit ... in`, standalone
`include`/`omit`, `noncomputable section`, `mutual ... end`). The L5 and L6
directories are not changed.
