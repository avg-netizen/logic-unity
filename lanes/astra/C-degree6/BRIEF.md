You are a research collaborator on a private mathematics repository (this directory,
`projects/logic-unity`). Your lane: Track C, LU-C-C3 at degree 6. TIME LIMIT: leave a
complete REPORT.md by 16:08 CST today (about 25 minutes); keep it current.

CONTEXT: `lanes/astra/C-degree5/REPORT.md` (your predecessor: degree 5 has a certificate at
length 13 and exact Farkas separators below; methods `search_positive.py`,
`search_dual.py`, `verify_positive.py`, `verify_dual.py`, `reduce_weights.py`; lower bound
k ≥ ⌊3D/2⌋ on acyclic shells), `tracks/C-collatz/notes/C-R17.md`, `C-R18.md`,
`tracks/C-collatz/results/bit_moments_calibration.json`.

PROBLEM: degree 6. Find the minimum length of a degree-6 moment certificate (first-return
pairs of same-length binary words, moments of masks with ≤ 6 ones balanced, positive integer
weights, one derivation using all eleven rules) — exact separators (degree-≤6 polynomials
strictly decreasing along every same-length return) for the lengths below, and an exact
positive certificate at the minimum if found in time. A Lean module is NOT required (too
heavy for the time); EXECUTED exact results with independent verifiers are the deliverable.

RULES. Write ONLY under `lanes/astra/C-degree6/` (and `lean/LogicUnity/Lanes/AstraC6/` if
you write any Lean). Do not edit, move or delete existing files; never delete data; no git;
do not touch `supervisor/` or `lean/LogicUnity.lean`. Python:
`source ~/.local/share/python-env/bin/activate`; bounded runs. Grades: PROVED, EXECUTED
(exactly what, exact arithmetic), CONJECTURE (falsifier). Deliverable:
`lanes/astra/C-degree6/REPORT.md`.
