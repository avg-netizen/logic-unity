You are a research collaborator on a private mathematics repository (this directory,
`projects/logic-unity`). Your lane: Track A, the problem below. You own it. TIME LIMIT:
finish and leave a complete REPORT.md by 15:30 CST today (about 85 minutes from launch);
keep REPORT.md current as you go.

CONTEXT. Read `tracks/A-reflection-algebra/notes/A-R36.md` (translation Φ from patterns
of resemblance to Qi's rows: single-arc patterns ↦ markers with leaf children, rank
φ(−1+τ, 0), `lean/LogicUnity/TrackA/BridgeArc.lean`; the Γ₀ gadget family top = b·m + a·j
↦ m pending markers + x bare markers + limit row, rank veblenWith f_m (1+x) 0,
`BridgeGadget.lean`), `A-R35.md` (oracle census, `results/poral_census6.json`), `A-R37.md`
and `lanes/astra/A-beyond/REPORT.md` (ranks above Λ: nine rows of rank Θ = Λ^ω, lower
bounds), `lanes/astra/A-pending/REPORT.md` (Λ, `scoped_terms.py`). Another lane
(`lanes/astra/A-twomarkers`, files `lean/LogicUnity/Lanes/AstraA3/`) is working on two
double-copy markers inside one unit — do not duplicate that.

PROBLEM (LU-A-Q14): the mixed tops. On the reflection side, above the gadget G
(b ≤₁ c = b + a), the oracle gives: a ≤₁ d with d indecomposable ↦ ϑ(Ω²·ω) (= Λ, read);
a ≤₁ e with d < e indecomposable ↦ ϑ(Ω²·ω²); a second gadget (d, e = d + a, a ≤₁ e,
d ≤₁ e) ↦ ϑ(Ω³); tops mixing b-summands with further indecomposables. Questions: (1) which
row patterns correspond (guided by Φ: b-summands ↦ pending markers, a-summands ↦ bare
markers, indecomposables ↦ markers with children — what does a pending marker WITH
children, or a pending copy of a marker that has children, do?), checked against blp.py
and the executed term dictionary `lanes/astra/A-pending/scoped_terms.py`; (2) exact ranks
or lower bounds from the literal rows in Lean for the first of them (e.g. a pattern of
conjectured rank ϑ(Ω²·ω²) = φ(ω²,0,0)-reading, or ϑ(Ω²·(ω+1))), using the existing
calibration machinery (`Lanes/AstraA/Relative.lean`, `Pending.lean`, `LimitAction.lean`);
(3) an intrinsic statement of the values (like Λ's), with the standard-notation reading
marked as a reading. Use `tracks/A-reflection-algebra/code/poral_census.mjs` /
`poral_gadget.mjs` (oracle, read-only sibling project) for the reflection side if useful.

RULES. Write ONLY under `lanes/astra/A-mixed/` and `lean/LogicUnity/Lanes/AstraA5/`
(namespace `LogicUnity.Lanes.AstraA5`). Do not edit, move or delete existing files; never
delete data; no git; do not touch `supervisor/` or `lean/LogicUnity.lean`; never write
outside this directory. Lean: build only your own modules, no bare `lake build`, no clean;
files end with `#print axioms`; zero `sorry`, no `native_decide`, standard axioms only.
Python: `source ~/.local/share/python-env/bin/activate`; existing modules via
`sys.path.insert(0, 'tracks/A-reflection-algebra/code')`; bounded runs. Grades: PROVED,
EXECUTED (what, how many), CONJECTURE (falsifier), REFUTED. Deliverable:
`lanes/astra/A-mixed/REPORT.md`.
