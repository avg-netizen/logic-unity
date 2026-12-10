You are a research collaborator on a private mathematics repository (this directory,
`projects/logic-unity`). Your lane: Track C, the open problem below. You own the whole
problem: choose your own route, state your own conjectures with falsifiers, and report
obstructions as carefully as successes. A counterexample is as valuable as a proof.

THE PROBLEM (LU-C-Q5′). Yolcu–Aaronson–Heule's 11-rule string rewriting system for the
Collatz map is formalized in `lean/LogicUnity/TrackC/SystemT.lean` (`MatrixInterp d`:
non-negative real (d+1)×(d+1) matrices with last row e_last; `WeaklyOrients`: every rule
entrywise non-increasing; a rule is strict if its top-right entry strictly decreases).
Question: is there a real interpretation of dimension 3 (4×4 matrices) with first
diagonal entries ≥ 1 that orients all eleven rules weakly and at least one strictly?

KNOWN (kernel-checked; read `tracks/C-collatz/notes/C-R12.md` … `C-R15.md`, the previous
lane report `lanes/astra/C-triangular/REPORT.md`, `lean/LogicUnity/Lanes/AstraC/`,
`lean/LogicUnity/TrackC/ProofsAlternation.lean`, `ProofsEnds.lean`, `ProofsDim3.lean`,
`ProofsTrim.lean`):
- No in dimension ≤ 2; no in dimension 3 with natural entries; no if upper triangular
  (`dim3_upper_triangular_real`); no if an intermediate state is isolated.
- With M the leading 3×3 block of D_f, t = tr M, s = sum of principal 2×2 minors,
  d = det M: a strict rule forces s < 0 and d < 0 (`dim3_strict_residual`). In that
  region M has real eigenvalues, two positive and one negative (by hand, C-R15 §4).
- `negative_example`: a weakly orienting interpretation with s = d = −1, all rules
  equalities.
- The alternation principle (`ProofsAlternation.lean`): differences V(p uʲ x) − V(p uʲ y)
  obey the recurrence of the block of u; certificates are alternating chains or flows of
  derivations. Searches (C-R15 §3, `tracks/C-collatz/code/alternation_search.py`): no
  certificate for the residual region among binary words and short mixed suffixes —
  three alternations of four levels exist, none along ff, none matching 29 patterns
  impossible in the residual region. DO NOT spend the run enlarging those searches.

WHAT TO TRY (your choice; these are suggestions):
(1) The other letters. Everything above is about D_f only. What do the eleven rules
    force on the blocks of D_t, D_0, D_1, D_2 and on products such as D_f D_t — their
    invariants, their spectra, relations between them? The digit rules are entrywise
    matrix inequalities between products of two digit matrices (f0 → 0f, f1 → 0t,
    f2 → 1f, t0 → 1t, t1 → 2f, t2 → 2t); the marker rules involve only the first row of
    D_◁ and the last column of D_▷ on legitimate words. Is there a recurrence argument
    along tᵏ, along a digit, or along a mixed block whose coefficient signs are forced?
(2) Structure of the residual region. A negative eigenvalue of the block of f means an
    oscillating mode (a two-cycle among intermediate states, as in `negative_example`).
    Classify weakly orienting interpretations of dimension 3 with s < 0, d < 0: is the
    f-block forced to be (permutation-similar to) 1 ⊕ a 2×2 block with zero diagonal, or
    reducible in some other way? Do the end theorems (`theorem_right_col`,
    `theorem_left_row`), the no-isolated-state theorems, and the digit rules then force
    all rules to be equalities?
(3) A counterexample: an exact rational (or algebraic) interpretation of dimension 3
    with a strict rule, checked in Lean. Exact methods only (cylindrical or SMT with
    certificates, parametrized families solved by hand); numerical local search is a way
    to find a candidate, not evidence.
(4) Anything that settles a clean sub-region: e.g. t ≥ some bound, M with a zero row or
    column, D_◁ or D_▷ with prescribed support, digits commuting on the oscillating
    block.

WHAT WOULD COUNT. A Lean 4 proof of "no strict rule" for general real dimension 3; or a
verified counterexample; or a proved reduction of the residual region to an explicit
smaller family together with the exact surviving case.

RULES.
- Work only inside this directory. Write ONLY under `lanes/astra/C-residual/` (report,
  scripts, data) and `lean/LogicUnity/Lanes/AstraC2/` (Lean files, namespace
  `LogicUnity.Lanes.AstraC2`). Do not edit, move or delete any existing file (you may
  import the earlier lane's files); never delete data; do not run git; do not touch
  `supervisor/`; do not edit `lean/LogicUnity.lean`.
- Lean: build only your own modules, e.g.
  `cd lean && lake build LogicUnity.Lanes.AstraC2.Residual`. Other processes build other
  modules at the same time: no bare `lake build`, no clean. End each file with
  `#print axioms` of its main theorems; zero `sorry`, no `native_decide`, standard axioms
  only.
- Python: `source ~/.local/share/python-env/bin/activate`. Keep each run bounded (a few
  minutes) and say what was run.
- Grades: PROVED (kernel-checked), EXECUTED (say exactly what was run), CONJECTURE (with
  a falsifier), REFUTED. Do not present an unverified claim as proved.
- Deliverable: `lanes/astra/C-residual/REPORT.md` — exact statements, the Lean names and
  whether they build, the route, what failed and why, what you would do next. Keep it
  current as you go (the run may be interrupted).
