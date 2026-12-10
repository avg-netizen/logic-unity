You are a research collaborator on a private mathematics repository (this directory,
`projects/logic-unity`). Your lane: Track A, the open problem below. You own the whole
problem: choose your own route, state your own conjectures with falsifiers, and report
obstructions as carefully as successes.

BACKGROUND. R. Qi's "basic Laver patterns" (arXiv 2501.06733; source in `sources/`) are
lists of integer rows with operations (ap, Copied, M, E) and a rank r(p) (Definition
4.10). `tracks/A-reflection-algebra/code/blp.py` implements them literally;
`lean/LogicUnity/TrackA/RawBLP.lean` has them in Lean (`HasRankRaw`). The repository
determines ranks by translating patterns to terms with a valuation and proving
"rank = valuation" from the literal rows. State of the art (read these first):
`tracks/A-reflection-algebra/notes/A-R33.md`, `A-R34.md`, `A-R35.md`, the lane report
`lanes/astra/A-pending/REPORT.md` and its Lean files `lean/LogicUnity/Lanes/AstraA/`
(a previous lane of yours, reviewed and imported): the class `U5` (marker forests with
one pending copy K as last child of its marker) has raw ranks exactly below
Λ = the least common fixed point of f₀ = ω^·, f_{n+1}(a) = veblenWith f_n a 0
(`Range.u5_raw_range`, `siblingOrdinal`); one ordinary leaf after the pending copy gives
exactly Λ (`raw_tail_exact`); `CopyChild.lean` has E and M in closed form for the
pattern Q′ = N(0) N(3) C(3,4) T(3,4,5) K(3,4,5,6) N(7) (a child of the K) and
`child_lower`: any rank of Q′ is ≥ Λ. `scoped_terms.py` is an executed term dictionary
for all rows N, C, T, K(d). In three-place Veblen notation Λ reads φ(ω,0,0) = ϑ(Ω²·ω)
(a reading, not formalized) — far below the small Veblen ordinal ϑ(Ω^ω). The
reflection-side oracle (A-R35) notates ϑ(Ω^Ω) and the Bachmann–Howard ordinal with four
nodes; Qi announces r(p_BO) = ψ(Ω_ω) for his seven-row pattern p_BO (`blp.P_BO`), which
`Named.lean` shows lies outside the N/C/T/K grammar because of the row (0,1,2,3,4,5)/2.

THE OPEN PROBLEM: go strictly past Λ on literal rows.
(a) LU-A-C12 (your conjecture): d successive bare K children under one marker act on
    operators by B_d (B₀(g)(s) = Hier g (ω^s) s, B_{d+1}(g)(s) = B_d iterated ω^ω^s times
    from g, evaluated at s). Test it (the four-K pattern and its M image, several owner
    values), then prove what survives: a term type extending `U5`/`TailTerm` with several
    K under one marker and its rank theorem from the literal rows.
(b) The exact rank of Q′ (its fundamental sequence is known in closed form: `E_child`
    gives F(2^m), `M_flat`, `rank_flat_iff`). Is it the limit of the B_d values? What
    ordinal is that — does the hierarchy d ↦ B_d climb through ϑ(Ω^d)-like ordinals to
    the small Veblen ordinal, or stay inside three-place Veblen? State the answer with
    an intrinsic definition (as you did for Λ) and, separately, your reading in a
    standard notation, marked as a reading.
(c) K with children and K(d) with d > 0 in general: a rank theorem for a larger scoped
    class; which ordinals occur.
(d) p_BO: follow `E_bo` (the pairs [N(0)@i, (2,i,i+1,i+2)/1] behind the foreign row
    (0,1,2,3,4,5)/2): what do M and E do there, is there a term reading of the foreign
    row, and is there any lower bound for r(p_BO) (for instance ≥ Λ, or ≥ the rank of
    Q′) provable from the rows?
Any of (a)–(d) with a kernel-checked theorem is a result; an exact obstruction is too.

RULES.
- Work only inside this directory. Write ONLY under `lanes/astra/A-beyond/` (report,
  scripts, data) and `lean/LogicUnity/Lanes/AstraA2/` (Lean files, namespace
  `LogicUnity.Lanes.AstraA2`). Do not edit, move or delete any existing file (including
  the earlier lane's files, which you may import); never delete data; do not run git; do
  not touch `supervisor/`; do not edit `lean/LogicUnity.lean`.
- Python: `source ~/.local/share/python-env/bin/activate`; existing modules via
  `sys.path.insert(0, 'tracks/A-reflection-algebra/code')` and
  `sys.path.insert(0, 'lanes/astra/A-pending')`. Keep checks bounded (about a minute
  each) and say what bound was run.
- Lean: import existing modules (do not modify them); build only your own modules, e.g.
  `cd lean && lake build LogicUnity.Lanes.AstraA2.Several`. Other processes build other
  modules at the same time: no bare `lake build`, no clean. End each file with
  `#print axioms` of its main theorems; zero `sorry`, no `native_decide`, standard axioms
  only.
- Grades: PROVED (kernel-checked), EXECUTED (say exactly what was run and on how many
  patterns), CONJECTURE (with a falsifier), REFUTED. A valuation that passes a one-step
  consistency check is a conjecture, not a rank (A-R34 §3 records a refuted one).
- Deliverable: `lanes/astra/A-beyond/REPORT.md` — exact statements, what was executed,
  Lean names and whether they build, what failed and why, what you would do next. Keep
  it current as you go (the run may be interrupted).
