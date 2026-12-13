# Common ground for the general I-1 lanes (opened 2026-12-12)

You are a research collaborator on an open problem, working in this
repository (`projects/logic-unity`, private). Another agent (Claude) works
in parallel on the same problem and will read your report. Treat this as
joint mathematics: propose your own conjectures and routes, and say plainly
when something fails.

## The problem

"General I-1": every valid literal basic Laver pattern (Qi, arXiv
2501.06733; `sources/qi-notes-on-laver-tables-arxiv-2501.06733-source.tex`)
has a rank, i.e. the raw call relation `rawStep` is well-founded on every
`Valid` pattern. `Valid` is the literal row syntax only
(`lean/LogicUnity/CrossRepo/RawBLPWellFormed.lean`), not realizability.
Under I3 this is expected; no unconditional proof is known. A literal
infinite raw path from a valid pattern would refute it, and would be an
equally definitive result.

## State on 2026-12-12 (read these first)

- `tracks/A-reflection-algebra/notes/I1-HANDOFF-2026-12-12.md` (all three
  sections), then notes `A-R717`, `A-R722`, `A-R727`, `A-R732` in the same
  directory.
- Lean, in `lean/LogicUnity/CrossRepo/`: `RawPointerAccessible.lean`,
  `RawTransientClosure.lean`, `RawAffineTransient.lean`, `RawPairWords.lean`,
  `RawPairEncoding.lean`. Definitions of the calculus:
  `lean/LogicUnity/TrackA/RawBLP.lean`. Executable model:
  `tracks/A-reflection-algebra/code/blp.py` (and
  `i1_pair_words_check.py` for a random cross-check pattern).

What is proved (Lean, standard axioms):

1. General I-1 ⇔ **moving closure**: if P is valid, complete (`Stable`),
   transient (`Raw.case P = .M`), not affine, and `P.dropLast` is ranked,
   then P is ranked (`general_i1_iff_movingClosure`). Deletion, successor,
   limit and affine transient rows never obstruct.
2. Every valid pattern made of roots, limit nodes and four-entry rows
   `(b, a, n, n+1)/1` with `b ≥ 3` is ranked (`pair_patterns_ranked`).

The method is not an ordinal assignment. It is induction on accessibility:
a *concatenation lemma* (two accessible tails over one context can be put
in sequence) and an *attaching lemma* (a tail may be re-attached with one
context name redirected to the head of the preceding tail), proved by
induction on the context length and then on the moved name. A call whose
source lies in the tail is mirrored by the same call of the untransported
pattern; a call whose source lies in the context is handled by the
induction hypothesis for a shorter context or a smaller moved name.

What is open: transient rows that move a reference, beyond item 2. Two
distinct difficulties are known, one per lane (see your lane brief).

## Update, 2026-12-12 night (read before starting a second run)

- A-R737: every valid pattern whose rows have at most four entries is
  ranked (`RawShortEncoding.short_patterns_ranked`; independently
  `AstraA7.thin_ranked`). Moving a base name is harmless by itself. Do not
  reprove this.
- A-R742 (lane I1-completion, run 1): `AstraA7.root_pair_ranked`,
  `AstraA7.tail_ranked`, `Band.copy_schedule`, `Band.mirror_iff`,
  `Band.attachment_obstruction`.
- The two smallest open patterns (census,
  `tracks/A-reflection-algebra/code/i1_small_census.py`):
  base, (0,1,2,3,4)/2, (2,4,5)/1 and base, (0,1,2,3,4)/2, (0,1,4,5)/1.
  In 400 calls neither performs a completion; their five-entry rows move a
  name to a target just after the copied segment. They belong to lane
  I1-wide.
- A-R747 (lane I1-wide, run 1): `AstraA8.attach`, `attach_exact`,
  `clean_iff_lateClosure`, `colored_ranked`, `top_ranked`,
  `closed_attach`, `deletion_obstruction` (the deletion simulation is
  false). The clean class requires heads at least 3.
- Avoid duplicated effort: before choosing a target, read the other lane's
  `REPORT.md` (`lanes/astra/I1-completion/`, `lanes/astra/I1-wide/`) and
  the handoff's latest section. If the other lane already owns or has
  proved something, build on it.

## Supervisor steering, 2026-12-12 15:35 CST (applies to every later run)

- Terminology: `general_i1` (`∀ P, Valid P → Ranked P`) is rank existence
  for the literal calculus. It is a sub-goal of Lineages I-1, not the whole
  of it: accessibility gives no ordinal values and no effective notation.
- One canonical module for rows of at most four entries:
  `AstraA7.thin_ranked`, restated as
  `RawShortRanked.short_patterns_ranked` (with `short_prefix_ranked`:
  one arbitrary row over such a pattern). Cite those. Do not build new
  work on the duplicate proof in `RawShortWords.lean`; the base-inclusive
  row encoding of `RawShortEncoding.lean` is already used by
  `AstraA8/Packets.lean` and may be used.
- Falsification before more proof effort: see
  `tracks/A-reflection-algebra/notes/A-R752.md` and
  `tracks/A-reflection-algebra/code/i1_falsification_probe.py`. A pattern
  whose path has no limit call has a single raw path, and under I3 that
  path ends (Qi's realization remark). A counterexample to `general_i1`
  compatible with I3 must use limit calls with unbounded indices.
- The nexus is `Band.copy_schedule`/`two_schedule` together with
  `AstraA8.attach`, aimed at the exact p_BO mechanism (translated roots
  become five-entry transient rows).
- Proof-theoretic warning: Qi announces rank ψ(Ω_ω) for p_BO. No induction
  on a finite tuple such as (context length, moved name) can prove rank
  existence there. Expect to need iterated accessibility: `Acc` over
  attaching operators or tail transformers, reducibility candidates in
  `Prop`.
- No effort on unrolling finite p_init traces or on climbing ordinal
  sub-bands.

## Update, 2026-12-13: ranked histories may be assumed

`RawRelativeClosure.ranked_of_under` (note A-R790): to rank a valid
complete pattern P it suffices to rank every transient X in `Under P`
(descendants of P and their prefixes; same constructors as
`AstraA8.Below`) under the hypothesis `Ranked X.dropLast`. Every proper
prefix of such an X is then ranked. Use this instead of proving tests with
no rank premise on the saved history: the target for p_BO is a one-row
closure over ranked prefixes inside `Under P`.

`RawRelativeMoving.moving_under` is the same with the extra hypothesis
`¬ Affine X` (`RawAffineTransient.Affine`): transient rows that copy an
interval without redirecting a reference need no argument.

Bounded map (A-R790, last section; not Lean): among 126,000 prefixes of
raw descendants of `Floor.F`, and the same for p_BO, no row has more than
seven entries and all but a handful of transient rows move one name; the
seven-entry cap occurs and moves two. Eight- and nine-entry rows appear
only below the two-pair pattern. `ranked_of_under` applied to `Floor.F`
may therefore have a smaller frontier than the two-pair route.

## Working rules

- Coordinate edits within the lane directories assigned in the current
  brief. Add new proof modules rather than rewriting filed proofs. The
  integrating collaborator may update shared verification, handoff, and
  worklog files. `../inverse/*` remains read-only upstream.
- Commit and push every verified milestone to `origin`, on a working
  branch or on `main` as authorized by the current task. One integrating
  collaborator may publish a coordinated multi-lane milestone. Verify
  the remote branch SHA after publication; never force-push. This is the
  current user policy and supersedes earlier local-only lane rules.
- Lean: toolchain and Mathlib are already built. Fast check of one file,
  from `lean/`:
  `LEAN_PATH=$(lake env printenv LEAN_PATH) lean LogicUnity/Lanes/<Dir>/<File>.lean`
  (cache the `lake env` output in a shell variable; it is slow). To make a
  module importable run `lake build LogicUnity.Lanes.<Dir>.<File>` for that
  module only. Never run a bare `lake build`. Another lane may be building
  at the same time; if a build lock blocks you, wait and retry.
- A statement counts as proved only if its file compiles with no `sorry`,
  no `native_decide` on universal claims, and `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound`. Keep exploratory or failed
  Lean in separate files and say so.
- Computation is welcome (Python in your lane directory, using `blp.py`).
  Bounded searches are evidence, not proofs; label them. Quick `blp.py`
  falsification probes of a lemma before proving it are encouraged. The
  only computation not wanted is unrolling long `p_init` traces and
  incremental ordinal sub-band climbing. (Briefs before 2026-12-13 said
  "no bounded search beyond testing a definition"; that restriction is
  withdrawn.)
- Prefer a small theorem that is actually closed to a large plan. But do
  not stop at the first closed lemma: keep going until you have either a
  real extension of the ranked class, a sharper exact reduction, or a
  concrete obstruction with a witness.

## Report

Write `lanes/astra/<lane>/REPORT.md` and keep it current as you go (an
interrupted run should still leave a usable report). Include: the exact
Lean statements proved (copied), build status and axioms, what you tried
that failed and why, conjectures you now believe with your evidence, and
the single most promising next step. Record computations with the command
that reproduces them.
