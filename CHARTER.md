# Charter

> **I-1 vocabulary (2026-12-14, user):** "general I-1" / "the general I-1 programme" means Carlson's original patterns-of-embeddings programme, not the Lean predicate `general_i1` (rank existence for Qi's patterns, one narrow component). Read [`I1-PROGRAMME.md`](I1-PROGRAMME.md) first.

## 1. Origin

On 2026-12-09 an agent assessed `logic-lineages` for larger goals. Its report (sections 2
and 3 were handed over; section 1, which set out the "calculator versus calculus" framing
attributed to Alpöge, was not) made three proposals, which are this repo's three tracks:

- **A.** *A functorial algebra of self-similarity.* Idempotent ultrafilters, patterns of
  resemblance (α ≤ₙ β), Laver tables / free left-distributive algebras, and dilators /
  reflection ranks are each worked out with bespoke combinatorics. Find the single
  algebraic or categorical object ("reflection algebra") of which they are special cases,
  so that translations such as Wilken's Rₙ ↔ Πₘ-reflection become functoriality theorems.
- **B.** *Finite reflection.* P vs NP and NP vs coNP are reflection problems at finite
  scale (Cook–Reckhow, bounded arithmetic, natural proofs as a finite
  Reinhardt–Alexander theorem, Extended Frege as definition invention). Find a
  resource-calibrated, non-natural analogue of ordinal / reflection rank.
- **C.** *Collatz.* It sits on the termination/undecidability boundary the lineage keeps
  meeting (Goodstein, Paper 19's control sensitivity). Look for a mixed-base well-founded
  invariant coupling ℝ, ℤ₂ and ℤ₃ — or an independence theorem.

The user asked for a start on all three, here.

## 2. The working rule

The failure this repo exists to avoid is drifting back into closing tickets. So every
piece of work is filed under one of four kinds, and the first three are the ones that
count:

| Kind | What it is | Counts toward the programme because |
|---|---|---|
| **DEFINITION** | a candidate object or invariant, stated so it can be wrong | it is the thing sought |
| **CONSTRAINT** | a requirement any candidate must meet, or a no-go result for a class of candidates | it shrinks the search |
| **CALIBRATION** | a known number, ordinal or separation re-derived *from* a candidate | it is the only evidence a candidate is right |
| INSTANCE | a special case closed by its own argument | it does not, unless it changes one of the above |

An INSTANCE result is welcome when it is cheap or when it tests a candidate. A round that
is mostly INSTANCE work is a sign to stop and re-read the track's requirements list.

Two further habits, taken from what went wrong before:

1. **A reduction is not leverage.** Moving a problem into a new language (SAT into
   ordinal comparison, Collatz into rewriting) earns nothing until some structure of the
   new language is used. Each such move must name the structure it expects to use.
2. **The targets are beacons.** P vs NP and Collatz orient the tracks; the work is the
   ground between here and there. Lanes and rounds propose their own conjectures, and a
   refuted conjecture is recorded as progress.

## 3. Status grades

- **PROVED** — complete hand proof in this repo. No machine check unless stated.
- **EXECUTED** — exact finite computation; the script and output file are named.
- **INHERITED** — result of a `logic-lineages` lane or sibling repo, cited by path, not
  re-derived here.
- **LITERATURE (read)** / **LITERATURE (memory)** — published result; "read" means the
  statement was checked against a copy or abstract this session, "memory" means it was
  not and should be checked before anything is built on it.
- **CONJECTURE**, **QUESTION**, **SPECULATION** — as named. **REFUTED** stays in the
  register with its counterexample.

No originality is claimed for anything here unless a note says a literature check was
done and what it covered.

## 4. Boundaries

- Private. Not for `open-problems-catalog` or any published repo.
- This repo does not edit `logic-lineages`, `paper19-complexity` or the millennium lanes.
- `paper19-complexity` is closed by the user's decision (2026-12-02). Track B is a
  different question — what the right invariant would be — and does not add consumers
  or special cases to that portfolio.
- Collaborator lanes (Codex or otherwise) are drafted in `lanes/briefs/` and launched only
  on the user's go-ahead.
