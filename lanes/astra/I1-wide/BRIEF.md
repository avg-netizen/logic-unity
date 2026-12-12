Read `lanes/astra/I1-common.md` first; it gives the problem, the state, and
the working rules. Your lane directories are `lanes/astra/I1-wide/` and
`lean/LogicUnity/Lanes/AstraA8/`.

# Lane I1-wide: moved sources inside the copied block

## The difficulty

Let the last row t = (s, l) have head `s[0]`, lower cut c = `s[-(l+2)]`,
upper cut d = `s[-(l+1)]`. Its M child copies rows c, …, d−1; names below
the head are fixed, names from c upward are translated, and a name `s[k]`
between is sent to `s[k+l]`. For the four-entry row there is one moved
name and it goes to c, the head of the copied block. The descent of A-R732
is: every exit of the re-attached tail has an earlier source, or the same
source and a smaller moved name.

For wider rows the images `s[k+l]` lie anywhere in the block (and the copy
may be a middle segment, d < n). A copied transient row whose head and
lower cut are both moved then exits through a source later than c with
head above c, and neither coordinate decreases. Also, a copied limit row
whose source was moved copies from inside the block, which needs
concatenation over a longer context than the current one. Under I3 the
corresponding fact is the Laver–Steel descent j′ = j(k) (Qi, Definition of
smaller realizations; Dougherty II Theorem 2.2); a syntactic substitute is
what is missing.

Completion is a separate difficulty (another lane has it). You can avoid it:
rows of even length are never suitable, and if no moved name is a base
name (all heads ≥ 3) root rows keep their shape. For example the six-entry
rows `(s0, s1, c, d, n, n+1)/2` (two moved names, s0 ↦ c, s1 ↦ d, middle
segment) and `(s0, c, d, s3, n, n+1)/3` with s0 ≥ 3 that are not limit
nodes. Check this closure claim before relying on it.

## Your mandate

Own the problem of a general attaching lemma without completion.
Self-chosen agenda; starting points, none mandatory:

1. Fix the smallest completion-free class with a moved source inside the
   block. Build a word-level model, cross-check it against `blp.py` on
   random members, then try to prove it well-founded in the style of
   `RawPairWords.lean` (`Attach`, `core`, `attach_all`). The model file is
   standalone and short; copy its structure.
2. Find the induction measure. Candidates worth testing first: the set of
   context names a tail mentions inside the moved band (it shrank in the
   four-entry case); a measure on the terminal row alone in the spirit of
   A-R645's fixed-address budget (`RawNoCycles.lean`); a simultaneous
   induction that proves concatenation for all contexts up to the top of
   the block before attaching.
3. State and prove the general attaching lemma for an arbitrary increasing
   partial renaming of context names, if the right side conditions can be
   found; or show by an explicit example why no statement of that form can
   hold.
4. A deletion lemma may help and is unproved: removing rows that no later
   row mentions preserves accessibility (each call of the thin pattern is
   simulated by a nonempty path of the thick one).
5. Or find evidence against: a valid completion-free pattern with an
   infinite raw path.
