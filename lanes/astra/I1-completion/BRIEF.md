Read `lanes/astra/I1-common.md` first; it gives the problem, the state, and
the working rules. Your lane directories are `lanes/astra/I1-completion/`
and `lean/LogicUnity/Lanes/AstraA7/`.

# Lane I1-completion: transient rows that move a base name

## The difficulty

The four-entry row `(b, a, n, n+1)/1` is settled for `b ≥ 3`. For `b ≤ 2`
it moves a base name. Root rows `(0,1,2,i,i+1)/2` in the copied block then
change shape, become suitable rows with a nonempty completion chain, and M
inserts wider rows (seven entries and more), which are themselves transient
and copy early segments of the pattern with base names redirected. Qi's
p_BO (`P_BO` in `blp.py`; first rows `…,(0,1,2,5,6)/2,(2,5,6,7)/1,(0,1,2,5,7,8)/3`)
is the first named pattern of this kind; Qi announces rank ψ(Ω_ω) for it
without a printed proof. A trace of its raw calls shows runs `M, M, limit`
in which a seven-entry row `(0,1,2,7,8,9,10)/3` re-creates rows 2–6 with
names 0, 1 sent to 7, 8.

The attaching lemma of A-R732 breaks here for a specific reason: mirroring
a call needs the raw call to commute with an increasing renaming of context
names, and M does not commute when a completion chain (`chainXs`,
`fullcomp`, following `predecessor`) enters the context at a renamed name,
because the row found there is a different row.

## Your mandate

Own the completion side of moving closure. Self-chosen agenda; some
starting points, none mandatory:

1. Describe exactly the class of rows generated from roots, limit nodes and
   four-entry rows once `b ≤ 2` is allowed (start with `b = 2`). Is there a
   closed finite grammar of row shapes, as there was for `b ≥ 3`? An
   executable word-level model that agrees with `rawStep` on random members
   (as `i1_pair_words_check.py` does) would be a real step.
2. Find the right statement of "mirroring" when completion is present. The
   existing library has exact facts about completion under copies
   (`RawStableCopy.lean`, `RawCompletionTransport.lean`,
   `RawCompletionCost.lean`, `RawStableSweep.lean`, notes A-R659, A-R668,
   A-R673, A-R707). Perhaps completion can be made part of the renaming
   (the inserted rows are determined by the chain, which is determined by
   predecessors of redirected names).
3. Prove rank existence for a strictly larger explicit class than
   `pair_patterns_ranked`, ideally one containing an initial segment of the
   p_BO descendants, or prove moving closure for the row `(2, a, n, n+1)/1`
   over an explicit ranked class.
4. Or find evidence against: a valid pattern in this region with an
   infinite raw path.

Ordinal identification (which ordinal p_BO has) is not the goal; rank
existence is.
