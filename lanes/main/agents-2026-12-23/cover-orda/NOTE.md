# cover-orda: the covering of tapes on `OrdA` against the one for recognized tapes

Module `RoadWeakBaseOrdACov` (commit 4c677a1). Grades: [Lean]; [hand]; [source, from memory]: quoted, not compared with the paper.

## Missing things and corrections first

1. **No sentence of second-order arithmetic is written for `OrdA`.** All of [Lean] here is on ℕ and ordinals. The comparison of strength (point 3) is [hand] and rests on two quoted facts.
2. **Not shown: that the principle on `OrdA` implies the one for recognized tapes over RCA₀.** "Stronger" below means: the second does not prove the first. For the implication one would need, inside RCA₀, an embedding of an ordinal notation for Kruskal's theorem over Σ into the order of the calls; neither is in the library.
3. No upper bound was looked for (for instance: is the principle on `OrdA` derivable in Π¹₁-CA₀?).
4. **`covA` and `covAF` are not the same relation** (`fuel_matters` [Lean]). `covA` takes the tree that the parser finds with the least fuel, `covAF k` the one with fuel k, and the tree can change: the recognized tape of rank C with 8 rows is a leaf "tape of a chain cone" for fuel 1, and a leaf "term of its rank" from fuel 2 on. With `selfT 0` as second tape `covA` says yes and `covAF k` no for all k ≥ 2. The theorems on both (`covA_wqo`, `covA_rank`, `covAF_sound`, `covAF_halts`) stay true; only the comment that calls `covAF` a version of `covA` is wrong. This corrects my reading in N:integrate-gemini-2, which did not mention it.

## Answers

**1. Which trees.** Seven inner symbols, three with 2 places and four with 1 place, pairwise incomparable; plain embedding, **no gap condition**. The leaves carry labels from an infinite set of three kinds, never compared with each other:
- terms of ranks of `OrdW` tapes (themselves trees, with a stage from ℕ as label);
- gap terms (labels below ε₀);
- the tapes of the chain cones, compared by the **linear order of the calls**: P ≤ Q iff P is reached from Q.

So `covA_wqo` is Kruskal's theorem for finite trees with leaf labels from this order, not a case with finitely many symbols. The proof uses more than it needs for the trees (a gap theorem for 7 labels, for an embedding without gap condition), and for the third kind of leaves it uses the ranks: that the calls do not descend for ever.

**2. The orders on recognized tapes.** They do not agree, and the one on `OrdA` is not finer. There are two recognized tapes P, Q with 46 and 30 rows and the same rank such that `covAF k` says P ≤ Q for all k ≥ 2, but the source of P does not embed in that of Q (`not_finer` [Lean]). Reason: there the order compares terms of ranks, not sources. For `covA` itself this pair is not decided (its tree for fuel 1 was not computed). So the implication cannot be read off by restriction.

**3. Not the same case; more, by the tapes of the chain cones alone.**
- [Lean] `covA_cone`: between tapes of the chain cones `covA P Q` holds iff Q does not come before P in the order of the calls. `long_chain`: for each x < H there is such a tape T(x) with rank x, and `covA (T x) (T y)` iff x ≤ y. So `covA` contains a chain of type H (`height`), and H > ϑ(Ω^ω) (`svo_lt`).
- [Lean] `bad_iff`: a sequence of these tapes has no covered pair iff it descends in the order of the calls. So the principle on `OrdA` contains: *no sequence of tapes of the chain cones descends*, a well-order statement for a decidable order of type at least H.
- [hand] The principle for recognized tapes does not give this, even over ACA₀. By `cov_nt_prv` it follows from Kruskal's theorem for finitely many symbols, which follows over ACA₀ from the well-order of ϑ(Ω^ω) [source, from memory: Schmidt; Rathjen and Weiermann]. ACA₀ with that well-order proves the well-order only of decidable orders of type below the next epsilon number [source, from memory]. That number is at most ε_(C+1) < H, since ϑ(Ω^ω) ≤ C < H and H is closed under c ↦ ε_c (`height_index` [Lean]).
- [Lean] `no_exact_map`: no map from tapes to the terms over the signature of `cov_nt_prv` carries `covA` exactly, since a term has only finitely many terms below it. This is weaker than the last item, but needs no source.

**4. What it adds.** More strength, but **not through trees**. `no_descent` [Lean]: any covering that is monotone for the rank excludes sequences with descending ranks, whatever trees it uses. On `OrdA` the ranks are all x < H, so every such order has this lower bound, also F's order on `OrdB` and `OrdE`. It is the strength of "the ranks of the chain cones are well-ordered". For the programme: one sentence on the page; a sentence in second-order arithmetic for `OrdA` would restate this well-order and is not worth the long arithmetization of the parser.

## Checks

Official build of the module: 6743 jobs, no error (`scratch/build.log`). Axioms of the 8 main theorems: propext, Classical.choice, Quot.sound. The parser and the four theorems on `covA` are Gemini's (`GeminiCrossRootRowOrderMonotone`); the module here is our own, no second reader.

## Texts proposed (`texts.py`; each old passage occurs once)

One sentence for `weak-base/EXPOSITION.md`, one for `ROADMAP-DETAILS.md`, item "The case that covering needs".
