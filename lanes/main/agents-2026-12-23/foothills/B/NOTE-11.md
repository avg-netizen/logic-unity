# Foothills B, eleventh round: the theorem for words, and bound 1 below an unlimited kind

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-10.md`; kind = jump − 1.

## Verdict

1. **The theorem of round 10 for plain words [Lean]**, module `RoadFootWords`. Words are lists of numbers, the call is defined on lists. `same_rank`: if all limits are 0, or at least 2, or none, and 0 for the same jumps, then 0 N (N ≥ 2) has the same rank in both systems. `two_is_enough`: all limits ≥ 2 give the rank without a limit. `ends`: termination. The first section, 25 lines of definitions, is all one needs to read the statement.
2. **In print: not found**, by six searches with general words (section 2). Two likely pages could not be opened.
3. **Outpost 22, smallest case, yes [Lean]**, module `RoadFootOne`: limit 1 for jump 2, at least 2 or none for jump 3: 0 4 has the rank that 0 3 has without any limit (`swallow`; for words `swallow_word`). This is lane D's conjecture for (1, ∞), and also for (1, m) with 2 ≤ m finite. The size ψ₀(Ω₂) itself is from the source.
4. **The estimate from below holds whatever the other kinds do [Lean]**: `start_ge`, `count_ge` in `RoadFootTwoAll`. So the order with the point behind does work when only the higher kinds have it.

## 1. What was changed in `RoadFootTwoAll`

The hypothesis "all other kinds stop at the parent" was used in one place, a leaf of such a kind. If it passes points A in the bounded system and none in the other, the copies on the greater side stand higher. The order allows that, since A has points of at least its kind (`lifted`). `count_ge`: if K kinds have a bound ≥ 2 and the others any bound, each word of the unlimited system with kinds ≤ K has at most the rank of some word.

## 2. Search for the statement in print

General words only (hydra, restricted or bounded search, bounded ancestor, collapsing, worms, sequence systems, bad root).
* *Opened and read in part:* arXiv 1902.02012, section 3.2, a Buchholz-style hydra game on quasi ordinal diagrams. Its duplication is restricted by labels on the path, not by the number of nodes passed, and it shows termination only. arXiv 1508.01548, Hydras for ω₁: abstract, introduction, and a search for words in the text; no such limit seen. Wikipedia, Buchholz hydra (earlier round).
* *Refused by the site:* the Googology Wiki pages on the hyper primitive sequence system (Japanese) and on "N primitive". By the search results both concern one row of numbers and a rule for the bad root, so they are the likeliest places.
* *Seen in results only:* arXiv 2001.08478, 1808.04522, 2307.04606, 2203.07758, 2310.16145, 1411.4481, 1605.08867; problem 23 of the RTA list; the wiki page on pair sequences.

## 3. The proof for bound 1 (`RoadFootOne`)

Kinds 0, 1, 2; a leaf of kind 1 passes over one point. The words are coded into the unlimited system with kinds 0 and 1:
* A point of kind 2 becomes a point of kind 1 whose contents begin with 1(1).
* A point of kind 1 stays one. In its contents X, each child of kind 1 or 2 becomes 1(0(V)), where V codes X up to and with this child, read as contents of the ground.

*Why this is right.* A leaf inside such a child gets no farther than to X, so all it does is a change of one countable thing V. A leaf of kind 1 directly in X does get out over the point, and 1(0(V)) can be made such a leaf. In a chain of points of kind 2 a last leaf makes a point of kind 1 with the whole chain in it; V then runs through the iterates, and the 1(1) at the beginning pays for that (`climb2`).

Every call of the word is answered by calls of the code, up to the order of `RoadFootReachMono` (`code_sim`). The bound of kind 2 plays no part in this half. The other half is point 4 of the verdict.

## 4. Where the same code stops: two kinds with bound 1

Bounds (1, 1, u), u = none. The natural code gives a child of kind j in a point of kind k the grade min(j, k): 1(1 … 1 0(V)) with min(j, k) − 1 leaves before 0(V). A leaf of kind 2 in a point of kind 2 then becomes grade 1 with a new V. This fails if a child S of *greater* kind stands before the leaf: 0 … 2(3(…) leaf). The new V must contain S as contents of the ground, followed by a point which again holds the whole word. But the code has S only inside its own 0(…), and from outside nothing can be put behind it there. For (1, u) the case does not occur, because the leaf leaves only points of kind 0. Lane D's program has an extra pair of values at the same place (`w` in `swallow2.py`, `swallow3.py`). [hand; not a refutation of the rule, only of this code]

## Open

* **23.** The rule of lane D for all bounds: only the number of kinds with a bound ≥ 2 counts for 0 N, if the greatest kind in it has one. From below [Lean]; from above [Lean] if the others stop at the parent, and for (1, m), m ≥ 2. *Next case:* (1, 1, u), start 0 5, with a leaf behind a child of greater kind.
* Kinds with bound 1 *above* the last one with bound ≥ 2: only computed (`NOTE-10.md`).

**Weak points.** The ordinals ψ₀(Ω₂) and ψ₀(Ω_ω) are not in Lean, only equalities of ranks. The literature check is short, and its two best candidates were not read.
