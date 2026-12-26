# Region Q, tenth climb: K kinds without limit, then limits 0 and 1, proved

General copying system, one row of letters, changed at the end only. Kind i is the jump i + 1. The kinds 1, …, K have no limit; every kind above K has the limit 0 or 1. No tapes.

## 1. Verdict

**[Lean] For every K and every list of limits 0 and 1 behind K kinds without limit, the rank of a word with the limits is the rank of its translation without limits.** Every word that begins with 0, any jumps; both halves ("at most" and "nothing left out").
Module `RoadFootLimitTop`: `rank_o` (forests), `word_rank_o` (words). Official build, in no root file; axioms propext, Classical.choice, Quot.sound. (none, 1) is K = 1. K = 0 is `RoadFootLimitSmall`.

With lane D's `word_rank_eq` (rank without limits as an ordinal) each single word of these systems has its rank.

Not covered: a kind without limit above a kind with a limit, for example (0, none, 1); limits 2 and more.

## 2. The translation

As in NOTE-9 section 4, K levels higher: W = (K + 1)(∅), a finished number y is a point K(y), and q(X) goes to q(o X) for each q ≤ K, in all three translations. For (none, 1):

| last point | **o** (contents of a point of kind 0 or 1; whole words) | **t** (contents of a point of kind 2) | **n** (closed) |
|---|---|---|---|
| q(X), q ≤ 1 | o S · q(o X) | t S · q(o X) | n S · q(o X) |
| 2(X) | o S · 2(t X) | t S · 2(v) | 1(o(S 2(X))) |

v = o X, if X has no point of kind 2 at the top; otherwise v = 1(o(S 2(X))). Example: 0 4 → 0 3 6 9, as in lane B's `none_one`.

The short form (a closed row is one point) was first tested for K > 0: `rows/translate3.py` against `limtop.py`, 12 lists, 266,778 words, 0 differences (`rows/results/translate3.txt`).

## 3. What changes against K = 0

1. **`tb`, `cf`, `os`, `col` keep their form**, with level K in place of 0 and K + 1 in place of 1. Each gets one more case, a point of kind q ≤ K; it adds an entry of kind q < K + 1 and is absorbed in the same way.
2. **The levels below K cost one lemma** (`sl`): there the three translations of a row show exactly the same. For a leaf of kind above K it does not change during the calls (`so_it`, and `s1` inside `pass`). So everything is compared on the levels K and K + 1, and `lowr` carries it down to the levels below.
3. **A leaf without limit** (`comm`, `deep`): the points that it passes are, in the translation, points of kinds at least its own, also where a row is closed (closings have the kinds K and K + 1). It lands in a point of kind ≤ K, where the translation is always `o`. So its calls are literally calls of the system without limits, and `go_i`, `go_l`, `go_s` of `RoadFootRowAll` apply.
4. Points beside each other are absorbed on all levels, not only on the ground (`mg`, any kind).

No step failed. The point I expected to be hard, what is seen below K, is an equality and not an estimate.
