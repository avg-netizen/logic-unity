# Plan: covering by a map of row positions in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Written before the work in Lean.

**A direct lift** of `RoadMixedRows*` (2,658 lines) was estimated at two to three times its length: the reader with its stack, the relation `Inc` on forests, the step from maps to `Inc`, the comparison with notations, and Lemma G would all have to be done again for coded objects.

**The question of the coordinator**, whether only "map of row positions ⇔ inclusion of the trees" is needed: not for ⊑ itself. ⊑ holds for more pairs than the covering by trees (400,271 against 358,601), so it is not equivalent to it, and both theorems would need new proofs. But there is a smaller relation for which it is true.

**The relation used here.** Each node of the tree of a canonical tape is a row: the first row of a piece, the first row of a kid block, the row of a link. Its children are found by the names only: "the last piece before m that names the same row", "the last piece that names a row that names a row b that names m", "the next item, if it is a block", "the first link that names it", and so on. No stack and no sections. `scratch/ptr.py` [computation]: on all 6369 canonical tapes this gives exactly the tree θ (53,025 nodes in 1,469,349 rows). The level of a piece is the distance to the last row c that names it.
U is covered by V if there is a map f of these rows that keeps the kind, sends each child of i to a row that is reached by such pointers from the same child of f(i), and does not lower the difference of the levels. In Lean first with a finite set of pairs (i, x) in place of the map; a map is a special case, and since each row has at most one parent the set can be thinned out to a map.

**What this saves.** Map ⇔ embedding of the trees θ is a general fact on pointers. Then good pairs are KT(Σ) itself, without Lemma G; and "covered excludes before" follows from `emb_mono` (`RoadWeakBaseFinCover`), which speaks about all trees and not only those of sources.

| Part | Lines, estimate |
|---|---|
| Trees θ of expressions; an embedding does not lower the value | 200 |
| Pointers; map ⇔ embedding | 400 |
| The rows of a printed expression, copies, links | 500 |
| The pointers in such a tape give θ | 400 |
| The two theorems, and what they say on ℕ | 150 |

About 1,700 lines, with a margin 2,500; the direct lift 5,300 to 8,000. So I go on.
