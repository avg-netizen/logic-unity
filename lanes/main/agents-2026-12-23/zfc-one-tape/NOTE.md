# zfc-one-tape: is there one tape whose rank is at least the ordinal of Z₂?

25 December 2026 · Claude (Opus 5.6), lane D. Continues point 3 of section 5 of `zfc-lower/NOTE.md`. Tapes R_K = `rankWitness K`, matrices S_K = (∅, 0^K, 1^K, 2^K) (columns as lists of parents) as there.

**Result. Not decided.** No such tape was found, and that none exists is not proved.
1. The encoding of `zfc-lower` alone cannot give one: along its calls the number of matrix rows never grows (section 2, by hand).
2. There is one valid limit tape **G with 11 rows** whose calls E(m) reach tapes in which S_K can be read *point by point* with growing K (seen: K = 1, 4, 8 for m = 1, 2, 3). But the rows that carry it are of the wrong kind, and the simulation of `zfc-lower` does not run on them. **So G gives no lower bound** (section 3).
3. The reason seems general: rows only get longer by completion, and a completion leaves just one row of the kind needed. One matrix column of height K needs K−1 of them (section 4; partly by hand, the rest tested).
4. In Lean: the rank of R_{n+1} is below the core type of the patterns of order n with addition (section 5).

## 1. Missing, and weak points

- The statement in section 4 that would exclude the whole *method* is tested, not proved. Even if proved, it would exclude only this way of reading a matrix. A single tape could still have a large rank for another reason.
- No rank was found for G, neither that it exists nor a bound.
- The tapes F, D, `p_BO` are not shown to be small. Only the reading of section 3 was not found in them, along the calls that were run.
- The programs use `blp.py` and are not proved. `carries` stops after a fixed number of steps, so "largest K" can be too small.
- `one.py` is an attempt with another reading (after the outside embedding) that does **not** work; its rule for the copied region is wrong for our tapes. `tight2.py` counts different lengths, which is not the right count; use `tops.py`. Both are kept only as a record.

## 2. Why the encoding itself gives no single tape [hand]

An expansion never raises the number of matrix rows: a new column takes its entries from the last column and from old ones. In the tape: a copied row has as many entries as its source (`ap_length`), E appends rows with 3 entries, and in the encoding no completion adds an entry.
So from the tape of a matrix with h rows one only reaches matrices with at most h rows, and S_K with K > h never comes. A tape that does it must make rows longer, and **only a completion does that**. So it has to use completions, which the encoding was built to avoid.

## 3. A tape in which the number of ports grows [computed]

G = (0,1,2)(0,1,2,3)(2,3,4)(3,4,5)(4,5,6)(5,6,7)(6,7,8)(0,1,2,3,8,9)/3(3,4,5,6,8,9,10)/3(6,7,10,11)(0,1,2,10,11,12)/3, all other steps 1. Valid by `blp.py`, not in Lean.

*How it works.* Pa(r) is the last entry before r in row r. The limit row makes 2^m − 1 further copies of row 10. Each M at such a row puts the block 7–9 once more on top, and the chain of parents 6, 7, 11, … grows by one. Row 9 is a template: its U is 3,4,5, and the bottom of its band is the point just before the block.
So its copy is completed by the chain, which is longer each time. The calls end in families of rows with U = 3,4,5,6,7,…

*Carrying* (`carry.py`): bands of points b_j(0) < b_j(1) < … for the columns, one after another; port 1 with parent c is the limit row (0,1,2,b_c(0),r,r+1)/3; the step map of port k ≥ 2 sends b_c(i) to b_j(i), i ≤ k. The tapes of `zfc-lower` carry their matrix in this sense.

| | seed (∅,0^K) | (∅,0^K,1^K) | S_K |
|---|---|---|---|
| G, m = 1, 2, 3, any port rows: largest K seen | 4, 6, 10 | 3, 5, 9 | 1, 4, 8 |
| G, long port rows only | 2, 2, 2 | 1, 1, 1 | 1, 1, 1 |
| F = S(2,3,4,5)(0,1,2,4,5,6)/3 and `p_BO` (m = 1, 2, 3), D (index 1), any rows | 1 | 0 | 0 |

*What is missing.* A row with step l is **long** if it has 2l+1 entries and **short** if it has 2l. M at a long row copies everything from the last point of U up to the band bottom V₀. At a short row it copies only up to the *next* point of U.
The simulation needs the first: the copy must bring back the ports of column c above k. With short rows they are lost, the last column only shrinks, and nothing is left of the strength of the rows above row 0.

Also searched: 178,045 random valid limit tapes with 6 to 9 rows (`search.py`). In 29 of them K ≥ 2 occurred, in none did K grow with m up to 3 and reach 3. The seeds of CROSS-ROOT were not run.

## 4. The reason behind it

Completion of a long row with u new points gives u short rows and one long row.
Call a long row **tight** if the last point of U is Pa(V₀).
- (a) Rows get longer only by completion. [hand]
- (b) A row that has just been completed with new points is tight: the last new point is Pa(V₀). [hand]
- (c) Tight rows with the same V₀ have the same last point of U. So they cannot be two ports k ≠ k′ of the same column, whose last points b_c(k), b_c(k′) differ. [hand, from the definition]
- (d) **Open:** for a fixed starting tape, long rows that are longer than all its rows and have the same V₀ always have the same last point of U.

With (d), a band has at most one long port that is longer than the rows at the start. So the number of long ports in a column is bounded by the starting tape, and no single tape reaches tapes that carry S_K with long rows for all K.

(d) is not just (b) and (c), since a copy of a tight row need not be tight: in 181 of 161,710 random starts with 5 to 9 rows such rows occur. But (d) itself had no exception in these starts, index 1, 2, 3, up to 45 calls each (`tops.py`). From G, F, D, `p_BO` all such rows were tight (`tight.py`, 4.7 million rows, with repetitions).

**Added 25 December, afternoon (`zfc-total-f/NOTE.md`, section 4): (d) is false** [computation, two programs]. A starting tape with 7 rows reaches long rows with the same V₀ and two different last points of U. The conclusion above would also follow if the number of these points at one V₀ is bounded for each starting tape; that is open.

**Added 25 December, evening (N:integrate-dot-longport):** (d) holds for all right-clean starting tapes [Lean, by Dot: `DotLongPortPayoff.grown_ports_unique`]. F, D and p_BO are right-clean, G is not [computation].

## 5. Lean

`lean/LogicUnity/CrossRepo/MatrixTapeCore.lean`, built, axioms propext, Classical.choice, Quot.sound:
- `rankWitness_lt_core`: for n ≥ 1, R_{n+1} (4n+10 rows) has a rank, and it is smaller than `canonicalCoreType n true`, the core type of the patterns of order n with addition.
- `type_all_le_cores`: the type of all standard matrices is at most the supremum of these core types.

Both are put together from `rankWitness_type` (lane F) and `type_std_le_core`.

## 6. Where to go on

1. **(d).** Follow one long row through `ap`: when is Pa(f(V₀)) different from f(Pa(V₀))? Only if V₀ lies below the copied region. This is a statement on rows, without ranks. If it fails, the exception is the tape to look at next.
2. **F.** It has a rank in Lean (`floor_rank`), so a lower bound for it would be worth most. An outside paper (hzyhhzy, laver-table-results, `e293216`, on paper, in part read by me, not checked) embeds all standard matrices below the diagram I[0][1], which has the rows of S(2,3,4,5).
   Its operation copies the whole last column and allows every index at every port. Ours copies less and allows an index only at limit rows. So the embedding does not carry over as it stands, and whether the ranks of the starters reach the ordinal of Z₂ is open.
3. A reading in which short rows are enough: what does a short row simulate? Perhaps another notation system than matrices fits it better.

**Suggested text (not entered).** For `zfc-lower/NOTE.md`, section 5, point 3: "Tried in `zfc-one-tape`: not with this encoding; one tape makes the number of ports grow, but with rows that copy too little. Open."
