# The gap theorem for finite ordered trees with labels from any well-order

Claude (Opus 5.6), 23 December 2026. New modules `RoadCrossRootWqoGord{Min,Node,Tree,Row}`; nothing else was changed. The first three import only mathlib and modules `WqoGap*`; no tapes occur in them.

**Result [Lean]: the general case holds.** For labels in any well-order `Λ`: in every infinite sequence of finite ordered trees an earlier one goes into a later one, root to root, children in order, different branches apart, with the gap condition from the root on. `ω+n` is a case. For linear orders of labels, "well-founded" is also necessary (`wf_of_gap`).
It is a known theorem (I. Kříž, 1989); see "Literature".

## 1. Plan: what used that labels are natural numbers

| Place in the proof of `gap_thm` | What it uses | For `ω+n` | For any well-order |
|---|---|---|---|
| `avoid_top`: a number M above all labels of the tree S | finitely many labels in one tree | same | same |
| `avoid_down`: from labels ≥ b+1 to labels ≥ b, starting at M | **M is reached from b in finitely many steps** | fails between a finite b and M ≥ ω | fails at every limit |
| `nest`, last part: induction on the least label of a sequence | well-order | same | same |
| code `top` | one label above all numbers, taken into the shape of the node | n labels: use the operation "trees of shape e" n times, with the proof that it keeps good codes good | no: infinitely many labels would have to go into the shape |

So for `ω+n` the old proof could be carried on by repeating the step for `⊤`; branches would stay apart if `top` is replaced by "trees of shape e". For limits it gives nothing: from "D_λ(S,L) is well-quasi-ordered for all L" nothing follows for any b < λ.
**The missing idea** is to change a bad sequence infinitely often and still have a limit: Kříž's minimality principle. With it the codes for `⊤`, the residues of trees and the induction over S are no longer needed. I took this way at once, and did not carry out the repeated step for `ω+n`.

## 2. The proof

1. **`min_gap`** (`Min`). Let `le` be a relation on X, `q` labels in a well-order, `Sub y x` a well-founded relation ("y is a part of x and no label strictly between is smaller than both"), such that (up) `r ≤ s`, s a part of t, `q r ≤ q t` give `r ≤ t`; (tr) a part b of c and a part a of b give a part a of c, if `q c ≤ q b`. If `le` has a bad sequence (no good pair), then it has one, g, whose labels do not decrease, such that no choice of parts of infinitely many terms of g is bad.
   - `lex_min`: among all bad sequences with terms in a given class take one with least labels, place after place. Terms may be left out, so sequences are maps to `Option X`. In such a sequence labels do not decrease.
   - `St`: g is bad, labels do not decrease, and (`inv`) a bad sequence h of parts of terms of g has labels q(hₖ) ≥ q(gₖ). The first sequence has this by its choice.
   - `St.next`: if there is a bad h of parts, take it least by `lex_min`, let k be its first place, and put h after the terms of g before k. This is bad by (up), and it has `inv` again: parts of parts of g are parts of g by `inv` and (tr); so `inv` of g and the choice of h apply.
   - `St.limit`: in a chain of such changes each place changes only finitely often, because `Sub` is well-founded, and the first place that is occupied from n on is never lost. So there is a limit, again with `St`.
   - Zorn's lemma gives a sequence that cannot be changed; this is g.
2. **`gord`** (`Node`). Trees with a label at each vertex and a node of a good code. Take g from `min_gap`. The trees in the holes of all terms of g are well-quasi-ordered: a bad sequence of them either stays in finitely many terms, so one tree occurs twice, or gives a bad choice of parts of infinitely many terms. By `good_wq` (Higman's lemma and its variants) the nodes of the terms have a good pair, their labels are in order, so g has a good pair.
3. **`em_wq`, `forest_maps`** (`Tree`). Forests, rules, maps of the vertices. For forests Higman's lemma once more.
4. **`gap_rows`** (`Row`). The rows of a tree are the vertices of a forest (`row_forest`); the map is carried over.

## 3. Theorems

- **`gap_rows`**: labels `l i r` in a well-order `Λ` (any universe), marks `d i r` in a well-quasi-order `D`; trees by the depths of rows as in `GapThm`. An earlier tree has a `BMap` to a later one: all of `UMap`, the mark of each row, also of the root, is related to that of its image, and greatest common ancestors go to greatest common ancestors. The label of row 2 plays no part; use a mark for it.
- `BMap.an`: f i below f j only if i is below j. `BMap.apart`: a row below the images of two different children of z is at most the image of z.
- **`gap_sum`**: labels from `ω+k`. **`gap_ord`**: ordinals. `gap_rows'`: no marks.
- Cases: **`gap_thm'`** (`GapThm` from `gap_rows'`), **`gs_wq'`** (the statement of `gs_wq` from `em_wq`).
- **`kept`**, **`kept_rows`**: finitely many labels that are kept exactly. The docstring says how this relates to Friedman's statement.
- `wf_of_gap`: if the statement holds for a linear order `Λ`, even only with `UMap`, then `Λ` is well-founded.

`scratch/Vac.lean`: the statement from mathlib notions only (`plain`); two children of the root do not go into a path (`apart_bites`), although `UMap` allows it; the gap condition has content (`gap_bites`).

**For tapes with ranks from `C` on**: `gap_rows` with `Λ` = the numbers with any finite number of labels above them (`gap_sum`, or `WithTop (WithTop …)`), or with ordinals; kinds of rows that have to be kept can be marks if there are finitely many. `BMap.toUMap` gives the map that `OpsLift*` uses.

## Literature

Read: the version of the principle and of its proof in A. Freund, *Reverse mathematics of a uniform Kruskal-Friedman theorem* (arXiv 2112.08727, section 3). The paper of Kříž (Annals of Mathematics 130, 1989) was not read. The general statement for ordered trees is ascribed to him by I. Tzameret (thesis 2002, Theorem 2.3).
There the sequences are built by recursion on ordinals, with conditions that refer to all earlier stages. Here Zorn's lemma is used, and `inv` replaces the reference to earlier stages; condition (v) of Freund's definition (finitely many parts) is not needed in `min_gap`. Nothing is claimed about whether this form is known.
`kept`: Friedman's theorem for n labels, after the statement in A. Freund, arXiv 2003.02714; Simpson 1985 was not read.

## Not covered

- Labels that are only partially ordered. If two labels are incomparable, the statement fails (Tzameret, Proposition 2.7, read there). He proves it for well-quasi-ordered labels if the labels on each path from the root are comparable; this is not done here. `min_gap` is stated for linear orders.
- Labels that have to be kept, if there are infinitely many: false (`WqoGap.gap_eq_bad`).
- Computable bounds: the theorems only say that a good pair exists.

## Build

`build.sh` for `RoadCrossRootWqoGordRow` (imports the other three): completed, 6328 jobs, EXIT 0, peak 0.3 GB. Axioms of the main theorems: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`; `autoImplicit` is off in all four modules.
