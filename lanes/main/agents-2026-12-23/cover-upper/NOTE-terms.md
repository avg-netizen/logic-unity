# cover-upper, sections 2 and 4 of `cover-order/PROOF.md` in Lean: terms, names with boxes, Lemma 5

State 2026-12-24, 22:20. Lane of B; section 3 is C's (`NOTE.md` of C, if there), Lemma 6 and the End are D's.

## State

Finished. `Dw` (Lemma 6 for the good names) and the last step, `Uni.ml_covc`, are D's, in `RoadWeakBaseCovUpEndFin` (commit d0c168f); see `NOTE.md`.

## Modules (`lean/LogicUnity/CrossRepo/RoadWeakBaseCovUp…`), in every model of RCA₀

| module | content |
|---|---|
| `TmRead` | `Cp`: the terms behind canonical tapes, as trees. `lE e`: a label with the word of the notation e. `sA_Kl`: over a list, a factor in front is a node |
| `TmCan` | `cp_sum`: the tree of a sorted sum, nested to the left. **`cp_can`**: the tree of a canonical source is in `Cp` |
| `TmEnd` | `tmU U`: the term of a code. `cov_tmU`, `covc_of_cp`: embedded terms give covered codes |
| `BoxDef` | names, values, W/t: `nc nn bg bh bf kb en top`, `A i W`, `qv`, `V`, `Q S t W`, `qq S t W`, `nN`, `Tail`; `LS`, what is used of the sets of labels |
| `BoxTerm` | `Cs`, `Cq`; `emb_tb`; **`emb_Kl`**: Lemma 1 for k |
| `BoxKeep` | `Ok S W`; `in_N`; **`keep5`**: Lemma 5 |
| `BoxOk` | `ok_qq`: W/t has allowed sets of labels only; `mem_top` |
| `Lab` | `kt b`: my labels to C's trees; `emb_of_lt`; `theLS K`: C's sets of labels as an `LS` |
| `BoxMl` | `ml_V`: the values of the good names are in M_ℓ |
| `BoxTop` | `nm_first`: W₀/t is a good name for each term t |
| `Sys` | `upSys`: D's `UpSys` from one hypothesis, `Dw`: Lemma 6 for the good names. `Uni.ml_covc_of_down` |

## Where the Lean text differs from PROOF.md

1. ⊑ is the embedding `Emb` of the trees themselves. So Lemma 1 is used as rules for `Emb`, and nothing has to be translated at the end.
2. The condition for N, "no part h Y Z with x ⊑ Y, tail ⊑ Z and no part k_d Y with …", is: b₀(x, tail b, a₀) is not embedded in X.
3. The bound d of a box k is in its member as C's `nu d`, not as d copies.
4. Only the first box with t is replaced; a box k with an empty set of labels is kept.
5. `K2` (kind 2) demands the box n too; so the tails are always in S(W).
6. The boxes c, n and the unused places of g, h hold names (the empty one, and {n}). So all boxes but k are treated alike.

No step of sections 2 and 4 failed in this part.

## Checks

Axioms of `keep5` and `Uni.ml_covc_of_down`: propext, Classical.choice, Quot.sound. No kernel replay (by order).
