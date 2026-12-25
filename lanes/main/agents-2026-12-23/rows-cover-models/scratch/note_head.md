# Covering by a map of row positions, in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Modules `RoadWeakBaseRcm{Tree,Read,Link,Row,Word,Kid,Blk,Main,Rel,Map,Good}`, namespace `LogicUnity.CrossRepo.WeakBase.Rcm`.

## What is missing or weak

* **This is not A's relation ⊑ (`MixedRows.RCov`).** The map is another one: other rows, other conditions. In Lean the two are not compared. By the counts of `rows-cover` ⊑ holds for more pairs (400,271 against 358,601 with embedded trees, on 6369 tapes) [computation]. So the hand proof of `rows-cover/PROOF.md` for ⊑ over RCA₀ is not replaced; what is proved is the pair of statements "good pairs from KT(Σ)" and "covered excludes before" for a map of row positions.
* **For canonical codes only.** `RCv` is defined for all numbers U, V, but nothing is proved about recognized tapes that are not canonical.
* **The map is not said to be increasing or one-to-one.** Neither is proved or needed.
* **No program.** That `RCv` can be decided is not stated; for canonical codes it follows from `rcv_iff`, since the embedding of trees is a bounded property there, but no theorem says so. No comparison with ℕ (`_std`) and no single derivable sentence (`_prv`) was made.
* **The estimate was too low**: 3,272 lines, against the estimate of 1,700 and its margin of 2,500 (at the end of this note). A's estimate for the direct lift was 5,300 to 8,000. The parts on the relation and on the rows of a printed notation were longer than planned.
* One clause of `Rcm.RdC` was changed after its first commit: a tree may be read "one level up" (symbol 3) only at a piece or a kid row. Without this the tree of a link row was not determined.
* No second reader. A second reader should start with `CM` and the pointers.

## The relation

The first three rows are left out; row i has the place i+4. From a row three numbers are read: its shape (`Sh`: 0 if it begins with 0, else 1, 2, 3 for at most four, five, more entries), the place it names (`Nm`: the fourth entry for shape 0, else the third entry if it is below the own place, else the second), and its first entry (`Fe`).

* *Item*: a row of shape 1 that names a row of shape 0 and is followed by one. *Kid row*: an item whose place is the first entry of a later row. *Piece*: any other item. *Link row* (`Ln`): a row of shape 0; if it names a row of shape 1, then an earlier row with the same name is followed by a row whose first entry is this name.
* Seven pointers (`Pt`), each "the last" or "the first row such that …" about shapes, names and first entries: two operands and the next kid of a piece; content, exponent and next kid of a kid row; content and next root of a link row. *Root*: the last piece that names the first row. *Level* of x: the distance from x to the last row of shape 3 that names x.
* `ptr_uq`: no row is reached by two pointers [Lean]. So "y is at or above w" means: some number of steps to the parent row leads from w to y (`Blw`).
* **U is covered by V (`RCv U V`)**: there is a map f, coded as a sequence of the model, such that for the rows i of U at or below the root
  1. i and f(i) have the same kind;
  2. the root goes to a row at or below the root of V, of at least the same level;
  3. if the pointer s leads from i to p, then the pointer s leads from f(i) to a row q, and f(p) is at or below q; and if p is a piece or a kid row, level(p) − level(i) ≤ level(f(p)) − level(f(i)).

No source, no value, no tree and no parser occurs in this definition.

## Results [Lean, in every model of RCA₀]

| Theorem | In words | Hypotheses |
|---|---|---|
| `rea_good` | From the rows printed for a notation e, the pointers give the tree `th i e` | e printable at the base i (`HP i e`) |
| `emb_value` | If the tree of x embeds in that of y, then x is not above y | `HP 0 x`, `HP 0 y` |
| `emb_of_map`, `map_of_emb` | A covering map gives an embedding of the trees read at the roots, and the converse | roots, trees read there; for the converse: the first row names a place below 4 |
| `rcv_iff` | For canonical codes: `RCv U V` ⇔ embedding of the two trees | U, V canonical |
| **`rcv_clash`** | **If U is covered by V, then V does not come before U** | U, V canonical; **no KT(Σ)** |
| `le_of_rcv`, `rcv_refl`, `rcv_trans`, `rcv_antisymm` | Then U = V or U comes before V; a partial order | canonical |
| **`rcv_good`** | **Each sequence of canonical codes has i < j with the code i covered by the code j** | **KT(Σ)**, as in `kt_wo` |
| `break_rcv`, `no_descent_of_rcv` | One covered pair stops the descent between its places; the covering principle excludes descent | canonical; no KT(Σ) |

No hypothesis needs a large cardinal. KT(Σ) is a case of Kruskal's theorem; it is a hypothesis on the model. The set of canonical codes is not empty (`cod_seed`), and `rcv_refl` gives covered pairs.

## Method

1. **Trees** (`RcmTree`): the tree `th i e` of a notation, and the proof that an embedding does not lower the value, from `emb_mono`.
2. **The reader** (`RcmRead`): `Rd T q h t`, "t is read from the row q at the level h", by recursion on t along the pointers; no stack. `Reg.read`: a tree read in the rows W is also read in T, if W stands in T as a block into which no other row points.
3. **The rows of a printed notation** (`RcmLink`, `RcmRow`, `RcmWord`, `RcmKid`, `RcmBlk`, `RcmMain`): the copies of the operands and of the kid contents are such blocks. Induction on the notation; for the kids, on the sum.
4. **The relation** (`RcmRel`, `RcmMap`, `RcmGood`): the parent row is unique, so a map can be found from the root downwards, one row after the other, and coded.

Lemma G and the forests of A's proof are not used.

## What a reader must check

`Sh`, `Nm`, `Fe`, `It`, `Kd`, `Pc`, `cP1` … `cL2`, `Lst`, `Fst`, `Lv` (`RcmRead`); `Ln`, `Own`, `Pt`, `Ptr`, `par`, `itp`, `Blw`, `Rot`, `Dn`, `SK`, `Lvc`, `CM` (`RcmRel`); `bod`, `RCv` (`RcmGood`); and, known before, `Cod`, `cLt`, `KT`, `GoodPairs`, `NoDescent`. The trees and `Rd` are only means of proof for `rcv_clash`, `rcv_good` and `no_descent_of_rcv`.

## Checks

* Official build of the eleven modules: `scratch/build-summary.log`. No `sorry`, no `native_decide`.
* `scratch/AxRcm.lean`: 675 declarations, only propext, Classical.choice, Quot.sound.
* Kernel replay with `leanchecker`: KERNEL
* [computation] `scratch/ptr.py`, before the work in Lean: on all 6369 canonical tapes of the sample the pointers give the tree θ (53,025 nodes, 1,469,349 rows, 0 differences). The program takes as the named place the largest of the first three entries below the own place; Lean takes the third or the second entry. Lean's version is the one that is proved to work on canonical tapes.

**Not checked:** `RCv` itself was not run on examples; the relation to `RCov`; anything on ℕ.

## Suggested texts (not carried out; `scratch/corr.py`, each old text occurs once in the committed file)

