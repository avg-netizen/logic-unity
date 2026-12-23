# The gap theorem for finite ordered trees with edge labels in ω and ⊤

**Result: `GapThm` and `GapLaw` are proved [Lean].** So `liftC` is a well-quasi-order on all names below `C`, with no hypothesis. The plan below was written before the proof and was carried out as it stands.

New modules `RoadCrossRootWqoGap{Seq,Code,Der,Nest,Top,Map,Cone,Branch}`; nothing else was changed. The first five and `Branch` import only mathlib and each other; they do not mention tapes.

## Theorems [Lean]

- **`gap_thm : GapThm`**, **`gap_law_holds : GapLaw`** (`Map`), the definitions of `RoadCrossRootOpsLiftStat`, unchanged.
- **`names_wqo`** (`Cone`): `liftC` is a well-quasi-order on `{u : CNam // u.ord < coreBound}`. With `liftC_refl`, `liftC_trans`, `liftC_antisymm`, `liftC_ord` of `cone-wqo-2`: a decidable partial order there that the order of the ordinals extends.
- **`cone_wqo`** (`Cone`): `LiftEmb` is a well-quasi-order on the tapes of the chain cones with rank below `C` and without a row `V`.
- **`gap_seq`** (`Map`): sequences with labels in `ℕ ∪ {⊤}`: an earlier one goes into a later one by an increasing map; all labels after the image of row `k-1` and up to the image of row `k` are at least the label of row `k`; for the first row all labels from the start on. It is derived from `gap_thm`.
- **`gp_wq`** (`Top`): the same as `gap_thm` for trees as an inductive type, with rules for the embedding.
- **`gs_wq`** (`Branch`): labels in `ℕ` only, for embeddings that send different children of a row above different children of its image, in order. [Audit 17: the theorem is about the rules `Gs`; that they give such maps of rows is checked in `../audit-17/scratch/Gaps.lean`, `gs_maps`, not in the library.]
- `nest` (`Nest`): the general form: trees whose nodes have the shape of a good code, finite labels at the holes, well-quasi-ordered leaves.
- `gap_eq_bad` (`Map`): if the labels have to be kept, the statement is false: trees with one edge, labels `0, 1, 2, …`.

## Point 4: which natural versions are false

Labels kept: false (`gap_eq_bad`). The condition at the root is part of what is proved; without it the statement is weaker and follows. No other false version was found.

## Not covered

- Labels from ordinals above `ω`. The proof uses `⊤` through the code `top` and finite labels through an induction downwards from the largest label of one tree.
- Embeddings that keep branches apart, for labels with `⊤` (`gs_wq` has finite labels only). `gp_map` allows two children of a row to go to rows of which one is above the other.
- A comparison with the proof in the paper; it was not read.
- Ranks from `C` on, and tapes with a row `V` in the second place.
- A bound for the length of bad sequences; the theorems say that a good pair exists.

## Build

`build.sh` for the eight modules: completed, 6480 jobs, EXIT 0. `AuditMain.lean`: 402 declarations, 312 without axioms, the others only with `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

## The statement and the literature

`GapThm` (`RoadCrossRootOpsLiftStat`): finite ordered trees, labels in `ℕ ∪ {⊤}` on the edges; a map sends the root to the root, keeps the preorder strictly, sends the parent of `r` to a proper ancestor of the image of `r`, and all edges on this path have at least the label of `r`.
I. Kříž, *Well-quasiordering finite trees with gap-condition. Proof of Harvey Friedman's conjecture*, Annals of Mathematics 130 (1989), 215–226. Its abstract (annals.math.princeton.edu/1989/130-1/p07): trees with edges labelled by ordinals; each edge is mapped onto a path of edges with greater or equal labels; finite trees are well-quasi-ordered. Only the abstract was read, not the paper.
- Edges, not vertices: the same.
- Labels: all ordinals there, `ω+1` here.
- Root: here it goes to the root. The abstract does not say it. [Corrected by audit 17: this is **not** the "strong gap condition" for vertex labels; there the root may go to a higher vertex if all labels below it are at least its label. The version with root to root follows by giving the root a new greatest label; see `../audit-17/NOTE.md`, part 3.]
- Our relation is weaker in one point: two children of `z` may go to rows of which one is above the other (parent to ancestor only). So the statement here should follow from a version for embeddings of trees with the root condition.

## Plan

Relations are compared by "every infinite sequence has a good pair".
1. **Node shapes.** Codes `const Q | hole | sum | prod | list | top`: what stands at a node, with holes for the subtrees that hang there by finite labels. `top`: a tree of edges `⊤` with holes. For an element `K` of a code `e` and a well-quasi-order `Y`: a code `der e K Y` for the elements of `e` that do not lie above `K` [audit 17: it covers them; for `top` it also contains some that do], if holes that are not full may only hold elements of `Y`. `Good e`: every `der e K Y` is good (an inductive predicate). Good codes are closed under sum, product, list and `top`.
2. **Main step.** `N e`: for every well-quasi-order `R`, the finite trees with nodes of shape `e`, finite labels at the holes, leaves in `R` (a leaf may go to any deeper place) are well-quasi-ordered. `Good e → N e`, by induction on `Good`, then on `R`:
   a. Trees that avoid `S` at all places reachable by labels `≥ M`, `M` at least all labels of `S` [audit 17: and whose subtrees at smaller labels are in a given set of pairs that is well-quasi-ordered, `Low`; the plan did not say this]: induction on `S`. If a subtree takes up all children of `S`, it is full; the others are well-quasi-ordered by induction. A node with full holes only cannot lie above the node of `S`, so its shape is in `der`.
   b. From labels `≥ b+1` to labels `≥ b` by a minimal bad sequence.
   c. Labelled subtrees `c·T` for all `c`: in a bad sequence with `c_0 ≤ c_i` all later trees avoid `T_0` at the places reachable by labels `≥ c_0`; induction on `c_0`.
3. `GapThm`: `N (top hole)`, and from the relation of codes to maps of rows.
