# named-rep: a representation theorem for the level with one named map

## 1. The closure, written before the proofs

Written 2026-12-24 00:47 CST and committed before any Lean file of this lane exists. Later changes are listed at the end of this section, with their time.

**The structure.** A strictly increasing map S of the ordinals (a map of the indices) is fixed. The world α is the set of ordinals below α with the order, the point 0, and S as a partial map: S x = y counts when x and y are below α. The moving maps of the order give the relations `Easier` and `Tight` and the stops of `mover-rep`.

**Definition.** A set A of points of α is *closed* if
1. 0 is in A;
2. for x < y in A the stop between x and y is in A, that is, the first point to which no mover can take x while y stays;
3. if y is in A and y = S x, then x is in A.

This is `ClS` of `named-mover`. Patterns are not mentioned.

**Why 3, and not closure under S.**
- *Carlson's definition.* For a structure with partial functions he calls an element decomposable if it is a value of a function at smaller elements, and a set B closed if every element of B that is decomposable in the structure is a value at smaller elements **of B** (arXiv 1603.02100, section 1; read in the lane `closed-sets`, which quotes it; I did not read it again). Take S as the function. If y = S x and x < y, then y is decomposable, and because S is one-to-one, x is its only decomposition. If x = y nothing is asked. So 3 is his condition for this structure, word for word. The project already uses it for sums (`clos false`).
- *Images can leave the world, preimages cannot.* x ≤ S x for every strictly increasing S. So 3 speaks of the same points in α and in every longer world, and whether a set is closed does not depend on the world. Closure under S would depend on it, and by `app_fixed` no finite set with a point that moves is closed under S.
- *What it means.* "y is a value of S" is a statement with a quantifier over all points. For a closed set it can be decided inside the set.
- *An example.* For S x = ω·x condition 3 says: with ω·x also x. That is the closure under factors of `clos true`, for one factor. For S x = β + x it says: with β + x also the remainder x.

**Why 2.** Taken over from `mover-rep`. The lane `closure-fixed` has shown that it is one of several natural closures for moving maps. This objection stays, and nothing here answers it.

**Why 1.** 0 is the least index and a constant; `clos` also asks for its constants. With 0 and the stops, a set contains with y all partial sums of the normal form of y.

**The other candidate**, 1 and 2 without 3 (`Cl` with 0). It says nothing about S, so for a level that names S it is a closure for the wrong structure. Decision: 1, 2 and 3.

**Embeddings, also fixed now.** A map g from the points of α to those of β is an embedding if it is an embedding of `mrp` (`Scales`), takes 0 to 0, takes S x = y to S (g x) = g y, and takes points that are not values of S to points that are not values. Reason: these are the maps that keep the relations of the structure and Carlson's distinction between decomposable and indecomposable points; so the image of a closed set is closed.

**What a pattern has to say.** The type of a closed set for order, `Easier`, `Tight`, the graph of S, and "is a value of S". The present patterns of `nmv` cannot say S x ≠ y and cannot say that y is not a value. So I expect to need richer patterns, and least copies have to be proved again.
