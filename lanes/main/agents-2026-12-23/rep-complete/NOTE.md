# rep-complete: is there a reason for the closure of `rep S` that does not mention patterns?

Status of this section: **written and committed before any proof in Lean** (2026-12-24). What became of each item stands in the later sections.

## 0. The statements, fixed beforehand

Points are the ordinals below α. S is strictly increasing.

**Closed = nothing changes its meaning.** Three properties of points are defined by one quantifier over all points of the world:
- *zero*: no point is below x;
- *value*: some point z has S z = y;
- *tight*: x < y, and x can go to **every** point z with x ≤ z < y while y stays (go: by a strictly increasing map of the world into the ordinals).

Let A be a set of points. Read the same three definitions with the quantifier restricted to A. Call A *absolute* if for points of A nothing changes. This mentions no pattern, no copy, no representation and no "first point that x cannot reach".

- (A) Claim: for A not empty, finite or not, **A is closed (`ClS S A`) iff A is absolute.** For `Cl` alone: iff *tight* is absolute.
- Reason: a finite set of points can stand for its own diagram only if the facts about its points can be read off inside the set. Honest reservation: the reason was found after `ClS` was defined.

**What embeddings can do.** Two tuples have one *type* if they agree on order, zero, `Easier`, `Tight` (and, with S, on S x = y and on "is a value"). They *meet* if two embeddings into one world take them to the same tuple. A tuple is *determined* if it meets every tuple of its type, in every world.

- (B) Claim, without S (embeddings: `Scales` with 0 to 0): a finite tuple from 0 is `Cl`-closed iff for all i ≤ j the piece from x_i to x_j, **seen from x_i** (subtract x_i on the left), is determined. So `Cl` is the largest class of determined tuples that is kept by such cuts, and has the least hulls among them.
- (C) Claim: without the cuts `Cl` is not the least: there is a second family with finite hulls, kept by intersections and embeddings, all members determined, that contains {0, 1, 2, 4}; there {0, 4} has a smaller hull.
- (D) Claim, with S: for S = ω·ξ every closed tuple is determined. For S = β + ξ, **every** β > 0, and for S = ω²·ξ this is false, in worlds as large as one likes.
- (E) For S = ω·ξ closed is not the only determined kind: {0, 1, ω, ω², ω²+ω} is determined and lacks ω + 1.

**Maps that respect S.** (F) Take the first point that x cannot reach with the maps that respect S.
- With *embeddings* of `rep S` for S = ω·ξ: a closed set that contains 0 and a point y contains every n < min(y, ω). So hulls are infinite.
- With *strictly increasing maps with σ(S x) = S(σ x)*, not embeddings: {0, 1, 2, ω} is closed in the world ω + 1. So the infinite hulls belong to the first reading only.

**Iteration** (G): `takes_iff`, `its_copy`, `its_same`, `its_maps` carry over to the richer patterns. Expected difference: the map given by S itself keeps the richer patterns only if S is the identity below α, since S y is always a value.
