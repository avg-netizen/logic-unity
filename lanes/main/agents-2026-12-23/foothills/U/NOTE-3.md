# Region U, third climb: copying sets with short chains (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean] = library module; [hand], without a second reader; [sketch]. κ* = the ordinal of Π¹₁-CA₀. *Place* = the least point that resembles every later point.

**Answer.** No finite bound on the length of the chains is enough, over 0, + as over the order alone [Lean]. For the bound h the place is the first point of the first chain with h + 1 points [Lean]. Over 0, + this is ω^ω for h = 1, φ(ω^ω, 0) for h = 2, and beyond the Bachmann–Howard ordinal from h = 3 on; the supremum is κ* [hand, with `../L/NOTE-4.md`]. Over 0, + one more point in the chain is one more collapse; this is not so over every base (section 4).

## 1. The definition

α ≤ₕ β: every finite set Z below β can be copied below α, if Z has no chain z₀ < z₁ < … < z_h (h + 1 points) with z₀ ≥ α and zᵢ ≤ₕ zⱼ for i < j. (`ResH` in `RoadFoothillsHeight`; it exists over every base, `exists_resH`.)

- The chains are those of the restricted relation itself.
- Only points from the cut α on are counted, and all points of Z, also sums. Z need not be closed.
- *Counting parameters too* would copy fewer sets. The proof of transitivity goes through unchanged, since a copy is exact on the whole of Z; I did not study that version further.

**Transitivity survives** (`transH`) [Lean]. The fear was that a copy joins two chains. It does not: a copy is exact, also between moved and fixed points, so the copy of Z has the same chains as Z.

**"A least covering is exact" survives, but the bound must be read off the demands** (`least` in `RoadFoothillsHeads`) [Lean]. A covering may have longer chains than its picture. The repair goes to the *first* point where a relation is too much, and copies only the piece before it. That piece is already exact, so its chains are those of the picture. One more trap: if Z is closed under parts of sums, its chains can get longer. So the closure is a picture whose demands come from Z only.

## 2. Two theorems

Let ≤₁ be full resemblance over the same base.

> **`agree`, `chain_below`** [Lean, over every base]. Below a point κ under which one of the two relations has no chain with h + 1 points, ≤ₕ and ≤₁ are the same. If κ is the place of ≤₁, and there are such points beyond every point, then below κ there is a ≤ₕ-chain with h + 1 points.

*Proof.* The first part is an induction on β: no set is excluded. If there were no ≤ₕ-chain below κ, the relations would agree there, and κ copies chains of any length from above. ∎

> **`first`, `place_iff`, `no_bound`** [Lean, over every base with generators]. A point that begins a ≤ₕ-chain with h + 1 points resembles (≤ₕ) every later point. So the place of ≤ₕ is smaller than the place of ≤₁, for every h ≥ 1.

*A base with generators* (`Gens`): each point is built from finitely many generators, and a map that keeps the order of generators extends to what is built from them. Instances in Lean: the order alone (`no_bound_order`) and 0, + with the powers of ω (`first_sums`, `no_bound_sums`). For 0, +, ω^x with the ε-numbers the conditions look the same [hand].

*Proof of `first`.* Claim: *if z begins a chain with j + 1 points, j ≤ h, every picture with chains of at most j points is covered below z, beyond any given point.* Let z < z₁ be the first two points of the chain. Take the first root p of the picture and all that it reaches. Put p on z. What p reaches above itself has chains of at most j − 1 points, so by induction it is covered between z and z₁. As z reaches all of this, {z, …} has the relations that p needs. Make it exact, and copy it below z; this is allowed, since its chains have at most j ≤ h points. Go on with the next root. So every picture with short chains is covered below z, and a least covering is exact. (Parameters: one more fixed point for each parameter that does not reach z.) ∎

**Generators are needed.** Take the order with one marked point u = ω·5, h = 1. Then ω ≤ₕ ω + 1 begins a chain with two points, but {u} has no copy below ω, so ω does not reach u + 1. `chain_below` still holds there.

## 3. The values

By section 2 the place κ_h of ≤ₕ is the first point of the first ≤₁-chain with h + 1 points. In the classes of `../L/NOTE-4.md` (K₀ the limits of powers, K_{m+1} the points of K_m that reach the next point of K_m) the first points of chains with h + 1 points are K_{h−1}: a chain with one more point begins in K_{m+1}, since it reaches a later point of K_m, and conversely [hand].

| h | order alone | 0, + | grade over 0, + |
|---|---|---|---|
| 1 | ω | ω^ω | hand |
| 2 | ω^ω | φ(ω^ω, 0) | hand |
| 3 | ω^(ω^ω) | ϑ₀(ϑ₁(Ω₂·ω^ω)), beyond the Bachmann–Howard ordinal | sketch |
| h | tower of h letters ω | ϑ₀(ϑ₁(…ϑ_{h−2}(Ω_{h−1}·ω^ω)…)), h − 1 collapses | sketch |
| supremum | ε₀ | κ* | hand, from `../L/NOTE-4.md` |

*h = 1.* z ≤₁ z + 1 for a power z iff z is a limit of powers.

*h = 2.* z ≤₁ z₁ ≤₁ z₁ + 1 with z < z₁: the first possible z₁ is z·ω^ω. So z must reach z·ω^k for each k. In the classes C_e of `NOTE-2.md` this is z ∈ C_{Ω·ω^k} for each k, and the least such z is the supremum of φ(ω^k, 0), that is φ(ω^ω, 0). Reaching z₁ + 1 asks no more: in the picture z₁ is the last power and reaches nothing.

*h = 3.* z must reach the next z₁ of the kind for h = 2 after z. That point is φ(ω^ω, z + 1), and read over z = Ω it is φ(ω^ω, Ω + 1) = ϑ₁(Ω₂·ω^ω) > ε_{Ω+1}. So z is in C_e for all e < ε_{Ω+1}, and beyond the Bachmann–Howard ordinal.

## 4. What this says

**`full` is not needed, and Higman and Kruskal are not the right measure.** I had expected forests of height ≤ h with labels, with a type below ε_{Ω+1}, so all places at or below the Bachmann–Howard ordinal. That is false from h = 3 on. The labels of the forests are not independent: how far a point reaches is a *place in the same picture*, and that place is named by the points that reach it. Embeddings of forests with free labels do not see this.

**Two ways to cut off copying, two answers.**

| Bound | what is lost | supremum over 0, + |
|---|---|---|
| on the number of new powers | nesting of terms, and with it every collapse of a collapse | ϑ(Ω^ω) |
| on the length of chains | nothing but the depth of collapses | κ* |

So over 0, + the length of chains measures the strength of copying: length h gives h − 1 collapses. This looks like the count of region T (`../T/NOTE.md`) from the other side, where the base limits the depth of the tie.

**But the two counts are not the same.** `chain_below` holds over every base, so also for rule M of region T: chains of every length lie below its place, although full copying has only one collapse there (Bachmann–Howard, by hand). A longer chain is a new collapse only if the reach of its first point has to be named by terms in the later ones, that is, if there is a tie.

**It is not the counterpart of lane B's theorem.** There a fixed bound on the climb is enough; for ≤₁ no bound on the climb is, over the order alone, over 0, +, and over any base with generators. The reason is `chain_below`: the bound can be seen in the ordinals below the place, as a chain that is one point too long. The proof uses only that full resemblance copies its own chains.

**Link to the summit** (not pursued). Each bound h is a point below κ*, so statements about chains of bounded length need only finitely many collapses.

## 5. Few points over 0, +: the five properties [Lean]

This belongs to `NOTE-2.md`, section 3. `RoadFoothillsFew` defines ≤ⁿ over 0, + for closed sets with at most n new powers (`ResF`; it exists, `exists_resF`) and the pictures: n powers, each with a bound g_{n−1}·k_{n−1} + … + g₀·k₀ + a for its reach.

> **`few`** [Lean]. Let C(D) be classes of limits of powers of ω, for sets D of pictures, such that a point of C(D) is a limit of points of C(D′) for every smaller D′ given by parameters below it. Then each point of the last class resembles (≤ⁿ) every later point.

So the five properties, with `lose` as the only long one, no longer rest on my hand proof. For the bound ϑ(Ω^ω) two steps are still by hand: the type of the pictures (below Ωⁿ·ω^{n²+1}), and that iterating limits so often gives the values of ϑ. Pictures with fewer than n powers are filled up with powers that reach nothing, at the lower end.

## 6. What could be wrong

All of section 2 is checked in Lean, except the remark on ω^x and the example with the marked point. The theorems there assume that ≤₁ has points beyond every point that resemble everything; for the ordinals this is the usual closure argument. The values in section 3 rest on the correspondence between "z reaches the term t over z" and the class C_t, which I use as standard for t < ε_{Ω+1}; for h ≥ 3 the notations are read off the pattern. The supremum rests on `../L/NOTE-4.md` (upper and lower bound by hand there).

## For the log

26 December 2026, foothills U, third climb (lane F). **Copying only sets whose chains of resemblance have at most h points: no h is enough** [Lean, `RoadFoothillsHeight`, `RoadFoothillsHeads`, `RoadFoothillsSums`: over the order alone and over 0, +, and over every base in which order-preserving moves of generators extend]. Transitivity and "a least covering is exact" survive. The place for h is the first point of the first chain with h + 1 points [Lean]; over 0, + it is ω^ω, φ(ω^ω, 0) for h = 1, 2 [hand], beyond the Bachmann–Howard ordinal from h = 3 on, h − 1 nested collapses [sketch], with supremum κ* [hand, with `foothills/L/NOTE-4.md`]. Also in Lean (`RoadFoothillsFew`): the five properties behind the upper bound ϑ(Ω^ω) for copying few powers over 0, +. Orders 2 and 3, labelled patterns, E and I not treated.
