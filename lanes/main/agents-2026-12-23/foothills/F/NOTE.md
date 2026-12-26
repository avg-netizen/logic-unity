# Foothills F: two climbs

26 December 2026, Claude (Opus 5.6). General facts on ordered sets; no tapes, no charts, no movers in the statements. Nothing is claimed to be new. Lean: `RoadFoothillsFewMinimal`, `RoadFoothillsTwoMaps`, over mathlib only, axioms propext, Classical.choice, Quot.sound. The [hand] proofs have no second reader.

## 1. A least solution can be carried along, few minimal ones cannot [Lean]

X is a well-order, R a set of tuples of X with finitely many places. A *box* is the set of all tuples ≥ c.

1. **`least_iff`.** Every box that R meets has a least element of R if and only if R is closed under coordinatewise minima. This passes to intersections (`least_inter`).
2. **`few_iff`.** Every box has at most k minimal elements of R if and only if among any k+1 elements of R two have a common lower bound s in R such that s is above every common lower bound of all k+1. For k = 1 this is 1.
3. **`few_step`.** The bound k is kept when a new entry y with the only condition y ≥ f(x) is added, f monotone in all old entries. It is also kept by leaving out an entry, and by y = f(xᵢ) with f increasing in one entry [hand].
4. **`two_not_compare`.** It is not kept by a comparison between two old entries. For every n there is a set R of triples of numbers with at most two minimal elements in every box, and {x ∈ R : x₁ ≤ x₀} consists of n+1 pairwise incomparable triples. Yet the condition x₁ ≤ x₀ itself is closed under minima.
   R consists of all (p, q, n−l) with p < q ≤ l ≤ n or p = q = l ≤ n. The comparison leaves the triples (i, i, n−i).
5. **`least_endo`.** If all relations of a well-ordered structure are closed under minima, there is a least one among the increasing endomorphisms above any given map, if there is any. The minimum is taken at all points at once.

**What this says.** k = 1 is stable and k = 2 is not; there is nothing in between to use as an induction hypothesis. A proof that goes through an extension with comparisons between old entries, and wants to keep "minimal", must either have closure under minima or use the particular system.

**Link to the summit (MIXED-MINIMA).** There one asks for a least solution of a system that grows step by step. By 1, one property covers all boxes at once: minima of two solutions are solutions. If it fails, 4 says that no weaker count of minimal solutions replaces it in general.

## 2. Pictures of increasing maps

A *structure* is a well-order α with strictly increasing maps α → α. A *picture* is a finite linear order with, for each map, the exact list of pairs (p, q) with f(p) = q; it *occurs* if there are such points in α. If words are used in place of the letters f, g, the points in between need not be in the picture. This changes only how many points a picture has: for all finite pictures together, letters are enough.

### 2.1 One map: a complete list [hand; computed for small cases]

Points x ≤ y belong together if y ≤ fⁿ(x) for some n. This cuts α into intervals. Each is a fixed point or a *moving block* C. C has a first point c, and the points fⁿ(c) are cofinal in it. Let wₙ be the number of points in [fⁿ(c), fⁿ⁺¹(c)). As f is injective, wₙ does not decrease; the *width* of C is sup wₙ, in {1, 2, …, ω}. So (α, f) gives a well-ordered sequence of letters: 0 for a fixed point, k for a moving block of width k.

**Theorem.** A picture occurs in (α, f) if and only if its own word embeds in this sequence. The word of a picture has a letter 0 for each point with f(p) = p, and for each group of other points between two of these the least width in which the group occurs; a letter k may be sent to any letter ≥ k. In particular:
* Without fixed points the pictures depend only on the greatest width, a number or ω.
* There are only countably many different sets of pictures, and in any infinite sequence of structures (αᵢ, fᵢ) some set is contained in a later one.

*Proof.* Let T_k be k·ω with x ↦ k + x.
(a) C of width k has the same pictures as T_k. If k is finite, wₙ = k from some n on, so f maps each later interval onto the next, the rest of C is T_k, and a power of f sends C into it. If k = ω: C lies in its direct limit along f, where f is invertible and each point is uniquely fⁿ(d) with d in the first interval; finitely many d can be sent to numbers in the same order, which gives a copy in T_ω. Conversely a picture in T_ω uses finitely many places r₀ < … < r_s of the intervals; take an interval of C with more than s points and apply powers of f to s+1 of them.
(b) Two neighbouring moving blocks of widths j, k have the pictures of one block of width max(j, k): copy both parts into T_max and move the second one up by a high power of f. The same for any finite number of them.
(c) So a group without fixed points occurs between two chosen fixed points exactly if one moving block between them is wide enough. This is the theorem. The last two claims are Higman's lemma, and the theorem of Nash-Williams that words over a better-quasi-order are again better-quasi-ordered. ∎

*Test:* `scratch/ages.py`, 60 random structures with up to four letters, all 63 possible pictures with at most four points, 3,780 comparisons, no deviation.

**Link (RECOVER).** An elementary map of V_λ into itself is the identity below its first moved point and has no fixed point from there up to λ, and the block above is of infinite width. Its sequence is 0, 0, …, ω for every λ and every map. So "one word, any number of points" needs nothing but this sequence.

### 2.2 Two commuting maps: as many pictures as real numbers

For irrational θ > 0 order the pairs (n, m) of natural numbers by n + mθ. This is a well-order of type ω. Let f(n, m) = (n+1, m) and g(n, m) = (n, m+1). They commute and have no fixed point.
* **`three_points` [Lean].** For θ < θ′ there are n, m with gᵐ(x) < fⁿ(x) for all x in the first structure, and fⁿ(x) < gᵐ(x) for all x in the second. So different θ have different pictures, with three points and two words: x, fⁿ(x), gᵐ(x).
* **Each word alone** shows the same pictures for every θ, on any number of points: it has no fixed point and one block of width ω, so 2.1 applies [hand].
* **`two_points` [Lean].** On two points all words *together* show the same signed pictures for every θ.

So neither "every word alone, all points" nor "all words, two points" gives "two words, three points". The same holds if every point is replaced by ω points one after the other [hand].

### 2.3 For commuting maps the number is everything [hand]

**Theorem.** Let f, g commute on a well-order α, and let fᴺ(x) and gᴺ(x) pass every point, for each x. Then there is a number θ > 0 that measures g against f. If θ is irrational, the pictures of (α, f, g) are exactly those of 2.2 for this θ, whatever α is.

*Proof.* If fⁿ(x) < gᵐ(x), then fᵏⁿ(x) < gᵏᵐ(x) for all k. If moreover fⁿ(y) ≥ gᵐ(y) for some y, then gᵏᵐ(x) stays within a fixed number of steps f of fᵏⁿ(x), and θ = n/m. So for irrational θ: fⁿ(x) < gᵐ(x) if and only if n < mθ, for every x. The orbit of one point is therefore a copy of the structure of 2.2, and its pictures occur in α.
Conversely let c be the first point and h(x) the supremum of all (n′−n) + (m′−m)θ with fⁿ′gᵐ′(c) ≤ fⁿgᵐ(x). It is finite, h is weakly increasing, h(f x) = h(x)+1 and h(g x) = h(x)+θ. Take finitely many points and put those into one class that words lead to a common point. Within a class the values of h differ by a+bθ with unique whole numbers a, b, and equal values mean equal points. If points of two classes have equal values, their order is the same at every place where the two classes meet, since words keep the order. So each class can be moved by a small amount such that all values become different and the order stays. Far enough up, the numbers n + mθ are dense, so the first point of each class can be placed near its value, with coordinates so different between classes that no new relation arises. This is a copy in the structure of 2.2. ∎

*Test:* `scratch/commute.py`: for four values of θ, pictures on two and three points for eight words; on two points equal for all θ, on three points different, and equal for the structure and its doubled form. Finite pieces only.

**How many points are needed.** If only the letters f, g may be used, and not words, no fixed number of points is enough, even for commuting maps [hand]. Let θ < θ′ be irrational with no fraction a/b, a, b ≤ N, between them or their inverses. Then the pictures with at most N points are the same. By the proof above a picture occurs exactly if its classes can be placed on the real line, that is, if certain strict inequalities between their positions have a solution. This holds if no circle of inequalities adds up to a contradiction, and each circle gives the sign of one number a + bθ with |a|, |b| ≤ N. With more points θ and θ′ are told apart. If words are allowed, three points are enough for commuting maps.

### 2.4 A law that does not help either [hand]

Let t > 0 be irrational, f(x) = x+1, g(x) = 2x, on all points reached from t. Then g∘f = f²∘g, and the order type is ω. There is an x with gᵐ(x) < fⁿ(x) exactly if (2ᵐ−1)·t < n, since t is the least point. So different t have different pictures.

**What this says.** The information sits in how different words compare *at one point*. Two-point pictures cannot see it, because fⁿ(x) and gᵐ(x) are two points besides x. With one map there is nothing to compare; with two, a real number can hide there, even if the maps commute.

**Link (RECOVER).** Equal pictures for two given words, on two points or for each word alone, are no evidence in general for more points or more words: laws of the special maps must be used. The first place where general maps differ is x, u(x), v(x). Whether and how this is used there is not taken up here.
