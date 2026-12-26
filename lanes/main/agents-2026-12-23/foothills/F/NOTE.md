# Foothills F: seven climbs

26 December 2026, Claude (Opus 5.6). General facts on ordered sets; no tapes, no charts, no movers in the statements. Nothing is claimed to be new. Sections 3 and 4 were added in the second round of the same day, 5 and 6 in the third, 7 in the fourth. Lean: `RoadFoothillsFewMinimal`, `RoadFoothillsTwoMaps`, `RoadFoothillsLadder`, `RoadFoothillsLaw`, `RoadFoothillsLeast`, over mathlib only, axioms propext, Classical.choice, Quot.sound. The [hand] proofs have no second reader.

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

**How many points are needed.** If only the letters f, g may be used, and not words, no fixed number of points is enough, even for commuting maps [hand]. Let θ < θ′ be irrational with no fraction a/b, a, b ≤ N, between them or their inverses. Then the pictures with at most N points are the same. By the proof above a picture occurs exactly if its classes can be placed on the real line, that is, if certain strict inequalities between their positions have a solution. This holds if no circle of inequalities adds up to a contradiction, and each circle gives the sign of one number a + bθ with |a|, |b| ≤ N. With more points θ and θ′ are told apart. If words are allowed, three points are enough for commuting maps with irrational θ. For rational θ this is false, section 3.

### 2.4 A law that does not help either [hand]

Let t > 0 be irrational, f(x) = x+1, g(x) = 2x, on all points reached from t. Then g∘f = f²∘g, and the order type is ω. There is an x with gᵐ(x) < fⁿ(x) exactly if (2ᵐ−1)·t < n, since t is the least point. So different t have different pictures.

**What this says.** The information sits in how different words compare *at one point*. Two-point pictures cannot see it, because fⁿ(x) and gᵐ(x) are two points besides x. With one map there is nothing to compare; with two, a real number can hide there, even if the maps commute.

**Link (RECOVER).** Equal pictures for two given words, on two points or for each word alone, are no evidence in general for more points or more words: laws of the special maps must be used. The first place where general maps differ is x, u(x), v(x). Whether and how this is used there is not taken up here.

## 3. No fixed number of points is enough, even with all words

Here a picture on n points may use all words as edges. Fixed points and blocks of finite width (2.1) give cheap examples: n fixed points against n+1. So from now on: no word has a fixed point, and each single word shows all pictures that a map without fixed points can show, on any number of points.

### 3.1 For every n ≥ 3, with commuting maps [Lean]

On the pairs (a, y) of natural numbers in lexicographic order (type ω²) let f(a, y) = (a+1, y) and g(a, y) = (a+1, y+k), k ≥ 1. Call this L_k.
* **`same`.** On n ≤ k+2 points L_k and L_{k+1} show the same signed pictures, for any set of words.
* **`differ`.** On k+3 points they do not, with the words f and g only: x, f(x), g(x) and k points strictly between the last two occur in L_{k+1}, not in L_k.

*Proof of `same`.* From k to k+1: keep the remainder of y mod k and stretch the quotient. Back: if some remainder mod k+1 is not used, shift it to the last place and drop it. If all k+1 remainders are used by at most k+2 points, then at most one pair of points is linked by words, and such a picture is easy to place in L_k. ∎

This corrects the first version of `PROGRAMME.md`, which said that commuting maps cannot do this. That holds for irrational θ only; here θ = 1. *Test:* `scratch/ladder.py`.

### 3.2 The same with infinite room, for infinitely many n [hand]

In L_k the room between f(x) and g(x) is finite. This is not the reason. For a well-order Y with an increasing σ let Y* be ω × Y, levels first, with f(a, y) = (a+1, y), g(a, y) = (a+1, σ(y)). Let Z be ω with σ the identity, and M the order ω² with σ(y) = ω + y. For a finite sequence of letters Z, M let Y be the sum in this order. Let S_r be the alternating sequence of length r that begins with Z, and S′_r the one that begins with M. Let B_r consist of S_{r−1}*, S′_{r−1}*, S_{r−1}*, …, one after the other, ω times, and A_r of B_r, S_r*, B_r.

**Claim.** A_r and B_r show the same pictures on fewer than 2r points. If r is even, they differ on 2r points. In both, a further point without links can be inserted into every gap of every picture.

*Proof.* Take a picture in S_r* with fewer than 2r points. Linked points lie in the same of the r parts. So some part holds only points without links. Move these to the end of a neighbouring part, with new values so that no link arises. Leave the part out; its two neighbours are of the same kind and can be joined, by 2.1. This gives S_{r−2} for an inner part, and S_{r−1} or S′_{r−1} for an outer one. All of them are in B_r, as often as needed.
For the other half take x₁ < … < x_r < f(x₁) < … < f(x_r) with f(xᵢ) = g(xᵢ) for odd i and f(xᵢ) ≠ g(xᵢ) for even i. This occurs in S_r*. All these points lie in one Y*, on one level or on two neighbouring ones. If on two, the values of the x on the upper level lie below those of the lower one. In both cases r different parts alternate, since r is even. In B_r there are only r−1. ∎

r = 2 is the simplest case: Z* and M* in turn against one block with Z and M on the same levels. Three points do not see it, four do. *Test:* `scratch/dense.py`.

**What this says.** For general maps a proof of "same pictures for all finite sets of points" that settles 2, 3, …, n points has no reason to go on. It needs a step from n to n+1 that uses laws of the maps.

## 4. Laws between two maps: which leave only countably many pictures?

Up to now each law left as many different sets of pictures as there are real numbers: f∘g = g∘f, g∘f = f²∘g. Laws that make g trivial over f do not count.

**Tool.** Let f, g be increasing maps of any linear order with x < f(x) and x < g(x) for all x. Then the points reached from one point x₀ form a well-order: if the word u arises from v by leaving out letters, u(x₀) ≤ v(x₀), and by Higman's lemma each infinite sequence of words has such a pair in the right order. So maps of the real line may be used to build examples.

**An observation.** If a law has on both sides equally many f and equally many g, then x+1 and x+θ satisfy it, and it leaves uncountably many sets of pictures.

### 4.1 Theorem: f² = g² leaves only countably many [hand]

Moreover, among any infinite sequence of structures with this law some one has all its pictures in a later one. There are examples with f(x) ≠ g(x) for all x: ω × Y with f(a, y) = (a+1, y) for even a and (a+1, σ(y)) for odd a, and g the other way round. For σ(y) = y+k these show different pictures for each k, so there are infinitely many sets.

*Proof.* Let c = f² = g². It commutes with f and g. In the direct limit of α along c all three maps are invertible. The limit has the same pictures as α, since a power of c sends any finite part into α. Put t = f⁻¹g. From f² = g² one gets **f t f⁻¹ = t⁻¹**. So f carries each moving block of t (2.1) to a moving block on which t goes the other way, hence to another block. A block that f keeps is a common fixed point of f and g.
So t is infinitely small against f: f acts on the ordered set X of the blocks of t, and all that is left is this one map with labels. The label of a block is 0 if t is the identity there, else +k or −k, for its direction and its width k ≤ ω; f changes the sign. A finite picture in a moving block Y of f on X uses finitely many t-blocks, moved by powers of f into one stretch from A to f(A). It is determined, as far as its occurrence goes, by the finite word of the labels in this stretch, with finite widths; and it occurs wherever a word with letters at least as large occurs in a stretch. So the pictures of (α, f, g) are determined by a set of finite sequences whose members are common fixed points or finite words over {0, ±1, ±2, …}. This set is closed downwards for embedding of sequences. By Higman's lemma, used twice, this is a countable well-quasi-order, so there are countably many such sets. The addition follows with Nash-Williams' theorem as in 2.1. ∎

### 4.2 Theorem: fᵃ = gᵇ, a, b ≥ 2, leaves countably many only for a = b = 2 [hand; numbers computed]

*Proof.* Let (a, b) ≠ (2, 2). On the circle, seen as the boundary of the hyperbolic plane, take the rotation by 1/a of a turn about a point p, and the rotation by 1/b in the same sense about q, at distance d. Let f, g be the lifts to the real line that move every point up by less than 1. Then fᵃ = gᵇ = (x ↦ x+1). Let ρ(d) be the translation number of f∘g; it is continuous in d. For d = 0 it is 1/a + 1/b < 1. As π/a + π/b < π, there is a d for which the two sides of the triangle are parallel; then the product has a fixed point on the circle, and since x < f(g(x)) < x+2, ρ(d) = 1. So ρ takes all values between 1/a + 1/b and 1.
Take the points reached from one point; by the tool this is a well-order. With c = fᵃ: if ρ < n/m then (f∘g)ᵐ(x) < cⁿ(x) for all x, and if ρ > n/m the reverse holds for all x. So different irrational ρ give different pictures, on three points. ∎

*Test:* `scratch/rot.py` gives ρ = 0.833, 0.860, 1 for (2,3), 0.667, 0.679, 0.721, 0.809, 1 for (3,3), with d = 0, 0.3, 0.6, …, and always 1 for (2,2).

**What this says.** A law can indeed make pictures almost unique, and in 4.1 one sees how: it forces the difference t of the two maps to turn round under f, so that it is infinitely small against f and no real number has room. The group with f² = g² is the group of the Klein bottle and has only four orders that are kept by multiplication from one side. This led to a conjecture; section 5 decides it.

**Link (RECOVER).** For general maps the question "do all structures with these laws show the same pictures" has a first test: can the translation number of one word against another be varied continuously while the laws hold? If yes, the laws alone are not enough. Nothing is said here about the maps of the summit.

## 5. One law: when are there only countably many sets of pictures?

**Conjecture 5a** (second round): exactly if the group with this law has finitely many one-sided orders. Background [source, abstracts read]: a group has either finitely many or uncountably many such orders (Linnell, arXiv 0909.2497); the groups with finitely many were described by Tararin.

**Answer.** As stated it is **false**: f∘g = g∘g has the group ℤ and leaves uncountably many (5.1). For laws in which nothing can be cancelled it is **true**, with an explicit list (5.2), as long as both maps can be given positive weights.

*Words.* u = v is a law between two different words. A common last map can be cancelled, since maps are injective. A common *first* map s, as in f∘s = g∘s, cannot: the law then speaks only about the range of s. The law is *weighted* if there are p, q > 0 such that u and v have the same weight when f counts p and g counts q; take p, q without common divisor. Balanced laws are weighted.

### 5.1 A common first map: always uncountably many

**f∘g = g∘g [Lean, `RoadFoothillsLaw`].** The points are the pairs (a, k), k ≤ a, first by level a, then by k in an order that depends on a sequence s of signs: k+1 is put next to k, above it if s_k is +, else below it. g raises the level; f does this too, but takes (a, a) to (a+1, a+1). This is a well-order (`wellFounded`), f and g are increasing, and the law holds. A point x shows a finite sequence t of signs, by g(fⁱx) < fⁱ⁺¹(x) or the reverse, exactly if t is a part of s (`shows_iff`). For a set A of numbers take s = + −^{a₁} + −^{a₂} + …, where the aᵢ run through A; then "+ −ⁿ +" occurs exactly for n in A. So there are uncountably many sets of pictures.

**In general [hand].** Let the law be u′∘s = v′∘s, s not empty, u′ ≠ v′, weighted. Let f raise the level by p and g by q, and let only one of them, on one chain of points, move the newest number on: f if s contains g, else g. Off the chain both only raise levels, so u′ = v′ there; and s always leads off the chain. The signs are read by comparing f^q and g^p. ∎

### 5.2 No common first map: the list [hand; the algebra checked by computer]

**Theorem.** Let u = v be weighted, with different first and different last maps. There are countably many sets of pictures if and only if one side is a single letter (so that g is a power of f, or f of g), or the law is f² = g².

*Proof.* Balanced laws leave uncountably many (section 4). f² = g² is 4.1, and a power is one map (2.1). Let the law be another one, not balanced.

(a) *Structures.* On the pairs (a, y), a a whole number, y real, levels first, let f(a, y) = (a+p, y+r_a) and g(a, y) = (a+q, y+s_a). Let T be the shift of sequences. The law says A(T)r + B(T)s = 0, where A counts the levels at which f is used in u, minus those in v, and B does the same for g. Both words lead from level 0 to N, the weight, so A·(T^p−1) + B·(T^q−1) = 0. Hence A = C·(T^q−1)/(T−1) and B = −C·(T^p−1)/(T−1) for a polynomial C with whole coefficients. The first and last maps differ, so the first and last coefficients of C are ±1, and **C has degree D = N − p − q + 1**. The law is satisfied exactly if C(T)d = 0 for d = ((T^q−1)r − (T^p−1)s)/(T−1), and every solution d occurs, as the two quotients have no common factor. The solutions form a space V of dimension D, on which T is invertible with determinant ±1. For D ≤ 1 the weight N is at most p + q, and then the law is f∘g = g∘f, f² = g², or a single letter against a power. So here D ≥ 2.

(b) *What pictures see.* g∘f and f∘g differ at level a by e_a = (d_{a+1} − d_a), up to sign. As the law is not balanced, C(1) ≠ 0, so e runs through V as well. "x′ − x < e_{a+k}" for two points of level a is a comparison of one word at x′ with one at x, for every large k. A chain of points with steps smaller than given e's and a chain with steps larger than given e's, with the same ends, show an inequality between two sums. Such a picture forces all points of the chains onto one level. So with enough points (take all finite sets of rational y at level 0, reach the rest by f and g, and put the countably many well-orders so obtained one after the other) the pictures of the structure for e tell, for each finite list of inequalities between whole combinations of e₀, …, e_{D−1}, whether some Tᵃe, a ≥ 0, satisfies them.

(c) *Counting.* So if e and e′ have the same pictures, then the half-line of e lies in the closure of the half-lines of the Tᵃe′, a ≥ 0. *If T has an eigenvalue not on the unit circle:* let V₁ belong to the eigenvalues of greatest absolute value and V₂ to the others; both are ≠ 0, as the determinant is ±1. Take e, e′ with components ≠ 0 in both. The half-lines of Tᵃe′ tend to V₁, so e can only be one of the Tᵃe′. *If all eigenvalues lie on the unit circle,* they are roots of unity (Kronecker). If some power of T is 1, orbits are finite. If not, some power Tᵏ is unipotent; take e, e′ whose half-lines Tᵏ does not fix. The orbit of e′ tends to half-lines that it fixes, and again e must be one of the Tᵃe′. In each case only countably many e have the pictures of e′, but there are uncountably many half-lines, as D ≥ 2. ∎

*Test:* `scratch/laws.py`: for all 3,990 weighted laws with different ends and words up to lengths 6 and 7 the formula for D and the end coefficients hold; D = 1 only for f∘g = g∘f and f² = g²; for 76 laws of equal length structures were built from D free numbers and the law verified.

**With orders.** For the laws of 5.2 the group has finitely many one-sided orders exactly in the listed cases: ℤ has two, the Klein bottle group four; for D ≥ 2 the signs of the whole combinations of the e's at one point give uncountably many [hand; uses that these groups, with one relation that is no proper power, have a one-sided order: Brodskii, Howie, from memory]. So here the conjecture is right.

**A second reason for care.** If the maps are invertible and only one orbit is looked at, pictures correspond not to orders but to closures of classes of conjugate orders. For x+1 and 2x on the whole line all positions of the starting point then look alike, although the group has uncountably many orders. In 2.4 the well-order has a least point, and this makes the difference.

**Not covered:** laws without positive weights. Some have no structures at all: from f³∘g³ = g∘f follows f(x) > g²(x) for all x and g(z) > f²(z) for z = f(x), a contradiction. g∘f = f²∘g has uncountably many sets (2.4). Several laws at once are not covered either.

**What this says.** A law acts on the "commutator" sequence e, the difference between f∘g and g∘f seen from level to level, as a linear recurrence. Pictures can be almost unique only if this recurrence leaves one free number, whose size does not matter, and not two, whose ratio does. This is the exact place of the real number that hides.

## 6. Commuting maps, all cases [hand]

**Theorem.** Let f, g commute on a well-order α, with x < f(x), x < g(x). Cut α into blocks: x ≤ y belong together if some word takes x to y or above. In each block g has a translation number θ in [0, ∞] against f.
* If θ is irrational, the pictures of the block are those of 2.2 for θ.
* If θ = n/m (also 0 = 0/1 and ∞ = 1/0), they are determined by a set, closed downwards, of finite words over {0, ±1, ±2, …}. There are countably many such sets.

The pictures of α are determined by the finite sequences of blocks, described in this way. **So only irrational θ give more than countably many.**

*Proof.* Pass to the direct limit along f∘g, in which f and g are invertible; the pictures stay the same. The first case is 2.3. For θ = n/m let t = f⁻ⁿgᵐ and let h be a word in f, g and their inverses that generates the group together with t and moves up. All tᵏ(x) stay below f²(x), or below g²(x) if θ = ∞, but some hᵏ(x) does not. So h moves each block of t to another one: a block kept by h would give h(x) ≤ t^{±N}(x), hence hᵏ(x) ≤ t^{±Nk}(x) for all k. h commutes with t, so it keeps the label of a block: 0 or ±(width). The rest is as in 4.1, without the change of sign. ∎

The examples of section 3 are the case θ = 1: L_k has the one-letter words up to k, and S_r* the alternating words of length r in 0 and ω. This also shows where the ladder comes from: there are infinite increasing chains of closed sets of words.

## 7. Least endomorphisms and least copies

M is a well-order X with relations, each with finitely many places. An *endomorphism* is a strictly increasing map X → X that keeps all relations; non-relations can be kept, too, if they are added as relations. The question: when is there, above every list of lower bounds that some endomorphism satisfies, a least one? Section 1 gave a sufficient condition: all relations are closed under minima.

**Answer in one line.** For copies of finite tuples there is an exact condition on single tuples of single relations. For whole maps there is a better sufficient condition than before, but no exact one that can be read from finite parts.

### 7.1 Whole maps: what is enough [Lean, `RoadFoothillsLeast`]

* **`least_iff_inf`.** Least endomorphisms exist above all bounds if and only if the minimum of two endomorphisms is one. It is enough to know this for bounds at finitely many places (`finite_bounds`).
* **`inf_of_up`.** It is enough that every relation R satisfies: *if x, y, z ∈ R and x ≤ y, x ≤ z, then min(y, z) ∈ R.* Nothing is asked of y, z without a common lower member. The reason: an increasing map f of a well-order has x ≤ f(x), so the identity lies below all endomorphisms.
* **`up_of_median`.** So closure of the relations under *medians* is enough as well. For maps of a well-order, medians give minima, since the median of f, g and the identity is min(f, g).
* **`inf_of_copiesUp`.** Still weaker, and also enough: for x ∈ R and two *copies* y, z ≥ x of x, min(y, z) ∈ R. A copy of x keeps the order and all relations among the places of x.

### 7.2 Finite tuples: the exact condition [Lean]

**`least_copies_iff`.** Every finite tuple has a least copy above any bounds that some copy satisfies, if and only if for each relation R, each x ∈ R and any two copies y, z of x the tuple min(y, z) is in R. For copies above the tuple the same holds with y, z ≥ x (`copiesUp_iff`).

So one has to look only at tuples with as many places as one relation has. Different relations matter only as far as they hold among the places of one such tuple. For the same reason, if all relations have at most k places, bounds at k places decide [hand].

### 7.3 Whole maps: no condition on finite parts is exact [hand]

**Theorem.** For computable structures of order type ω³ (countably many relations with one or two places, given by one program) the statement "least endomorphisms exist above all bounds" is Π¹₁-complete. In particular no arithmetical condition is equivalent to it.

*Proof.* By 7.1 it is Π¹₁. Let S be a computable tree of finite sequences of numbers. The structure M_S consists of blocks −1, 0, 1, 2, …:
* block −1: points p < q < d₀ < d₁ < …
* block i ≥ 0: points aᵢ < a′ᵢ < bᵢ < b′ᵢ, then the points eᵢ(σ), σ ∈ S, shorter σ first, those of one length in type ω or finite. The *root* of block i is eᵢ(∅), that of block −1 is d₀.

Relations: "is a root"; one label for each kind of point in the blocks i ≥ 0, that is, for a, a′, b, b′ and each σ; "is p, some aᵢ or a′ᵢ"; "is q, some bᵢ or b′ᵢ"; Q for the pairs (dₙ, dₙ₊₁) and (eᵢ(σ), eᵢ(τ)), τ a child of σ; for each m ≥ 0 the relation B_m between the root of a block i and each point of block i+m; Z for (p, q), (aᵢ, b′ᵢ), (a′ᵢ, bᵢ).
*S has no infinite path.* Let f be an endomorphism. If f(d₀) were the root of a block i ≥ 0, then by Q the f(dₙ) would run along an infinite path. So f(d₀) = d₀, and B_m, the labels and Q fix all other points. The identity is the only endomorphism, and the statement holds.
*S has an infinite path.* Send dₙ to its point number n in block 0, and each point of a block i ≥ 0 to the point with the same label in block i+1. For p, q there are two choices, (a₀, b′₀) and (a′₀, b₀). Both give endomorphisms. Their minimum has (a₀, b₀), which is not in Z. So the statement fails. ∎

All M_S fail the condition of 7.2 in the same way, at the pair (p, q). Whether this does harm depends on whether the two copies of (p, q) extend to maps of the whole structure, and that is a question about infinite paths. If each copy y ≥ x of a finite tuple x extends to an endomorphism, the condition for copies above the tuple in 7.2 is exact for whole maps, too.

### 7.4 No fixed number of bounds [hand]

For each n ≥ 2 there is a structure of type ω in which a least endomorphism exists above any bounds at fewer than n places, but not above all bounds at n places. Take points p₁ < … < pₙ < d in block −1, and in each later block three candidates 0, 1, 2 for every p_j and a root. Relations as in 7.3, without Q; Z contains (p₁, …, pₙ) and in every later block the tuples of candidates in F = {0,1}ⁿ without (1, …, 1), together with (1, …, 1, 2) and (2, 1, …, 1). Endomorphisms are the identity and the shifts by k ≥ 1 blocks with a choice from F. Bounds at fewer than n places leave a least choice; the bound 1 at all n places leaves two that are not comparable. This uses a relation with n places.

**What this says.** For a *finite* solution one can check "minimum of two solutions is a solution" on small tuples. For a solution that is a whole map the same check is only sufficient. If it fails on a small tuple, nothing follows until one knows that both small solutions extend.

**Link to the summit (MIXED-MINIMA).** There least solutions of finite lists are asked for, so 7.2 is the case that is like it, not 7.3. Lane E uses medians for another purpose (`par_iff_one`); by 7.1, medians of *maps* already give minima, while for finite copies this needs copies above the tuple.
