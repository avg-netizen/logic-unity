# Region P, first climb: what one alternation reads

Lean: `lean/LogicUnity/CrossRepo/RoadFoothillsAlternation.lean`; used from region H: `extend`, `one_mark`. Hand proofs have no second reader. No claim of novelty.

## 1. The method for "few", and the list for order alone [hand]

Let a structure be built from a line τ of generators, in such a way that every increasing map of finitely many generators extends to an embedding of what is built from them. An ∃∀-statement with witnesses x̄ passes from the structure over τ to that over τ' if the generators v_1 < … < v_r in x̄ can be replaced by v'_1 < … < v'_r in τ' so that every *finite* gap (below v_1, between neighbours, above v_r) keeps its size. For then any finite set of further points over τ' goes back into τ with the v'_i sent to the v_i: a gap that is infinite in τ takes everything.

If τ is an infinite ordinal, write τ = ω·β + m with m finite, β ≥ 1. The only finite gaps that reach the top are in the last m places. So:

**The ∃∀-pictures over an ordinal τ depend only on τ if τ is finite, and only on m if τ is infinite.** For m ≤ m' those of remainder m are among those of m'. The finite τ form an antichain together with each other and with the infinite ones. So the list is: 0, 1, 2, … (an antichain) and one chain ω, ω+1, ω+2, …

This is the list for order alone. The differences are seen when "generator" is an existential or universal property and "no generator between" is universal, as in all cases below.

- **Sums and parts.** Such a set is a copy of ω^ξ (if it is not {0}). Generators: the exponents. So the list is ξ = 1, 2, 3, … and one chain for infinite ξ by remainder. Neighbours betray nothing new: the neighbour of x is x + e, a sum with the least nonzero member e. "No degree strictly between x and y" is universal: no w with x + w = w and w + y = y. All of these are decidable (Büchi).
- **One colour is too much.** On ω with a colour, "1, then n points without colour, then 1, all neighbours" is an ∃∀-picture. Words built from the blocks 1 0^n 1 with n ∈ S, n ≥ 1, show exactly the n ∈ S. Continuum many, an antichain; and a decidable colouring can have an undecidable set of ∃∀-pictures (list the blocks by a computable function). So the first seed was half wrong: order alone is fine, order with colours is not.

## 2. Sums, φ_0, …, φ_{n-1} and parts: few

Let M be nonempty and closed under the operations and parts (then 0 ∈ M), and τ the order type of its atoms, the common fixed points. By `extend` (region H, Lean) the method of section 1 applies, with the atoms as generators; 0 atoms are allowed.

**So the ∃∀-pictures of M depend only on the number of atoms if it is finite, and on the finite remainder of their order type if not.** Countably many: an antichain 0, 1, 2, … and one chain of type ω. "x is an atom" is φ_{n-1}(x) = x, and "no atom between" is universal, so all these are different. [hand]

The same holds for sums with the two-place function (a, x) ↦ φ_a(x) and parts, with the strongly critical numbers as generators. [hand]

With infinitely many marks among the atoms this fails: a row of marked and unmarked atoms is an order with a colour. So "marks are harmless" (region H, section 19) is a statement about ∃ only.

## 3. … but not decidable: the single statement that does the damage

`mul_iff`, `mul_iff_epsilon` [Lean]. Let the structure be the ordinals below any epsilon number, with order, sums and ω^x. Consider the statement

> **(neighbours)** whenever z = u + ω^p + ω^q + v with q ≤ p and v < ω^q, then p = ω + q + n.

It is universal, and all its variables are bounded by z. It says that any two neighbouring exponents in the normal form of z differ in a fixed way. If in addition z ends with 1, the exponents of z are, from below, 0, ω + n, ω·2 + 2n, …, and its first exponent is ω·m + n·m for some m. The step works because ω is added from the left and n from the right: ω + (ω·i + j) + n = ω·(i+1) + (j + n). One exponent carries two counters.

**k = n·m holds (n ≥ 1) if and only if there are a point L without predecessor and points z, z' such that z has steps n and first exponent L + k, and z' has steps 1 and first exponent L + m.** This is ∃∀. A conjunction of ∃∀-statements is again one, so every Diophantine equation over ℕ becomes one ∃∀-statement (products with a factor 0 are treated apart).

**Hence the ∃∀-pictures of ε₀, and of every set closed under sums, ω^x and parts, are undecidable** [Lean for the definition of multiplication; the theorem of Matiyasevich, Robinson, Davis and Putnam; the last step by hand; a set closed under parts is a copy of an initial segment by `extend`]. The same for the longer lists φ_0, …, φ_{n-1} and for the two-place function, since φ(0, x) = ω^x and 0 is a member. All points used lie below ω^{ω²}.

The ∃-pictures of the same sets are decidable (region H, sections 10 and 14). So the border runs exactly between ∃ and ∃∀. From above: a true ∃∀-statement about ε₀ has the form "there is a finite term such that for all finite terms …", so the set lies in Σ₂ of arithmetic; it is at least as hard as Σ₁. Its exact place was not looked at.

## 4. Sets closed under sums only: a unit no longer helps

`unmarked` [Lean]. The sets M_D of `RoadFoothillsOneMark` lie below ω³, contain 1, are closed under sums, and all have the same ∃-pictures. The point ω + 1 had to be marked there. With one alternation it finds itself: "s swallows every smaller member" is universal, and among the points with this property only ω + 1 can play the part of the mark. So the differences of D can be read: with the sets of `pairs` continuum many sets of ∃∀-pictures, an antichain, and undecidable ones for decidable D.

What was hidden before and is betrayed now: *the least member of each degree.* In a set without parts this point can be any point of its degree.

The same for sums and ω^x without parts [hand]: in the set of `wild_mark` (region H, section 19) the mark ε₀ + 1 is the only point that no operation on smaller members reaches or crosses, except 0 and the epsilon numbers above ε₀; and with an epsilon number in the place of the mark no point is small.

Below ω² there are only countably many sets with a unit anyway (region H, section 16).

## 5. The condition

One alternation reads neighbours. So ask what the structure keeps in rows.

- **Few** as long as the only row is the line of generators, and this line carries no colours, marks or missing parts. Then all that can be read are lengths of finite gaps.
- **Decidable** as long as the row inside a single point (its normal form) can only be cut and joined. That is the case for sums. As soon as the entries of the row can be calculated with, as exponents can by ω^x together with sums, two neighbouring entries can be tied by a rule, and one point holds a computation.

In one sentence: *few means that no colour can be written on the generators; decidable means that no rule can be written between neighbouring entries of one point.* The two are independent: sums with ω^x and parts are few and not decidable.

## 6. The idea for others

If a notion of order 2 is to be compared with a finite calculus, count and decidability should be asked separately. There may be only countably many types, each with a clear description, and still no program that lists what is true in one of them. What does the damage is one harmless looking sentence, "any two neighbours in z differ by this step", and it needs only one point z and quantifiers bounded by it. A calculus stays safe if "nothing between" may be said about the generators and not about the entries of a normal form.

## 7. Dead ends and what is left

- "Order with colours is surely few": false.
- Left after the first climb: sums with ω·x (now section 12); ω^x without sums; the exact place of the ∃∀-pictures of ε₀ between Σ₁ and Σ₂; whether "nothing between" for generators alone is decidable (now sections 8–10).

---

*Second climb. M is a nonempty set closed under sums, φ_0, …, φ_{n-1} (n ≥ 1) and parts; A is the set of its generators (common fixed points), τ the order type of A. Letters w stand for generators. A **plain term** is built from points and generators with sums and φ_0, …, φ_{n-1}.*

## 8. Generators see only boundedly much of a point [Lean]

`critical` (`RoadFoothillsCritical`). Let t, t' be two plain terms in points x̄ and generators w̄. For every choice of x̄ there is a set C of at most 7^(length of t and t') ordinals such that the comparison of t and t' depends only on the position of w̄ among each other and to C. **The bound depends on the terms and not on x̄**, however long the normal forms of x̄ are.

*Why.* Write terms as sums of items: points, generators, values φ_a(s). Two sums are compared by their first items. Equal items cancel; a smaller first item is swallowed by the rest or decides; for two points x ≤ x' = x + r the point x cancels as a whole, whatever its length. φ_a(s) against a point c is s against the least d with φ_a(d) ≥ c. Each step makes the terms shorter and needs at most six shorter comparisons; at the end a generator is compared with a generator or with one ordinal.

So a generator that runs along a point cannot read its entries: x + w = x' + w only says that x and x' agree above w. Test by computer: 250 pairs of terms, points with up to 17 fixed points: never more than two changes of sign (`scratch/critical.py`).

## 9. Decidable again, for every pattern of quantifiers over generators [hand, on section 8]

**Theorem.** Consider statements

> there are points x̄ such that Ψ(x̄),

where Ψ is any first-order statement whose quantifiers, ∀ and ∃ in any order and number, run through generators only, and whose basic parts are t ≤ t' and t = t' for plain terms. For M as above their truth is decidable if the first-order theory of (A, <) is, and depends only on this theory (and n). So it is decidable for every explicitly given τ, and there are only countably many sets of such pictures.

*Proof.* (1) In `critical` all critical points arise from x̄ by a fixed finite list of steps: x' = x + r; first summand and rest; the least d with φ_a(d) ≥ c. The last is described without quantifiers: d = 0, or φ_a(d) = c, or d = e + 1 and φ_a(e) < c ≤ φ_a(d). All these points lie in M. So Ψ(x̄) is equivalent to a finite disjunction of: "there are points c̄ that stand to x̄ in the ∃-picture Π_j, and Θ_j(c̄)", where Θ_j speaks only about the order of A and the places of c̄ in it.

(2) Let e_i be the greatest generator ≤ c_i, if there is one. It exists: it is the greatest generator hidden in c_i. The place of c_i in A is given by e_i and by whether c_i = e_i. So Θ_j becomes a first-order statement about (A, <, ē).

(3) Apply the map ν of region H, section 14, with the e_i as visible generators and all others replaced by points that are not generators. Π_j survives, since every point of Π_j that is a generator is counted among the c_i. The new points are built from the e_i alone, and each new c_i is built from generators ≤ e_i, so it stays below the next generator of M. Nothing changes in (A, <, ē). So we may assume that x̄ and c̄ contain no hidden generators except the boundedly many e_i.

(4) Two separate questions are left. Has Π_j a solution built from finitely many given generators ē in this order? That is the procedure of region H, section 14. Are there ē in A in this order with Θ_j? That is a sentence about (A, <). ∎

For well-orders the first-order theory is decidable and there are countably many of them (Mostowski and Tarski; Doner), hence the last sentence of the theorem.

With one block ∀w̄, everything reduces to one kind of universal statement: **"between two given points (or below the first, or beyond the last) there are at most k generators."** A finite disjunction of ∃-pictures with such bounds is equivalent to every ∃∀-statement of this kind.

## 10. The list: which universal statements are allowed

A calculus may, after its points x̄ are given, say the following "for all generators w, w', …" (also "there is a generator", in any order):

1. comparison of generators with each other and with points: w < x, w = x, x < w < y; so "no generator between", "at most k between", "only finitely many" as far as first-order logic on a well-order can say it, "each generator between x and y has a next one below y";
2. comparison of sums: x + w ≤ y + w', w + x + w = z, w·k + x ≤ y for fixed k;
3. comparison of values: φ_a(x + w) ≤ y + φ_b(w' + z), at any depth, a, b < n;
4. leading exponents and first summands of plain terms: the leading exponent of x + T is the greater of the two leading exponents, that of φ_0(s) is s, that of φ_a(s) for a > 0 is φ_a(s), so they reduce to 1–3.

Not allowed:

5. "the part of x below w" together with its leading exponent (section 11: undecidable with one w);
6. a new point after a generator: "for every w there is a point y …", even if y is a part of x (the same example);
7. quantifiers over points in the place of quantifiers over generators (section 3).

"w is a summand of x" is safe, although it breaks the bound of section 8; so are all statements about the entries at one place w (section 15). "The part of x below w" is not safe, even in plain terms only (section 23).

## 11. The smallest step beyond: one generator with remainders [Lean]

`mul_iff_one` (`RoadFoothillsOneGenerator`), for every list φ_a, a < m, m > 0. Let x|e be the part of x below ω^e, and ℓ(x) the leading exponent. Let z be the sum of the first generators up to a, and x a sum of terms ω^(w + c_w), one for each of them. The statement

> for every generator w ≤ a: ℓ(z|(w+1)) = w, and if w is not the first, then v = ℓ(z|w) is a generator and v ≤ ℓ(x|w) < v + ω, and ℓ(x|(w + ω)) = w + (ℓ(x|w))|1 + n

says that the numbers c_w grow by n from one generator to the next. Such rows are automatically finite. So k = l·n if and only if there are a and rows x, x' with steps n and 1 that end with a + k and a + l.

**One universal quantifier, over generators only, is enough to define multiplication**, once x|e and ℓ may be used. So with infinitely many generators the pictures "points x̄, one quantifier ∀w over generators, then remainders of points" are undecidable [Lean for the definition; Matiyasevich and others for the last step; M is replaced by the ordinals below φ_n(ω) by `extend`]. With finitely many generators this example says nothing.

**Answer to outpost 4.** It is not the number of universal quantifiers that does the damage. Any number and any alternation over generators is harmless as long as the terms are plain; one is too many as soon as it can cut a point open. What matters is whether the quantified thing can be *located inside* a point.

For quantifiers over all points with plain terms: four variables suffice (section 3). Whether fewer do was not settled. One variable is not trivially harmless, since x + y = y + x with x = ω + 1 holds exactly for y = 0 and the points ω·j + 1, so the truth value can change infinitely often. I found no way to compute with that.

## 12. Sums with x ↦ ω·x on ω^ω: not decidable either [hand; checked by computer for short rows]

Points are Σ ω^i·c_i with finitely many c_i. Choffrut's theorem says that the full first-order theory of (ω^ω, +, x ↦ ωx) is undecidable. **One alternation is enough.**

*Level comparison without quantifiers:* for x, y ≠ 0, x + ω·y = ω·y says that the degree of x is at most that of y.

*Rulers.* s = t + s' = ω²·s' + ω has exactly the solutions s = ω^(2L+1) + … + ω³ + ω. Likewise t + s' = ω·s' + 1 gives s₁ = ω^K + … + ω + 1. If s = h + q + r and q + r = ω²·r + ω, then q is a single power ω^(2i+1), up to lower terms that r swallows, and r is the ruler below it. So universal quantifiers over h, q, r run through the levels.

*A row* is x = Σ (ω^(2i+1) + ω^(2i)·c_i), i ≤ L, all c_i ≥ 1. It is described, with s and s₁ of the same degree as x, by

- **no gaps:** if s₁ = h + q + r, q + r = ω·r + 1 and x = u + q + W, then the degree of r is at most that of W;
- **separators are single:** if s = h + r, r ≠ 0, x = u + V, and V has the degree of r, then V + r = r + r;
- **steps:** if s = h + q' + q + r, with q + r = ω²·r + ω =: R and q' + R = ω²·R + ω, and x = u + q + B, B < q, and x = u' + q' + B', B' < q', then B' + ωR = ω²·B + ωR·(n + 1).

In the last one B begins right after the separator, so it holds the *whole* block ω^(2i)·c_i; ωR has the level of the next block and swallows everything below it. So the equation says c_{i+1} = c_i + n.

For a step n that is itself a variable, take a row N with steps 0 and write B' + ωR = ω²·B + B_N' + ωR, where B_N' is the block of N at the level of B'. The first entry c_0 is read off as x = y + ω + c_0. The last entries of two rows are compared by B + ωr = B* + ωr at the top. So for k, n, l ≥ 1: k = n·l if and only if there are rows of one length with first entries and steps (n, n), (1, 1), (n, 0), (k, 0), (l, 0), such that the first ends like the fourth and the second like the fifth. This is ∃∀; every Diophantine equation follows as in section 3.

Test (`scratch/omegax.py`): for L = 1 with coefficients up to 5 and L = 2 with coefficients up to 4 (13,580 points; lower terms of q with coefficients 0 and 1), the three conditions single out exactly the expected rows for the steps 0, 1, 2 and 0, 1. The rows with a variable step were not run.

The number of universal quantifiers was not kept small; there are about ten. Existential statements alone were not looked at: the rulers show that they can already describe points of unbounded length.

## 13. The idea for others

**Quantify over what the structure is built from, never over what a point is built from.** A finite calculus stays decidable if, after its points are named, it speaks about generators with any quantifiers it likes, but only through values of whole terms. The test for a proposed rule is short: does it let a generator w return a part of a given point that depends on w (a remainder, the next entry, "the summand at w")? If yes, one such quantifier may hold a computation. If no, section 8 gives a bound that does not depend on the points.

If a notion of order 2 behaves well although it says "nothing between", a first question is whether its "nothing" is about generators in this sense.

## 14. Dead ends and what is left

- "Every universal quantifier costs something": false, see section 9.
- First try at section 12 without separators failed: one cannot see from below whether a block is cut in the middle. "V < ω·r" is not the comparison of degrees either (found by the computer test); x + ωy = ωy is.
- Left: "w is a summand of x" as the only addition to plain terms; one, two or three universal quantifiers over points; ∃-statements for ω·x; ω^x without sums; the two-place function (a, x) ↦ φ_a(x) in section 8, where the index a may contain generators.

---

*Third climb. The **entry** of x at a generator w is the number of times w occurs as a summand in the normal form of x; it is 0 if w does not occur. A **place** is a generator. A place is fixed if it is one of the boundedly many critical places of section 8, and moving if it is given by a quantifier.*

## 15. "w occurs in x": one moving place is safe [hand]

**Theorem.** In the statements of section 9 one may add, for quantified generators w,

- "w occurs in x", "w occurs exactly k times", "at least k times",
- "the entries of x and y at w are equal", and every other statement of linear arithmetic about the entries of the points x̄ *at the same place w*, also together with entries at fixed places,
- quantifiers over finite sets of generators.

Truth is decidable whenever the weak monadic theory of (A, <) is, and depends only on it. For well-orders it is (Büchi).

*Lower bound.* A finite set X of generators is the point ΣX, and "w ∈ X" is "w occurs in x". So "there are points x̄, then quantifiers over generators" with this one addition already says everything that begins with existential set quantifiers in weak monadic logic.

*Proof.* Steps (1) and (2) of section 9 are unchanged; the entries of a plain term at w are sums of entries of x̄, chosen by plain comparisons. Take a solution of the ∃-picture Π_j, with c̄ among its points. Call a summand value visible if it is a point of the picture, the first summand of one, or the place where two points first differ. There are boundedly many visible values. Between two neighbouring visible values p > p' the picture demands only this of the entries: some points have entry 0 there (those with first summand below p), some have equal entries (those that differ first below), and in u + v = z the entries of z are those of u or of v. So in each such interval the points fall into finitely many classes, the class 0 and free ones. Conversely any finite content may be put into each free class of each interval: the first differences do not move, so the order of all points stays, and with it all values φ_a and the room for hidden arguments (region H, section 14; room is decided at the visible places).

So give every generator w the colour that says which of the finitely many arithmetical statements in Ψ hold for the entries at w. In each interval a fixed, computable set of colours is possible, by Presburger's theorem; entries at fixed places enter as parameters, and "all colours in this set are possible" is again linear arithmetic about them. All finite colourings with these colours occur. "There are x̄" thus becomes "there are places ē and a finite colouring", which is weak monadic logic over (A, <). ∎

## 16. Two moving places: not safe [Lean]

`mul_iff_places` (`RoadFoothillsTwoPlaces`), for every list φ_a, a < m, m > 0. Consider points x, y, N and, for all neighbouring generators v < w up to a:

> entry of y at w = entry of x at w + entry of N at w; entry of N at w = entry of N at v; entry of x at w = entry of y at v.

If x has entry 0 and N has entry n at the first generator, then x has entry i·n at the i-th. The row is finite as soon as every generator up to a, except the first, has a neighbour below. So multiplication is defined, and the pictures are undecidable if there are infinitely many generators.

Only the *equality* of entries at two places was added to section 15. Even the addition at one place can probably be dropped: points with entries are finite words with a number at each position, and first-order logic with order and "same number" is undecidable on such words, already with three variables (Bojańczyk, David, Muscholl, Schwentick, Segoufin, "Two-variable logic on data words"; as quoted in search results, the paper itself was not read).

**The completed list**

| Statement, w and w' quantified generators | |
|---|---|
| comparisons of plain terms | safe (sections 8, 9) |
| w occurs in x; exactly k times; entries at w satisfy a linear condition | safe |
| entry of x at w compared with an entry at a fixed place, or with a finite point | safe |
| quantifiers over finite sets of generators | safe |
| entry of x at w = entry of y at w' | not safe |
| part of x below w, with leading exponents | not safe with one w (section 11) |
| "there is a point y" after a quantifier over generators | not safe |
| part of x below w, in plain terms only | not safe (section 23) |
| "w is hidden somewhere in x" (at any depth), x a given point | only finite sets of generators can be said; which ones occur together is not worked out (section 24) |
| "w is hidden somewhere in t", t a plain term with a quantified generator | not safe (section 24) |

## 17. One universal quantifier over all points: safe [hand; tested]

Let y be a variable for all points and t, t' plain terms in x̄ and y. **Only the following can be seen of y**, for a set C of ordinals whose size is bounded by the length of the terms:

- the order of y and the members of C, and which φ_a fix y;
- if the first summand γ of y is in C, so y = γ·j + r with r < γ: the comparison of j with boundedly many numbers, and the order of r and the members of C.

*Why.* Work as in section 8, with y as a further kind of item. It is new only when y meets a point x with the same first summand γ. Then both sides become γ·(number) + rest. An item that contains y is at least γ, so after the last item with first summand γ no item contains y any more. What is compared are numbers j + k and then two rests, each of the form r + d or x⁻ + d with constant d < γ, and r + d against a constant is one cut in r. So the case does not repeat itself. A value φ_a(s) with y in s is at least the first summand of y, with equality only for s = y fixed by φ_a.

The case with γ is real: x + y = y + x is of this kind (section 11).

So "for all y" says that certain of these boundedly many classes are empty. Whether there is a point fixed by given φ_a between c and c' is a statement about points of M, or for generators one of section 9. **So ∃∀-pictures with one universal quantifier over points and plain terms are decidable.**

Test (`scratch/onevar.py`): 450 pairs of terms, about 60 to 230 points y for each draw near all places of x̄, with j ≤ 2 and divided by which φ_a fix y: at most 5 changes of sign, and no growth from points with 5 generators to points with 33. Without the division by fixed points the number grows; that was my first, wrong, version of the claim.

## 18. Three are too many [Lean]; two: see section 22

`mul_iff_three` (`RoadFoothillsThree`). In section 3 the rest v is not needed: "after u + ω^p comes the exponent q" is u + ω^p + ω^q ≤ z < u + ω^p + ω^(q+1). So **three universal quantifiers over points, with order, sums and ω^x, define multiplication** below every epsilon number.

*Two:* **the expectation in the rest of this section was wrong; two are already too many (section 22).** It is kept because the mistake is instructive. I wrote: they should be safe, for this reason. If y follows a point x up to an entry e, the terms in y and z can compare z with e, with the parts of e, and with the tail of x that begins at e. They cannot reach the entry before e: it is the end of y, and no plain term returns the end of a point. They cannot reach the next one except as part of the whole tail, since every term in z that is not constant is at least the first summand of z. So two quantifiers seem to say only "each entry, and each tail, has a property by itself", and rules of this kind survive when entries are left out. A rule between neighbours needs three: the head, one entry, the next. A proof would have to do section 17 with the entry as a parameter.

## 19. ω^x and order, without sums: decidable even in full [hand, sketch]

**The first-order theory of (ε₀, <, x ↦ ω^x) is decidable.** Let t_0 = 0, t_{k+1} = ω^(t_k) and I_k = [t_k, t_{k+1}). For x in I_k the block B(x) = [ω^x, ω^(x+1)) has order type ω^(x+1), its first element is ω^x, and the blocks of x ∈ I_k in their order make up I_{k+1}. So from I_2 = [ω, ω^ω) on, a point is a finite word: an element of I_2, then a position in its block, then a position in the block of that, and so on. Longer words are greater, words of the same length are ordered by the first difference, and x ↦ ω^x adds the letter 0.

For x ≥ ω each block has type ω^(x+1) with x + 1 ≥ ω, and all such orders have the same first-order theory as ω^ω (Mostowski and Tarski). In an Ehrenfeucht–Fraïssé game one answers in each block separately; so all blocks may be replaced by ω^ω without changing the theory. What is left is a structure of finite words over the alphabet (ω^ω, <), in which order and "add 0" are read by finite automata whose steps are first-order statements about the letters. Such relations are closed under "and", "not" and "there is", and emptiness is decidable because the theory of (ω^ω, <) is. The beginning, I_0 to I_2 with n ↦ ω^n, is the sum of blocks of types ω^(n+1), whose types of a given depth are computable and constant from some n on. ∎

So ω^x alone holds no computation, sums alone hold none, and both together do so with one alternation.

## 20. The idea for others, sharper

**Count the moving places.** A rule may look at one quantified place in the given points, and at all fixed places, with full linear arithmetic. As soon as it compares what stands at two moving places, it can hold a computation. The three-quantifier example is the same thing for quantifiers over points: head, entry, next entry.

## 21. Dead ends and what is left

- One universal quantifier over points does *not* leave a bounded number of intervals for y: φ_0(y) < y + y changes at every fixed point, and x + y = y + x at every multiple. The right statement is the one of section 17.
- Attempts to forbid a wrong neighbour with two universal quantifiers failed: "s(q) is an entry of z" is existential, "it is not" is universal, and one needs "if q is an entry, then s(q) is one".
- Left: a proof for two quantifiers over points; the part of x below w in plain terms; generators hidden at any depth; sections 15 and 17 with the two-place function.

---

*Fourth climb.*

## 22. Two universal quantifiers over points are too many [Lean]

`mul_iff_two` (`RoadFoothillsTwo`). Write "y comes after z in X" for z + ω^y ≤ X < z + ω^(y+1): cut at z, the rest of X begins with the exponent y. Take the rule, for all points z and y:

1. if ω + y + n comes after z in X, then y comes after z + ω^(ω+y+n) in X;
2. if y comes after z in X, then y = 0 or y ≥ ω;
3. if y + ω = ω + y, y ≥ ω and z + ω^y ≤ X, then z + ω^(y+n) ≤ X.

**If X obeys the rule and begins with the exponent ω·i + j, then j = n·i;** and X = Σ ω^(ω·i + n·i), i ≤ m, obeys it. So, with order, sums and ω^x below any epsilon number: k = n·m if and only if there are points L, X, X' with L + ω = ω + L such that X obeys the rule for n and begins with L + k, and X' obeys the rule for 1 and begins with L + m. The number n is itself a point here, so products of variables are covered at once, n = 0 included. ∃∀-pictures with two universal quantifiers over points and plain terms are undecidable.

*Why it works.* Entry ω·(i+1) + j has the form ω + y + n only if j ≥ n, and then y = ω·i + (j − n) must come next. (3) says that j ≥ n as long as i ≥ 1: y + ω = ω + y holds exactly for the multiples ω·a, a finite, so no exponent lies in [ω·a, ω·a + n). At i = 0 only the exponent 0 is allowed, by (2). So i and j must run out together.

*What was wrong in section 18.* I looked for terms that compute the next entry from the present one, and there are none, since terms only grow. But the quantified y may be the *next* entry, and then a plain term names the *present* one. A quantifier inverts every increasing term for nothing.

**So the border for quantifiers over points runs between one and two.** One is the place, the other the entry; that is already two moving things.

*Section 17 in more detail, since everything now rests on it.* Let y ≠ 0 with first summand λ, y = λ·j + r, r < λ. Consider two plain terms, each a sum of items: points x, y, and values φ_a(s). The value of a sum is q·J + (rest of the last item with first summand q) + (the items after it, all < q), where q is the greatest first summand of its items and J counts it.

- Finding q means comparing first summands: λ with constants (a cut in y); φ_a(s) with φ_b(s') or with a constant (shorter terms, or s against a constant); φ_a(s) with λ. If y occurs in s, then φ_a(s) ≥ λ, with equality only if s(y) = y = λ is fixed by φ_a. If not, both are covered already.
- If the two sums have different q, that decides. Let q be the same.
- If q = λ, the counts are j·u + v and j·u' + v' with fixed numbers, so finitely many thresholds for j. If they agree, the items after the last one with first summand λ do not contain y, because items with y are at least λ. So what is left is r + d or a constant on each side: a cut in r, or nothing at all.
- If q ≠ λ, then q comes from points x or from values. Points on both sides cancel as in section 8 (x' = x + u). Otherwise a value is used up, and what is left is shorter, with the rest of x as a new constant.

So the length goes down, and only boundedly many constants arise. A place in X can enter only as one of these constants, and that is why a single quantifier cannot run along X. For two quantifiers this fails exactly at "constant": with z in the place of a constant the rest of X after z is a new constant for every z. ∎

## 23. The part of x below w, in plain terms only: not safe [Lean]

`mul_iff_tails` (`RoadFoothillsTails`), for every list φ_a, a < m, m > 0. Let w' be the next generator after w. The point

> x = Σ ω^(w + p(w)), for finitely many generators w,

holds an arbitrary map p with p(w) ≤ w, and "p(w) = v" is ω^(w+v) ≤ (x below w') < ω^(w+v+1). So with quantifiers over generators one can speak about arbitrary maps on a finite row. Two of them are a clock: one counts up to b and begins again, the other counts how often. With the generators as numbers this defines multiplication. No leading exponents are used. The number of quantifiers over generators was not kept small.

## 24. "w is hidden in x at any depth" [hand]

*For the given points x* each gives only a finite set of generators. This adds nothing worse than finite colourings, as in section 15. But I have not worked out which colourings a given ∃-picture allows, since hidden arguments bring conditions at every depth. So: no way to compute was found, and the decision procedure is not finished.

*For plain terms with a quantified generator it is not safe.* "v is hidden in x + w" says, for v < w, that v is hidden in a summand of x that is ≥ w. So for x = Σ ω^(w + p(w)) with p injective, the greatest w with this property is the place that points to v. A point holds in this way an arbitrary injective map g with g(v) ≥ v on a finite set of generators. Take h(j) = j + n, given by h(0) = n and h(next j) = next h(j), and g(i) = n·i, given by g(0) = 0 and g(next i) = h(g(i)). For n ≥ 1 both are injective and nowhere below the identity. So k = n·l is again defined. The rule "the statement may be applied to every plain term" is what does the harm.

The same check for section 15: the entry of x + w' at w is the entry of x if w ≥ w' (plus 1 if w = w'), and 0 below. So nothing new arises there, and section 15 stands.

## 25. The border in one table

| Quantifiers after ∃ | may use | |
|---|---|---|
| any, over generators | plain terms; entries at one place; finite sets | safe |
| any, over generators | also entries at two places, or parts below w, or hidden in x + w | not safe |
| one ∀, over points | plain terms | safe |
| two ∀, over points | plain terms | not safe |

## 26. The idea for others, corrected

*Count the moving places* holds, but the count must be made honestly. **A quantifier over points counts as a place and as an entry, and a quantified entry can be read backwards through every increasing term.** So the test for a rule is not "can a term reach the next entry?" but "can two quantified things be tied to neighbouring entries of one given point, in any way?" For quantifiers over generators the test is whether the statement gives a map from generators to generators; a set of generators is harmless, a map is not.

## 27. Dead ends, and the end of the region

- The sketch for two quantifiers in section 18. It also shows what to distrust: arguments of the form "no term returns …".
- Left as remainders: which colourings by hidden generators occur; the least number of quantifiers over generators in sections 16 and 23; ∃-statements for ω·x.

The questions with which this region was opened are answered. What is left would only add cases.

