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
- Left: sums with ω·x; ω^x without sums; the exact place of the ∃∀-pictures of ε₀ between Σ₁ and Σ₂; whether "nothing between" for generators alone is decidable (outposts 3–6 of the programme).
