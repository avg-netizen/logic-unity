# Region S: a calculus for the safe side (lane F, 26 December 2026)

General setting only: ordinals with order, sums, x ↦ ω^x (and φ_a in the outlook). Continues `foothills/P`. Grades: [Lean] = library module, lake-built; [hand]; [sketch].

## 1. How hard is one alternation exactly? [hand]

**Answer.** The true ∃∀-statements about ε₀ (0, order, sums, ω^x) are exactly as hard as Σ₁, not Σ₂. In general, for k ≥ 1, the true statements with k + 1 alternating blocks beginning with ∃ are Σ_k-complete. The whole ladder is shifted down by one step: the innermost block costs nothing.

*Upper bound.* Every ordinal below ε₀ is the value of a closed term. So the outer k blocks may run over closed terms, that is, over numbers. What is left is a statement with one block about closed terms, and such statements are decidable (region H, section 10; again in section 3 below).

*Lower bound.* Take a Σ_k-statement ∃n₁ ∀n₂ … about a Diophantine equation (its last block is written in the theorem on Diophantine equations). Numbers are the ordinals below ω. By `mul_iff_two` (region P) a product k = nm is said by "there are points that hold the rows, and the rule holds everywhere", so by ∃∀.
- Last number block ∃: "… ∃n_k and rows such that for all places the rule holds, and the equation is true". The rows join the last ∃; one new block ∀.
- Last number block ∀: "… ∀n_k and all rows: if the rule holds everywhere, the equation is false". The rows join the last ∀; "if the rule holds" adds one block ∃.

So Σ_k is reached with k + 1 blocks. ∎

In the question as it was put: the ∀ can run over numbers, but then no block is left for the rule of multiplication. Two consequences.
- A true ∃∀-statement has an example that can be checked. So these statements can have a complete list of axioms; section 3 gives one.
- The true ∀∃-statements are Π₁-complete. So **no computable list of axioms proves all true ∀∃-statements.** The calculus below stops where it must.

The same argument works for the ordinals below φ_n(0) with φ_0, …, φ_{n-1} (region H, section 14).

## 2. The list [Lean: `RoadFoothillsCalculus`]

Besides 0, + and ω^x two helping functions are used: y − x (the rest of y after x) and ℓ(x) (the leading exponent).

| | |
|---|---|
| 1 | < is a linear order, and 0 ≤ x |
| 2 | (x + y) + z = x + (y + z) |
| 3 | x + 0 = x |
| 4 | y < z → x + y < x + z |
| 5 | x ≤ y → x + (y − x) = y |
| 6 | x < y → ω^x < ω^y |
| 7 | x < ω^y → x + ω^y = ω^y |
| 8 | x < ω^x |
| 9 | 0 < x → ω^ℓ(x) ≤ x < ω^(ℓ(x) + 1), where 1 = ω^0 |
| 10 | x, y < ω^(p + 1) → x + y + ω^p = y + x + ω^p |

Line 10 is the only one that is not on the first page of every textbook: *points of the same size may be exchanged, up to smaller parts.* There is no induction and no well-foundedness in the list. For ordinals with fixed points of ω^x, line 8 becomes **8'**: x ≤ ω^x and 0 < ω^0.

`soundAt`: the ordinals below ε_o satisfy the list with 8'. `sound`: those below ε₀ satisfy the list with 8.

*How it became short.* My first list had 15 lines and a third helping function, "the part of x from ω^p on". Four lines follow from the others: 0 + x = x; ω^0 ≤ x for x > 0; x ≤ y → x + z ≤ y + z (`add_le`, from line 10); and the function with its two lines is not needed at all (section 4, step 2). Whether the ten lines are independent was not looked at.

## 3. The list is complete [Lean: `RoadFoothillsComplete`]

**Theorem** (`complete_iff`). A statement ∀x̄ φ with φ without quantifiers in 0, +, ω^x, =, < is true below ε₀ if and only if it holds in every structure that satisfies lines 1–10.

By the completeness theorem of first-order logic this means: if and only if it is provable from the ten lines. (This last step is not in Lean; the Lean statement speaks about all structures.)

**Theorem** (`complete_exists`). If ∃x̄∀ȳ φ is true below ε₀, there are closed terms t̄ such that ∀ȳ φ(t̄, ȳ) holds in every structure with the list. So the list proves exactly the true ∃∀-statements, and each proof begins with an example. With section 1 this is as far as any list can go in this order of blocks. It is the situation of Robinson's Q for the numbers, one block higher.

**Theorem** (`complete_at_iff`, with fixed points). For every ordinal o the universal statements that are true below ε_o are exactly those that hold in every structure with the list (8' for 8) and at most o fixed points g = ω^g. The added condition says nothing for infinite o. So all ε_o with o ≥ ω have the same true universal statements, and they are given by one finite list.

*Decidability without a procedure.* A universal statement about ε₀ is either proved by the list or refuted by closed terms. Both can be searched for. So the decidability of ∃-statements (region H, section 10) follows from the list alone.

## 4. Why it works

Let N be any structure with the list and F a finite set of its points. `picture`: F has an exact copy (order, sums, ω^x) among the ordinals, and its fixed points may be sent to any increasing places. This gives the theorems. Three steps.

1. **One place.** (`RoadFoothillsEntries`, `D p`.) The points d < ω^(p+1), taken up to parts below ω^p, are the possible entries at p. By line 10 they form a commutative monoid with cancellation; it is ordered, has differences and a least positive element. It may be very long, and N may have infinite descending sequences.
2. **No point has "its entry at p", but two points have a difference of entries.** (`Df`, `Df.trans`, `Df_self`.) Two points are compared at p if they have a common tail t ≥ ω^(p+1), up to parts below ω^(p+1). Differences add up and going in a circle gives 0; that is where line 10 is used a second time. Among finitely many comparable points one is lowest and gets 0. A power ω^q with q > p is automatically lowest (`power_low`), as it must be.
3. **From one place to numbers, and up.** (`RoadFoothillsSimplicial.approx`.) Finitely many elements of such a monoid can be sent to natural numbers with order and sums kept and the unit sent to 1. The proof is a Euclidean algorithm on relations. Then ν(x) = Σ ω^ν(p)·n_x(p), over finitely many visible places p, from below. A place that is seen only as an exponent gets the next free value; at place 0 the numbers n_x(0) must leave room for it (`room`).

With fixed points a hidden one can sit directly below a point of F. Then the leading exponent and the first difference after it must be added to the visible places; one round is enough.

The proof does not use the case of one quantifier over points (region P, section 17), so nothing of region P went into Lean.

## 5. Quantifiers over generators [sketch]

For the functions φ_0, …, φ_{n-1} replace 8 by: x ≤ φ_a(x), 0 < φ_0(0); φ_a strictly increasing; φ_a(φ_b(x)) = φ_b(x) for a < b; and a helping function that writes each fixed point of φ_a as φ_{a+1}(d), for a + 1 < n. Generators are the fixed points of the last function. The step from below then goes as in section 4.

For "∃x̄, then any quantifiers over generators, plain terms" add
- a function "greatest generator ≤ x" (if there is one),
- axioms for the first-order theory of the order type τ of the generators.

*Reason.* Region P, section 9 turns such a statement into: a picture of finitely many critical points, and a first-order statement about the order of the generators. The picture goes over by `picture`, which allows any increasing choice for the fixed points; the statement about the order goes over by elementary equivalence. **Gap:** the bound of region P, section 8 is in Lean for ordinals only. For this theorem it must be proved from the list.

If that works, the list is finite whenever the first-order theory of τ is finitely axiomatised, for example for τ = ω (a first point, every point has a next one, every other point has one before it, no last point).

## 6. Entries at one place: two schemes, not a finite list [sketch]

With entries at one quantified generator, finite sets of generators come in (region P, section 15), and the strength is that of weak monadic logic. A finite list as above does not suggest itself; two schemes do.
- **Points hold every finite set that can be described:** for each statement χ, if finitely many generators (all in one given point) satisfy χ, some point has entry 1 exactly there.
- **Induction:** if some generator that occurs in x satisfies χ, there is a greatest one.

Each is readable on its own and neither hides the procedure. Whether they suffice, relative to a complete list for weak monadic logic of τ, is open here. There are published axiom systems for monadic logic of ω and of countable ordinals (Büchi, Siefkes; named from memory, not read). Whether finitely many instances could do was not looked at.

## 7. The same border in another notation system [read: Pakhomov, arXiv 1312.3002v1, sections 1–3 and 5, beginning of 4]

*The structures.* Words over the letters 0, …, α, up to provable equivalence in a logic of reflection principles, with an order ≺ and functions a_n = "put the letter n in front". For the letters 0, …, n the order type is ω_{n+1}, a tower of ω's; for all n together it is ε₀.

*Results there.* With a_0, a_1, a_2, the constant Λ and ≺ the first-order theory is decidable, even for all letters together (his Theorem 5). With a_1 and a_3 and ≺ it is undecidable as soon as the letter 3 is there (Theorems 1 and 2).

*So the border is a function, not an ordinal*: a_3 together with a_1 does the damage, at every height where a_3 exists.

*Is it the place where a point holds a map?* **Yes, by his proof.** One point p is cut at its letters 0 into slices. The slices carry two orders: ≺ itself, and ≺ after applying a_3. His Lemma 7, as used in the proof, makes every pair of orders on a finite set occur in this way. So one point holds a permutation, that is, a map from places to places, and the theory of two linear orders on finite sets is undecidable. On the decidable side his interpretation goes into weak monadic logic: a point is read as a finite set or sequence of smaller ordinals. That is our "a set is harmless, a map is not", in another signature and for full first-order logic instead of one alternation.

Two remarks. Our map comes from *neighbouring entries of one point*, his from *two orders on the entries of one point*. Two orders are a general form for this: a point that lists its entries in one order, while a term compares them in another. And Büchi's theorem on (ω^ξ, +) fits as well: sums alone read a point only as a finite set with multiplicities.

## 8. The idea for others

**Ask for differences, not for parts.** The entry of a point at a place need not exist in a general structure, and asking for it makes the axioms long. The difference of two entries exists as soon as the points have a common tail, and one line about exchanging makes it well defined. For any notation system in which "the part of x beyond p" is troublesome, first look for the exchange line.

Link to the summit, in two sentences. The part of a picture that speaks about order, sums and ω^x is governed by ten lines without any induction. So whatever strength a statement about patterns has, it does not come from this part.

## 9. Dead ends and what is left

- Σ₂-completeness of ∃∀: refuted by the closed terms (section 1).
- "The part of x from ω^p on" as a helping function: works, but is not needed. A complete Lean proof with it was made first; the library has the shorter list.
- Left: independence of the ten lines; section 5 in full, in particular region P, section 8 from the list; section 6; the helping functions y − x and ℓ(x) replaced by ∃-axioms (clear in principle: lines 5 and 9 with ∃).
