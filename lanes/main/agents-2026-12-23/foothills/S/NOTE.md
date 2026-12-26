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

Besides 0, + and ω^x two helping functions are used: y − x (the rest of y after x) and ℓ(x) (the leading exponent). **A linear order with eight axioms:**

| | |
|---|---|
| 0 | < is a linear order |
| 1 | (x + y) + z = x + (y + z) |
| 2 | y < z → x + y < x + z |
| 3 | x ≤ y → x + (y − x) = y |
| 4 | x < y → ω^x < ω^y |
| 5 | x < ω^y → x + ω^y = ω^y |
| 6 | x < ω^x |
| 7 | 0 < x → ω^ℓ(x) ≤ x < ω^(ℓ(x) + 1), where 1 = ω^0 |
| 8 | x, y < ω^(p + 1) → x + y + ω^p = y + x + ω^p |

Line 8 is the only one that is not on the first page of every textbook: *points of the same size may be exchanged, up to smaller parts.* There is no induction and no well-foundedness in the list. For ordinals with fixed points of ω^x, line 6 becomes **6'**: x ≤ ω^x and 0 < ω^0.

`soundAt`: the ordinals below ε_o satisfy the list with 6'. `sound`: those below ε₀ satisfy the list with 6.

*How it became short.* The first list had 15 lines and a third helping function, "the part of x from ω^p on". The first climb ended with ten lines. Two of them follow as well, and this was not expected: **0 ≤ x and x + 0 = x** (`Base.zero_le'`, `Base.add_zero'`; also 0 + x = x, `Base.zero_add'`). The list says nothing about 0 except in line 7 and through the unit ω^0; that is enough to make 0 least and neutral. The proof goes through line 8.

### Independence [hand; each structure tested by computer on random points, `scratch/independent.py`]

Each line, linearity included, fails in a structure where all others hold. So none can be left out. Most of the structures are normal forms Σ ω^x·c + d, where the last part d runs through a set D in place of the natural numbers.

| Fails | Structure |
|---|---|
| 0 | pairs (ordinal, integer), the integer not seen by the order; sums as with a last part that the next summand swallows; ω^(x,b) = (ω^x, b) |
| 1 | D = nonnegative part of ℚ × ℤ; for x ≥ ω and y in D take x + σ(y), where σ keeps the order and not the sums |
| 2 | D = ℕ and one copy ∞ + ℤ, with ∞ + ∞ = ∞ |
| 3 | D = {a·∞ + b : a, b natural numbers}: no difference between ∞ and 1 |
| 4 | the ordinals below ε₀ with ω^n replaced by ω^(n−1) for finite n ≥ 2 |
| 5 | the natural numbers with x + 1 for ω^x |
| 6 | ordinals with a fixed point |
| 7 | the ordinals below ε₀ with the exponent ω left out: ω^(ω+n) replaced by ω^(ω+n+1) |
| 8 | D = nonnegative part of the Heisenberg group, ordered with the centre last |

For 6': without 0 < ω^0 the structure {0} is possible; without x ≤ ω^x take ordinals over a set of fixed points ordered like ℤ, and let ω^x be followed by the shift [both hand].

"Independent" is about this list with its two helping functions. Another list could still be shorter.

## 3. The list is complete [Lean: `RoadFoothillsComplete`]

**Theorem** (`complete_iff`). A statement ∀x̄ φ with φ without quantifiers in 0, +, ω^x, =, < is true below ε₀ if and only if it holds in every structure that satisfies the list.

By the completeness theorem of first-order logic this means: if and only if it is provable from the list. (This last step is not in Lean; the Lean statement speaks about all structures.)

**Theorem** (`complete_exists`). If ∃x̄∀ȳ φ is true below ε₀, there are closed terms t̄ such that ∀ȳ φ(t̄, ȳ) holds in every structure with the list. So the list proves exactly the true ∃∀-statements, and each proof begins with an example. With section 1 this is as far as any list can go in this order of blocks. It is the situation of Robinson's Q for the numbers, one block higher.

**Theorem** (`complete_at_iff`, with fixed points). For every ordinal o the universal statements that are true below ε_o are exactly those that hold in every structure with the list (6' for 6) and at most o fixed points g = ω^g. The added condition says nothing for infinite o. So all ε_o with o ≥ ω have the same true universal statements, and they are given by one finite list.

*Decidability without a procedure.* A universal statement about ε₀ is either proved by the list or refuted by closed terms. Both can be searched for. So the decidability of ∃-statements (region H, section 10) follows from the list alone.

## 4. Why it works

Let N be any structure with the list and F a finite set of its points. `picture`: F has an exact copy (order, sums, ω^x) among the ordinals, and its fixed points may be sent to any increasing places. This gives the theorems. Three steps.

1. **One place.** (`RoadFoothillsEntries`, `D p`.) The points d < ω^(p+1), taken up to parts below ω^p, are the possible entries at p. By line 8 they form a commutative monoid with cancellation; it is ordered, has differences and a least positive element. It may be very long, and N may have infinite descending sequences.
2. **No point has "its entry at p", but two points have a difference of entries.** (`Df`, `Df.trans`, `Df_self`.) Two points are compared at p if they have a common tail t ≥ ω^(p+1), up to parts below ω^(p+1). Differences add up and going in a circle gives 0; that is where line 8 is used a second time. Among finitely many comparable points one is lowest and gets 0. A power ω^q with q > p is automatically lowest (`power_low`), as it must be.
3. **From one place to numbers, and up.** (`RoadFoothillsSimplicial.approx`.) Finitely many elements of such a monoid can be sent to natural numbers with order and sums kept and the unit sent to 1. The proof is a Euclidean algorithm on relations. Then ν(x) = Σ ω^ν(p)·n_x(p), over finitely many visible places p, from below. A place that is seen only as an exponent gets the next free value; at place 0 the numbers n_x(0) must leave room for it (`room`).

With fixed points a hidden one can sit directly below a point of F. Then the leading exponent and the first difference after it must be added to the visible places; one round is enough.

The proof does not use the case of one quantifier over points (region P, section 17), so nothing of region P went into Lean.

## 5. Quantifiers over fixed points [Lean: `RoadFoothillsGenerators`]

Statements: "there are points x̄ with Ψ", where all quantifiers of Ψ, ∀ and ∃ in any order and number, run through fixed points g = ω^g, and the basic parts compare plain terms. Order type ω for the fixed points, so the ordinals below ε_ω.

**The list** `Omega`: the list with 6', and four axioms for the fixed points.
- There is a first one.
- Every one has a next one: a larger one, and
- nothing lies between.
- Every one but the first is the next one of another.

**Theorem** (`complete_gen_iff`). Such a statement is true below ε_ω if and only if it holds in every structure with this finite list. The examples for x̄ are plain terms in the first few fixed points (`complete_gen`).

*Proof, three steps.*
1. **Fixed points are indiscernible** (`canonical`, `agree`). Whether t ≤ t' holds for plain terms t, t' in fixed points depends only on the order of these fixed points, and in the same way in all structures with the list. This follows from `picture`, which allows any increasing choice for the fixed points.
2. **Points are terms** (`exists_term`). Every ordinal below ε_ω is a plain term in finitely many fixed points. So after the choice of x̄ the whole statement speaks about fixed points only, and by step 1 only about their order.
3. **The order of ω** (`move`, `game`). Two orders with the four axioms cannot be told apart by finitely many quantifiers: the usual game, in which distances count up to 2^k.

**The gap of the first climb is gone, not filled.** I had expected that the bound of region P, section 8 ("fixed points see only boundedly much of a point") must be derived from the list. It is not needed: a true statement has examples below ε_ω, and these are terms, however long. The bound is needed for a decision procedure, where x̄ is not given. The function "greatest generator ≤ x" is not needed either.

*Other order types* [hand]. Steps 1 and 2 hold for every τ. In step 3 take all first-order axioms of the order type τ in place of the four; for elementarily equivalent orders and every k, finitely many named points on one side have counterparts on the other that k quantifiers cannot tell apart; this gives the same theorem below ε_τ. The list is finite if the first-order theory of τ has a finite list.

*More functions* φ_0, …, φ_{n−1} [sketch, as before]. Replace 6 by: x ≤ φ_a(x), 0 < φ_0(0); φ_a strictly increasing; φ_a(φ_b(x)) = φ_b(x) for a < b; and a helping function that writes each fixed point of φ_a as φ_{a+1}(d), for a + 1 < n. Then the counterpart of `picture` is to be proved; the rest goes as above.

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

## 8. Two orders in one point: a general statement

Let M be a structure and D(x, p), L₁(x, y, p), L₂(x, y, p) first-order formulas; p may be a tuple. **M holds two independent orders** if for every n and every permutation π of {1, …, n} there is a p such that the points x with D(x, p) are n in number, L₁ and L₂ are linear orders on them, and π leads from the one to the other.

**Fact** [known; used in this form by Pakhomov, with a theorem of Lavrov, 1963, on two linear orders on finite sets, cited there and not read]. If M holds two independent orders, the full first-order theory of M is undecidable.

*Instances.*
- **Pakhomov.** D: x is a slice of p. L₁: x ≺ y. L₂: a_3(x) ≺ a_3(y).
- **Sums and ω^x on ordinals** [hand]. D: ω^x is a summand in the normal form of p. L₁: x < y. L₂: the finite part of x is smaller than that of y, that is, x = a + k and y = b + l with k < l < ω and a, b zero or limits. The permutation π is held by the sum of all ω^(ω·i + π(i)). The rows of `mul_iff_two` are points of this kind: their entries are ω·i + n·i, the place in the infinite part and the value in the finite part.

Here L₂ cannot be a comparison of values of one term, as in Pakhomov's case: every term about ordinals is weakly increasing in each variable, so t(x) < t(y) implies x < y. The second order needs a formula that takes x apart.

*What the fact does not give.* `mul_iff_two` is stronger: one alternation. It uses more than two orders, namely that the neighbour of an entry can be named: the entry before y is ω + y + n. So the finer condition is: **a point holds a map, and one step of the map is the value of a term.** Then the rule for the whole map is one block of ∀.

*Converse.* False for all structures: an order with one colour can be undecidable for other reasons. A fair question: for notation systems whose points are finite sums or words over smaller points, with finitely many monotone or prefixing functions, is the first-order theory decidable if M does not hold two independent orders? In finite model theory there is such a theorem in another setting: for hereditary classes of finite ordered graphs, "does not transduce all graphs" is the same as bounded twin-width, and is the border for tractable first-order model checking (Bonnet and others, Twin-width IV, arXiv 2102.03117; Simon and Toruńczyk, arXiv 2102.06881; seen in search results only).

## 9. Is it in print? [search of 26 December 2026, eleven queries in general words]

**Not found:** a list of axioms, complete for universal or ∃∀-statements, for ordinals with sums and ω^x; a statement on the complexity of one alternation there. This is a short search, not a proof of absence.

Opened:
- **Choffrut, "Equational theory of ordinals with addition and left multiplication by ω"** (arXiv 2404.13661, Fundamenta Informaticae 194, 2025; text read through a reading tool). *The nearest result.* Equations only, functions + and x ↦ ω·x: a finite list for ω^ω (seven equations), a list with schemes for all ordinals, linear time. No order, no ω^x, no universal statements. Its equation x + y + z + x + t + y = y + x + z + x + t + y is an exchange rule and plays the part of our line 8.
- **Choffrut, "Elementary theory of ordinals with addition and left translation by ω"** (pdf, sections 1 and 2). For (ω^ω, +, x ↦ ωx): the Π₂ part is undecidable, the existential part is decidable (sketches). So **section 12 of region P is in print**, and outpost 8 of region P is answered there.
- arXiv 1805.03028 (abstract): the existential theory of successor ordinals below λ < ε₀ with multiplication is decidable.

Seen in results only: Cachat, tree automata for (ω^(ω^i), +) (cs/0610166); Manolios and Vroon, algorithms for ordinal arithmetic below ε₀ in ACL2 (computing with notations, no axioms); Doner and Tarski, extended arithmetic of ordinals (1969); reflection calculus and its equational axioms (Dashkov, Beklemishev, Fernández-Duque): a complete calculus whose closed terms are a notation system for ε₀, in another signature; Büchi and Siefkes 1983 and Siefkes 1978 on complete axiom systems for weak monadic theories (for section 6).

Of these I would read first: Doner and Tarski, because they may have axioms for sums; and the reflection calculus, because "complete calculus for a notation system" is the same kind of question.

## 10. The idea for others

**Ask for differences, not for parts.** The entry of a point at a place need not exist in a general structure, and asking for it makes the axioms long. The difference of two entries exists as soon as the points have a common tail, and one line about exchanging makes it well defined.

**A second one, from section 5: a true statement brings its examples along.** For completeness one may use that the examples are terms, of any length. A bound that is uniform in the points is needed only for a decision procedure. The two tasks should be kept apart. For any notation system in which "the part of x beyond p" is troublesome, first look for the exchange line.

Link to the summit, in two sentences. The part of a picture that speaks about order, sums and ω^x is governed by eight lines without any induction. So whatever strength a statement about patterns has, it does not come from this part.

## 11. Dead ends and what is left

- Σ₂-completeness of ∃∀: refuted by the closed terms (section 1).
- "The part of x from ω^p on" as a helping function: works, but is not needed. A complete Lean proof with it was made first; the library has the shorter list.
- "Derive the bound of region P, section 8 from the list": not needed (section 5).
- "Two orders given by two terms" as a common form of both undecidability proofs: wrong for ordinals, since all terms are weakly increasing; formulas are needed (section 8).
- Left: `picture` for φ_0, …, φ_{n−1}; section 6; the helping functions y − x and ℓ(x) replaced by ∃-axioms (clear in principle: lines 3 and 7 with ∃).
