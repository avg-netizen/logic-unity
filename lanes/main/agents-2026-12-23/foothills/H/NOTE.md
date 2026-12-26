# Region H: sums, exponentials and marks, and what a small unit does

First climb: sections 1–8. Second climb: sections 9–13. Third climb: sections 14–18. Fourth climb: sections 19–23.

Lean: `lean/LogicUnity/CrossRepo/RoadFoothillsSums.lean`. Scripts with logs: `scratch/border.py` (1,011 tests, 0 bad), `scratch/unit.py` (389,542 pairs, 0 bad). Hand proofs have no second reader. No claim of novelty; a short search did not turn up sections 1–3.

A picture of (M, <, +) is a finite set of members with its order and the exact list of triples a + b = c. "Degree" is the first exponent in the Cantor normal form.

## 1. Below ω³ there are continuum many [Lean]

For D ⊆ ℕ let M_D consist of all ωs, all ω²n + ωa, and ω²n + ωa + 1 for a ∈ D (n ≥ 1). M_D is closed under addition. A member x is *double* for s if some x' > x in M_D has x + s = x' + s. With s + x = x this happens exactly at x = ω²n + ωa with a ∈ D. So "x, x+s and x+s+s·k are double" says that D contains a, a+t, a+t+kt.

- `sums`: for every S ⊆ ℕ there is a submonoid of the ordinals below ω³ in which the l-th of these statements holds exactly for l ∈ S. So there are continuum many picture sets, with an antichain of that size.
- `sums_range`: the same for the range of any h : ℕ → ℕ. If h is computable, so is the set D (by hand), and the statements that hold are those with number in the range. So a decidable set of ordinals of type ω², closed under addition, can have an undecidable picture set.

## 2. Below ω² nothing of the kind happens

- `copy` [Lean]: a submonoid with a nonzero finite member and a member in [ω, ω²) contains a copy of all of ω², order and sum included. So it has the same pictures as ω².
- [hand] The others below ω² have members ωn + r (n ≥ 1) only, besides 0. If R_n is the set of the r for n, then R_n ⊆ R_{n+m} when level m is not empty, and the picture set depends only on w = sup |R_n| ∈ {1, …, ω}. The same holds for every submonoid all of whose nonzero members have one degree.

So below ω² the picture sets form a chain of type ω + 2: {0}, then w = 1, 2, …, ω, then ω² itself.

## 3. The unit theorem [Lean for the two maps, see section 9; computed; hand proof read once by the main thread]

**Let M be a set of ordinals closed under addition, with a nonzero finite member, and let k be the number of degrees of members (ω if infinite). Then M has exactly the pictures of ω^k.** So these picture sets form a chain, and each is decidable (Presburger arithmetic with k-tuples).

*M has the pictures of ω^k.* Choose a member t_i of the i-th degree. The map Σ ω^i n_i ↦ Σ t_i n_i, highest term first, keeps order and sum, since a term absorbs everything of smaller degree to its left.

*ω^k has the pictures of M.* Let F be a finite set of members, D the set of their degrees together with 0, and N larger than twice all coefficients in F. For x ∈ F and d ∈ D let the new coefficient at d be the sum of N^{r(h)} x_h over the exponents h that occur in F from d up to, not including, the next member of D, where r(h) numbers these exponents from 0. This keeps the order (base N). For y ∈ F the degree is some d ∈ D; then x + y has the coefficients of x above d, those of y below, and x_d + y_d at d, and y has nothing in the rest of the block of d. So sums are kept, and N is large enough for exactness. Exponents that no member has as its degree disappear into the visible exponent below them. ∎

Where the unit is used: every exponent needs a visible one at or below it. The proof works in the same way if all members are multiples of ω^δ from the left, δ the least degree. The sets M_D fail exactly there: the 1 at the end is smaller than every nonzero member, so nothing in M_D measures it, but it can be seen, because s swallows it.

What is left: no unit and at least two degrees. Section 1 shows that this can be wild with degrees 1 and 2.

## 4. With differences the sum is forced

`place_add` [Lean]: let p be a two-place operation on a well-order such that, for each a, the map x ↦ p(a, x) is strictly increasing and runs exactly through the points from a on. Then the place of p(a, x) is the ordinal sum of the places. Associativity is not assumed. Hence a set of ordinals closed under sums and left differences (y with x + y = z) is a copy of some ω^ξ, or {0}.

For ω^ξ itself: a finite picture uses finitely many exponents, and moving them down keeps everything; so ω^ξ has the pictures of ω^min(ξ, ω).

## 5. Sums that are not sums of ordinals [hand]

- *Commutative, strictly increasing, 0 least, not trivial:* one picture set, that of (ℕ, +). The structure sits in an ordered abelian group; each finite picture there goes to the integers with all signs kept (Gurevich–Kokorin); and the multiples of one element are a copy of ℕ.
- *One named point destroys this.* Take {i + jθ} with i, j ∈ ℕ, 1 named, and θ irrational, 1 < θ < 2. The only element strictly between 1 and 2 is θ. So "some b with 1 < b < 2 has p < qb and q'b < p'" says p/q < θ < p'/q'. Different θ give incomparable picture sets.
- *Not commutative, strict on both sides:* take ℤ[λ, 1/λ] with a further generator b that multiplies by λ, 2 < λ < 3, and in it the monoid generated by two positive elements a and b. It is well-ordered (Higman). For p'/q' and p/q in (2, 3), "x^q y < y x^p and y x^p' < x^q' y for some x, y" holds exactly if p'/q' < λ < p/q: the degree of x in b must be 0, y then multiplies by a power λ^i with i ≥ 0, and only i = 1 falls between 2 and 3. Continuum many again.

## 6. The rest of the table [hand]

- *Neighbours alone.* A well-order of type ωβ + n shows all runs if β ≥ 1; otherwise only those that fit into n.
- *Map and colour.* ω with x ↦ x+1 and a colour: a picture reads factors of the colour word. Words built from 1 0^n 1 with n ∈ S (n ≥ 1) show the factor 1 0^n 1 exactly for n ∈ S. Neighbours and colour: the same.
- *Map and neighbours.* On ω the number of points between f(x) and f(x+1) is free for each x, and k consecutive points between them can be said. This also kills outpost 8 of region F: pictures with one alternation can say "neighbours".
- *Weakly increasing map.* An orbit y_0 < y_1 < …, and for i ∈ D one more point z_i between y_i and y_{i+1} with f(z_i) = y_{i+1}. Two forks at distance n occur exactly if n is a difference of D.
- *Equivalence relation.* Chains of n classes, each crossing only its neighbours, inner classes with two points and end classes with three, are an antichain; sums of them show no others.
- *Marks.* Let I be a cofinal set of points without a last one, such that for a < x < y with x, y ∈ I the value f(a) lies to x as it lies to y (below, equal, above), for each of the strictly increasing one-place maps f. Then f(a) < x for all a < x: if f(a) ≥ x, then f(a) ≥ y for every later y ∈ I, and I has no last point. So the marks cut the structure into closed pieces. The picture set of a sum of pieces depends only on the finite words of picture sets that embed into the sequence of the pieces. If the pieces come from a countable class that is better-quasi-ordered, so do the sums (Higman, Nash-Williams). With one map the marks are therefore harmless.
- *Laws.* Let G be the group of Bludov and Glass with generators a_i. Take maps A_i, A_i', Z with the laws A_iA_i' = A_i'A_i = Z², Z commuting with all, and each relator, written with A_i and A_i', equal to the power of Z of the same length. In every structure with these laws a word w that is 1 in G acts as Z^{|w|} (pass to the limit along Z, where all maps are invertible). If w ≠ 1, then G × ℤ, ordered by ℤ first, with a_iz, a_i⁻¹z and z acting from the left, contains a well-ordered orbit in which w(p) ≠ Z^{|w|}(p). So no program decides which finite pictures occur on well-orders under this finite list of laws.

## 7. The idea for others

Ask of a core or a pattern with sums: *does it contain a member as small as the smallest piece that occurs in its members?* If yes, only the number of degrees matters, and there are countably many kinds. If no, sums can hide and show the small piece, and every set of numbers can be written into the structure. Closing under left differences always gives the unit and even forces the structure.

How this looks at the summit, in short: ONE MEASURE and RECOVER work with finite sets closed under sums; there it is customary to close under the parts of normal forms, and this section says what that habit buys. It says nothing on moving maps.

## 8. Dead ends

- Outpost 8 of F (one alternation): wild at once (section 6).
- "The number of residue classes below ω² matters": false, a finite picture cannot say that two members are in different classes (section 2).
- "Hidden exponents between two degrees matter": false for the same reason (section 3).

# Second climb

Lean: `RoadFoothillsTerms.lean`, `RoadFoothillsExp.lean`, `RoadFoothillsMarks.lean` in `lean/LogicUnity/CrossRepo/`. Script: `scratch/expo.py` (728,318 tests, 0 bad).

## 9. The unit theorem in Lean

`T A` writes A(e) for ω^e in every normal form. It keeps order if A(a)·(n+1) ≤ A(e) for a < e and all allowed coefficients n (`T_lt`), and sums if A of the degree of the second summand swallows the smaller A(a) (`T_add`). Both directions of section 3 are cases:

- `unit_up`: nonzero members t_0, …, t_{k-1} of increasing degree give a copy of ω^k inside the set.
- `unit_down`: every finite set F of ordinals has a map into ω^k that keeps order and the exact relation x + y = z; k is the number of degrees of nonzero members of F, with 0 always counted.

With a nonzero finite member, 0 is a degree of the set, so the two fit together. The decidability of the pictures of ω^k stays by hand.

## 10. Closed under sums and x ↦ ω^x

Let M be nonempty and closed under both. Pictures now contain the exact graph of x ↦ ω^x. Let k be the number of epsilon numbers in M (ω if infinite).

**M always contains a copy of all nonzero ordinals below ε₀** (`self_copy`, Lean). Choose g ∈ M with g < ω^g, and write g for the exponent 0 at every depth. So no unit is needed here: the operation makes its own.

**Theorem [hand, the map tested].** If M has no epsilon number, or has a member below its first epsilon number, then M has the pictures of ε_k, or of ε_k without 0, according to whether 0 ∈ M. (Here ε_k is the k-th epsilon number, from ε₀ on, and the sup of all ε_n for k = ω.) So there are countably many picture sets, two chains.

*From ε_k into M.* As in `self_copy`, with g below the first epsilon number v_0 of M: if g₀ < v_0 is a member, take ω^{g₀}·2, and if 0 ∈ M take g = 0, which keeps 0 and 1 in place. Send ε_i to the i-th epsilon number v_i of M. Terms over ε_0, …, ε_{i-1} and g stay below v_i.

*From M into ε_k.* Let F ⊆ M be finite and W the set of F and all exponents in normal forms, at every depth, down to epsilon numbers. Define ν on W from below. An epsilon number in F goes to the next ε_j. An epsilon number that is not in F goes to 1 + the largest value so far (0 if there is none). All others go to Σ ω^{ν(e)} c_e. The value of a hidden epsilon number is no epsilon number, but this is not seen: it occurs only as an exponent, and ω^{ν} is above ν. ν is strictly increasing on W, by comparison of normal forms, and `T_lt`, `T_add` with A(e) = ω^{ν(e)} give order and sums; exactness of the graph follows since ν(ω^x) = ω^{ν(x)} for x ∈ W. ∎

**What occurs is decidable [hand].** Let F be a finite set in ε_k, n = |F|. As in section 3, exponents that are no degree of a member can be merged: at most one between two consecutive degrees, with coefficients ≤ n. So at most 2n + 1 exponents are left. Guess the order of W = F ∪ {exponents}, which exponent is 0, which members are epsilon numbers (at most k), and the shape of each normal form. What remains to be chosen are the coefficients. Conditions: order, sums and non-sums in F, each a finite combination of linear conditions over ℕ; and room: if m exponents that are not members lie between consecutive members a < b, then b ≥ a + m + 1. If a and b differ first at an exponent > 0, there is always room; if they differ at 0, this is a linear condition. (Below the first member: the same with the condition b ≥ m.) Every solution is realised from below, with a+1, …, a+m for the hidden exponents. Presburger arithmetic decides whether there is one. ∎

**The wild case is exactly the missing one: all members from an epsilon number on, that number included.** `wild` [Lean]: take all ε₀·q with q ≠ 0, and ε₀·(ωp + a) + 1 with p ≠ 0 and a ∈ D, below ε₁. This is closed under sums and under x ↦ ω^x. ε₀ is singled out by ω^s = s, it swallows the last 1, and no member is as small as 1. So "x and x + s·n are both double for s" says that n is a difference of two members of D. Every set of numbers can be written into such sets: continuum many, an antichain. `wild_range` [Lean]: the same for the range of any h, so with D decidable the pictures can be undecidable.

So the counterpart of the unit is: *a member below the first fixed point.* 0 is enough. (Not every set in the missing case is wild; which ones are was not looked at.)

## 11. Marks, that is, points that look the same from all smaller points, with sums

A set I of members of M is a set of marks if for x < y in I and members a, b < x the sum a + b lies to x as it lies to y.

- **In ω^ξ marks are harmless [hand].** If x ≠ 0 is a mark, not the last one, then x = ω^e: otherwise x = a + b with a, b < x, and the same sum would be y. Conversely any set {ω^e : e ∈ J} is a set of marks. The pictures of (ω^ξ, <, +, I) depend only on the finite words that occur in the line ξ coloured by J, since an increasing map of finitely many exponents that keeps the colour extends to their sums. So there are countably many picture sets, wqo (Higman, Nash-Williams). By section 4 the same holds for every set closed under left differences.
- **With a unit only they are not** (`marks`, `below`, Lean). For q_1, q_2, … ≥ 2 let M_q contain 0 and all ordinals below ω^ω whose leading coefficient, at degree i ≥ 1, is a sum of copies of q_i and q_i + 1; finite ordinals are free. Mark the least member y_i = ω^i q_i of each degree. A mark swallows every smaller member, so all marks look the same from below. But "some z between a mark y and y + y has z·p = y·(p+1)" holds exactly if p ≥ 2 is one of the q_i. So there are continuum many picture sets with marks, an antichain, while without the marks all of these with infinitely many degrees have the pictures of ω^ω, by the unit theorem.
- **One mark is enough to destroy wqo:** with one degree i = 1 and q_1 = 2, 3, 4, … this gives an infinite antichain. One mark can even give continuum many picture sets in a set with a unit: section 16. (An earlier sketch pointed to "countably many"; it was wrong.)

The reason: without marks the unit theorem may replace a member by a multiple. A mark is a second unit, fixed from above and not from below, and multiples of it are no longer free. What saves the case of ω^ξ is that the mark is the least ordinal of its degree and all others of that degree are measured by it.

## 12. The idea for others, second version

There are three levels for a set with operations.
1. *It contains something as small as the smallest hidden piece* (for sums: a finite member; for x ↦ ω^x: a member below the first fixed point). Then finite pictures are few and decidable.
2. *Something is singled out and not scalable* (a named point, a mark, a fixed point). Then level 1 is no longer enough: what is singled out needs its own small unit below it, and must itself measure what lies above it in the same degree.
3. *Closed under left differences.* Then the structure is forced and marks do no harm.

General languages only; nothing here was tried on the cores of the summits.

## 13. Dead ends and what is left

- "A set closed under sums and x ↦ ω^x needs 1 or some unit": false (`self_copy`).
- Left after the second climb: finitely many marks with a unit (now section 16); several operations at once (now section 14); the missing case of section 10.

# Third climb

Lean: `RoadFoothillsVeb.lean`, `RoadFoothillsOneMark.lean`. Script: `scratch/veb.py` (three functions, 1,199,107 tests, 0 bad).

φ_0(x) = ω^x, φ_1(x) = ε_x, and φ_a lists the common fixed points of all φ_b with b < a.

## 14. Sums and φ_0, …, φ_{n-1}: tame

**The shift** (`S_lt`, `S_add`, `S_veblen`, Lean). Let g < ω^g. Writing g for the argument 0 at every depth is a map of all nonzero ordinals into the ordinals that keeps order, sums and *every* function φ_a at once, fixed points included. So (`shift`) every nonempty set closed under sums and the φ_a with a < m, m ≥ 1, contains a copy of all nonzero ordinals below φ_m(0). The answer to "does it contain its own copy of the least one" is yes, without any further hypothesis, for every m, infinite m included.

**Theorem [hand, the map tested].** Let M be nonempty and closed under sums and φ_0, …, φ_{n-1}, n ≥ 1. Call the common fixed points of these functions, that is, the values of φ_n, atoms. Let k be the number of atoms in M (ω if infinite). If M has no atom, or a member below its first atom, then M has the pictures of φ_n(k), with or without 0 according to whether 0 ∈ M. The pictures contain the exact graphs of all n functions. So there are two chains of picture sets.

*From φ_n(k) into M:* the shift with g below the first atom of M, or g = 0 if 0 ∈ M; the i-th atom goes to the i-th atom of M.

*From M into φ_n(k):* let F ⊆ M be finite and W the set of F and all arguments in the normal forms, at every depth. Here every ordinal is a sum of terms φ_a(b) with b < φ_a(b), a < n, and of atoms. Define ν on W from below. An atom in F goes to the next atom. An atom outside F goes to 1 + the largest value so far (0 if there is none). A sum goes to the sum of the terms φ_a(ν(b)), and of φ_{n-1}(ν(w)) for an atom w among its summands. Comparison of φ_a(b) and φ_c(d) uses only the order of b, d and the two values (a = c: b < d; a < c: b < φ_c(d)), so ν is strictly increasing. An atom w as a summand goes to a value of the highest function, so it is still fixed by all lower ones; that it is no longer fixed by φ_{n-1} is not seen, since w ∉ F. Exactness as in section 10. ∎

*Decidable [hand]:* as in section 10. After merging, at most 2|F| + 1 summand values are left, each φ_a(b) with b a member or a hidden argument. The order of all of these, the levels a, and the coefficients at the summand 1 decide everything. A hidden argument can be put at a + 1, …, a + m above the largest member or summand value below it. There is always room unless the next one is a member that differs from a first at the summand 1; that is a linear condition.

So "a member below the first fixed point of each function" may be replaced by the weaker "a member below the first *common* fixed point".

If the first member is an atom, the example of section 10 works with φ_n(0) in place of ε₀, so this case can be wild.

## 15. Which lists of functions: nothing may be left out

**`wild` [Lean].** Let c ≥ 1 be a level that is not in the list L, let a ∈ L be the next level above c, and let all levels below c be in L. For D ⊆ ℕ close 0 and the points φ_c(φ_a(d) + 1), d ∈ D, under sums and the functions of L. Then "some x between φ_a(d) and φ_a(d+1) is fixed by all φ_b, b < c" holds exactly for d ∈ D. The numbers d can be named, since 0 is a member. So there are continuum many picture sets, an antichain.

Smallest case: **ω^x and φ_2, without ε_x.** The set contains 0, all functions are normal, all values are indecomposable, and still every set of numbers can be written in.

If φ_0 itself is missing [hand]: let a be the least level of L, close 0, 1 and the points ω^{φ_a(d)+1}, d ∈ D, and ask for x between φ_a(d) and φ_a(d+1) with φ_a(d) + x = x.

**So for a finite list L of levels: the closed sets that contain 0 and 1 have only countably many picture sets if and only if L is empty or L = {0, …, n-1}.** (Empty: the unit theorem.)

*General lists of normal functions.* The proof in section 14 needs three things of f_0, …, f_{n-1}: values are indecomposable for sums; f_j has its values among the common fixed points of the earlier ones; and nothing is left out, that is, an indecomposable ordinal that is not a common fixed point of all is a value f_j(b) with b below it. These three force f_j = φ_j: the values of f_0 must be all indecomposables, those of f_{j+1} all common fixed points of f_0, …, f_j, and a normal function is given by its values. So the theorem is about the Veblen functions and nothing else; other lists need another proof or fail.

*A failure of another kind [hand]:* **ω^x and x ↦ ω·x.** On exponents the second function adds 1 from the left, so it hides a constant. Let M consist of the ordinals 0 < x < ε₀ with even finite part, and of those with odd finite part, not finite, whose least positive exponent is a natural number i ∈ D. M is closed under sums, ω^x and ω·x, and 2 is a member, below all fixed points. 2 is the only s with ω·s < ω^s < ω·ω·s; from it all ω^i, i ≥ 2, are named; and "some z with ω^i < z < ω^i + 2" holds exactly for i ∈ D. Continuum many. With 0 or 1 in the set this cannot happen, for then all ordinals below ε₀ are members. So the small member must also measure the constants inside the functions.

## 16. One mark is enough to be wild, in spite of a unit

**`one_mark`, `below` [Lean].** For D ⊆ {1, 2, …} let M consist of all finite ordinals, all ωa + r with a, r ≥ 1, and all ω²n + ωa + r with n ≥ 1 and (r ≥ 1 or a ∈ D). M is closed under addition and contains 1. The mark is y = ω + 1, the least infinite member; it swallows all smaller members. Say that x is small if x < u + y and x + y = u + y + y for some member u. For y + x = x this means x = ω²n + ωa with a ∈ D. Then "x and z are small and z + y = x + y·(j+1)" says that j is a difference of D. So one mark gives continuum many picture sets, an antichain, while without the mark all these sets have the pictures of ω³.

Why: y has a last piece 1 that is as small as the unit. Members without that piece are smaller than they should be, and y, being fixed, measures where they are.

**Below ω² this cannot happen [hand].** A subset of ω² closed under addition with a nonzero finite member is finitely generated: the tails of the members with leading coefficient c form a finitely generated set over the finite members, they grow when a fixed leading coefficient is added, and such growing sequences stop. So there are only countably many such sets, with any finite number of named points. The border is again between ω² and ω³.

## 17. The idea for others, third version

Three questions, sharper.
1. *Smallest piece:* is there a member as small as the smallest hidden piece, constants inside the operations included?
2. *Nothing left out:* is every ordinal below the first common fixed point either a sum of smaller ones or a value of an operation at a smaller one? A skipped level can be used to write, and 0 does not help against that.
3. *Nothing singled out:* every named or marked point is a ruler that cannot be stretched. One is enough to read positions, unit or not. Closure under left differences makes marks harmless.

## 18. Dead ends and what is left

- "One mark leaves only countably many": false (section 16).
- "A member below the first fixed point of each function is enough for any two normal functions": false, for two reasons (section 15).
- Left: marks together with φ_0, …, φ_{n-1} and 0, where closure under the parts of normal forms holds below the first atom and marks could be harmless; functions with two arguments that are not named level by level; infinite lists of levels with a gap at a limit.

# Fourth climb

Lean: `RoadFoothillsParts.lean`, `RoadFoothillsTwoPlace.lean`. Script: `scratch/twoplace.py` (4,189,698 tests, 0 bad).

## 19. Closed under the operations and their parts: any marks are harmless

Operations: sums and φ_0, …, φ_{n-1}, n ≥ 1. *Parts:* if x ∈ M is a sum in normal form, its summands and its remainders are members; if φ_a(b) ∈ M with a < n and b < φ_a(b), then b ∈ M. Such a set contains 0. Atoms are the common fixed points of the φ_a, a < n.

A member x is a *mark point* if no operation on members below x leads to x or above it. This is what "looks the same from all smaller points" gives: if x < z are marks and all values a + b, φ_a(b) with a, b < x lie to x as they lie to z, then no such value is x itself, and that is all that is used below. (For the last of several marks nothing follows; see the end of this section.)

- `mark_fixed` [Lean]: in a set closed under parts, every nonzero member that is no value of an operation at smaller members is an atom.
- `extend` [Lean]: let M be closed under parts, and let h send the atoms of M increasingly to atoms. Then h extends to a map of M that keeps 0, order, sums and the functions φ_a. The values lie in every set that contains 0 and the new atoms and is closed under the operations. Atoms, and only they, go to atoms.

**Theorem [hand, from these two and section 14].** Let M be nonempty and closed under the operations and parts, and I any set of mark points of M. Colour the atoms of M by I. Then the pictures of (M, <, +, φ_0, …, φ_{n-1}, I) depend only on whether 0 ∈ I and on the set of finite coloured words that occur in the line of the atoms of M; and one picture set contains another exactly if the set of words does. So there are countably many picture sets, they are well-quasi-ordered, and each is decidable.

*Proof.* Marks other than 0 are atoms. A finite F ⊆ M lies in the closure of finitely many atoms, and this closure is closed under parts. If M' shows the coloured word of the atoms in F, then `extend`, after the map ν of section 14 has removed the atoms that are only parts of members of F, puts F into M' with marks kept. In the other direction an atom is seen: φ_{n-1}(x) = x. Sets of words over two letters closed under subwords are countable in number and well-quasi-ordered (Higman, Nash-Williams), and each is given by finitely many forbidden words. Decidability as in section 14, with coloured atoms. ∎

The same holds with any finite number of mark sets.

**What the hypotheses do**
- *The functions have to be asked for, not only the sums.* In ε₀ with sums and ω^x the points ω^n, n ∈ J, look the same from below for sums. With 0 in the set each number n is named, so J can be read off: continuum many picture sets. One such mark, ω^n for n = 1, 2, …, already gives an infinite antichain.
- *The parts are needed.* `wild_mark` [Lean]: all ordinals ε₀q + r, r < ε₀, with q = 0, or r ≠ 0, or q a limit, or q = ωp + a with p ≠ 0 and a ∈ D. This set contains 0 and is closed under sums and ω^x. The mark is ε₀ + 1, the least member from ε₀ on. No operation on smaller members reaches it (`below`), so it looks like a fixed point. But ε₀ is missing, and with the one mark the differences of D can be read: continuum many picture sets, an antichain. So asking for the functions does not replace the parts.
- *The last of several marks* may be any later member if one only asks that values lie to x as to later marks. Then it is a named point: the marks ε₀, ε₀ + j for j = 1, 2, … give an infinite antichain, but finitely many named points in a set closed under parts give only countably many picture sets, since a named point is a term over finitely many atoms, and what is left are the words between these atoms.

## 20. The two-place function: the shift survives, with no condition at all

`shift` in `RoadFoothillsTwoPlace` [Lean]: every nonempty set closed under sums and (a, x) ↦ φ_a(x) contains a copy of all nonzero ordinals below Γ₀, with order, sums and the graph. Write any member g for 0 at every place, levels included. For the φ_a with fixed levels g had to satisfy g < ω^g. Here every g will do, since g < φ_g(g).

## 21. Which small members are needed: none

**Theorem [hand, the map tested].** Let M be nonempty and closed under sums and (a, x) ↦ φ_a(x). Let k be the number of strongly critical numbers Γ in M, *the least member of M not counted*. Then M has the pictures of Γ_k (k-th from Γ₀ on, the sup for k = ω), with or without 0 according to whether 0 ∈ M. So there are two chains of picture sets, and each is decidable.

*From Γ_k into M:* the shift with g the least member, or 0 if 0 ∈ M, and Γ_i sent to the i-th strongly critical member of M other than the least one. Terms over g stay below them.

*From M into Γ_k:* as in section 14, with levels among the parts. A strongly critical number that is not in F, or is the least member of F, goes to φ_T(0), where T is 1 + the largest value so far (1 if there is none). It is larger than all values before it and fixed by all levels before it, but it is not strongly critical. For the least member of F this cannot be seen: it would take a member a below it, or 0, to say φ_a(x) = x or φ_x(0) = x. Decidability as in section 14; the hidden levels are treated like the hidden arguments. ∎

(If the least member of M is not in F, the map still works, with one Γ less.)

*Compare section 10.* With ω^x alone, a set of ordinals from ε₀ on can be wild, since ω^s = s singles out ε₀. There the level 0 is a constant that is not a member. Here all constants are arguments, and nothing singles out the least member. So the wild case of sections 10 and 14 comes from the constants in the names of the functions.

## 22. The idea for others, last version

A set with operations has few and decidable finite pictures, and stays so with marks, if
1. nothing is left out: every ordinal below the first common fixed point is a sum of smaller ones or a value at a smaller one;
2. it is closed under parts;
3. marks are asked to look like common fixed points for *all* operations, not only for sums.

Then what is marked is a common fixed point, and only the order of the marked and unmarked fixed points counts. Without marks, 2 can be replaced by one small member below the first common fixed point, and for the two-place function by nothing. With a mark, 2 cannot be dropped, even if 0 is a member and 3 holds.

## 23. What is left

The questions with which the region began are answered for order, colours, one map, sums, and the Veblen functions. What is left, in order of worth:
1. *Pictures with one alternation in the tame cases.* "No member lies between x and y" was the end for one map (section 6). For sets closed under parts it is not clear: neighbours are x and x + 1 there, which is a sum. This would be a new climb, not a completion.
2. *Operations that are not continuous or not increasing,* such as collapsing functions given only by order conditions. The condition "nothing left out" makes sense there, but nothing was tried.
3. Infinite lists of levels with a gap at a limit; the wild sets that remain when neither parts nor a small member are there. More cases of something known.
