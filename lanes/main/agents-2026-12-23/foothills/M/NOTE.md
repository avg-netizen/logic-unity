# foothills M: the smallest collapses

Lane D, Claude Opus 5.6, 26 December 2026. Map: `PROGRAMME.md`. Term systems, `Up`, `Top` and closures: `../J/NOTE.md`. No safeguard stop. No claim of novelty.

## 1. The rule

E is a *collapse* of D over X (`Col`) if E is generated from X by terms ϑ(p), p a term of D over E, with X below all ϑ(p), each argument of p below ϑ(p), and

> ϑ(p) < ϑ(q) if and only if (p < q in D, and all arguments of p are below ϑ(q)) or ϑ(p) ≤ some argument of q (`Col.lt_iff`).

This is Freund's Bachmann–Howard fixed point of X + D. **Read as a rule it is the lexicographic path order of term rewriting**, with the order of D in place of "precedence, then arguments from left to right". So for finite systems the collapse is a known object with two literatures.

## 2. When it is well-founded [Lean]

`LogicUnity/CrossRepo/RoadFoothillPath.lean`.

- **The test is monotonicity** (`up_iff_mono`, `wf_iff_mono`). A system with finitely many constructors keeps well-orders **if and only if each constructor grows in each of its arguments**. This simplifies the test with blocks in `../J/NOTE.md`: one comparison for each place, k for arity k.
- **`col_iff`** (any number of constructors). Well-founded collapses over all well-orders exist if and only if D keeps well-orders. `Top` is no longer needed. **For finite systems the finite check is monotonicity alone** (`col_iff_mono`).
- `exists_col`: the collapse exists over every well-order, if D keeps well-orders. `Col.wf`: it is well-founded.
- *Proof of `Col.wf`.* Let W be the part of E without infinite descent. It is a well-order, so D(W) is one. By induction in D(W), ϑ(p) is in W for p in D(W): something below ϑ(p) is below an argument of p, or it is ϑ(q) with q < p and arguments below ϑ(p), which are in W by induction on terms.

*In print:* that D(X) well-founded gives a well-founded collapse, for every dilator D (Freund, arXiv 1809.06774; the general statement is equivalent to Π¹₁ comprehension); path orders of finite signatures are well-founded (Dershowitz). The converse is one line.

## 3. The ceiling

- **`Col.Em.le` [Lean].** If each constructor grows in each argument, the collapse extends the embedding of trees: s is embedded in t if it is embedded in an argument of t, or if both have the same constructor and the arguments are embedded one by one.
- So the collapse of a finite system, over finitely many points, is at most the maximal order type of trees with these finitely many constructors. By Schmidt (1979) these lie below the small Veblen ordinal ϑ(Ω^ω), and a constructor with two arguments alone gives at most ε₀ [literature, quoted in arXiv 1411.4481].
- **Hence there is a ceiling for all finite systems: ϑ(Ω^ω), approached and never reached.** The supremum is known for path orders [literature: Schmidt; arXiv 0907.5527, Prop. 3.3.2]. ε₀ and Γ₀ are passed, the Bachmann–Howard ordinal is not.

To pass this ceiling one needs infinitely many constructors, and either arities without a bound or at least ϑ(Ω^ω) constructors (section 11).

## 4. The first jump [Lean]

`LogicUnity/CrossRepo/RoadFoothillEpsilon.lean`. One constructor with two arguments x < y.

- **`two_systems`.** Exactly two such systems keep well-orders: compare y first, or compare x first. The single comparison of (0, 3) with (1, 2) tells which.
- **`jump`. The collapse over two points has order type ω or ε₀, and nothing else**: ω if y comes first (`type_last`), exactly ε₀ if x comes first (`type_eq`).

*Proof for ε₀.* Write t(x, z) for ϑ of the term. Upper bound: rank t(x, z) ≤ ω^(ω^a)·(c + 1), with a, c the ranks of x, z. Lower bound: rank t(x, z) ≥ ω^(ω^a)·δ, if x has rank 1 + a and z has rank at least 1 + a + δ. For the step, t(x′, ·) with x′ < x multiplies by ω^(ω^a′), and t(x, z) lies above all repetitions of it.

So the finite datum behind the jump from ω to ε₀ is one comparison, the one in which `Top` fails.

*In print:* the bound ε₀ for a monotone function of two arguments (Schmidt, de Jongh). Not found: the dichotomy, in a few searches.

## 5. Table of sizes

Over finitely many points, at least as many as the greatest arity. "Stacked": every term of a later constructor is above all terms of the earlier ones, in the order of D.

| system | type of the collapse | grade |
|---|---|---|
| u stacked constructors of one argument, one point | ω^(ω^(u−1)) | [literature: words over u letters, Higman's order] and [hand sketch] |
| one of two arguments, greater one first | ω | [Lean] |
| one of two arguments, smaller one first | ε₀ | [Lean] |
| the last one, and above it one of one argument | φ₂(0) | [hand sketch] |
| two stacked of two arguments, smaller one first | Γ₀ | [hand sketch] |
| one of three arguments, from the smallest to the greatest | φ(1, 0, 0, 0), the Ackermann ordinal | [hand sketch] |
| one of k ≥ 3 arguments, from the smallest to the greatest | φ with a 1 and k zeros, ϑ(Ω^k) | [hand sketch]; arXiv 0907.5527 finds the path orders of arity k ≥ 3 as strong as the Veblen function of k places |

*Sketch.* t(0, ·) of the ε₀ system leads to the next multiple; its closure points are the ε-numbers. A constructor f of one argument above it lists them, f(x) = ε_x, and the first closure point of f is φ₂(0). A second constructor of two arguments gives φ_(1+x)(z), with first closure point Γ₀. With three arguments, t(0, ·, ·) is the ε₀ system, t(1, y, z) is φ_y(z), t(2, y, z) is φ(1, y, z), and so on.

**Answers.** (a) Both arity and order of comparison count; arity alone gives only the ceiling for that arity. (b) Smallest system that reaches ε₀: one constructor of two arguments. To pass ε₀ a second constructor or a third argument is needed. Γ₀ is reached by two constructors of two arguments and passed by one of three. (c) Yes: monotonicity.

## 6. One constructor with three arguments [Lean; one value by hand]

`LogicUnity/CrossRepo/RoadFoothillThree.lean`. Terms (x, y, z), x < y < z. The program `scratch/tables.py` lists all natural total orders that grow in each argument: there are exactly six, one for each order of priority, and no others. (A proof for all k is in section 8.) Collapses over three points:

| compared in the order | type | Lean |
|---|---|---|
| z first (two systems) | ω | `type_last` |
| y, x, z and y, z, x | **ε₀** | `type_mid1`, `type_mid2` |
| **x, z, y** | **Γ₀** | `type_gamma` |
| x, y, z | more than Γ₀; φ(1, 0, 0, 0) | `Smallest.gamma_lt_type`; [hand sketch] |

**So the guess of the first climb is false.** Let m be the number of arguments that are greater than all arguments compared before them. The systems y, x, z and x, z, y both have m = 2, and both have type Ω² over uncountable Ω. The collapses are ε₀ and Γ₀. **First exception: x, z, y.** The type over Ω does not decide the size of the collapse.

*Why.* In x, z, y the last comparison is between arguments y that range over everything below z. So already with the least x the terms reach from s to s + s, not only to s + 1. Closing under that gives powers of ω instead of multiples, and the next x lists fixed points: with x the point number 1 + a, the values are values of φ_a. In y, x, z and y, z, x the third argument stays below the first one compared, and this makes no difference.

*Proof of Γ₀.* Upper bound: rank t(x, y, z) ≤ φ_a(c·c + b), with a, b, c the ranks of x, y, z. Lower bound: the rank R of t(x, y, z) is closed under addition and under φ_b for all b < a; so it is itself a value of φ_a, and by induction on z a late one.

## 7. The corrected rule for k arguments [hand; k = 2 and the cases of section 6 in Lean, φ(1, 0, 0, 0) as sketch]

One constructor with k arguments, over at least k points. Let m be as above.

> * m = 1 (the greatest is compared first): ω.
> * m = 2: **ε₀ if the first argument compared is the second greatest one, Γ₀ otherwise.**
> * m ≥ 3: φ with a 1 and m zeros, that is ϑ(Ω^m).

*Sketch.* Let a be the first argument compared. m = 2: every argument between a and the greatest one z is compared after z. If there is none, all others are below a. Then ω^(ω^c)·(polynomial in the rank of z) with a code c for a and what stands before z bounds the rank, and with the other arguments fixed one finds a copy of the ε₀ system. If there is one, the proof of Γ₀ in section 6 goes through with the others fixed. m ≥ 3: the Veblen function of m places, with codes for each new greatest argument together with those compared before the next one, bounds the rank; the lower bound is the same argument about closed points. From m = 3 on the difference between s + 1 and s + s is swallowed.

## 8. Why there are only orders of priority [hand]

*Statement.* A natural total order on increasing k-tuples that grows in each argument compares the arguments in a fixed order of priority.

*Proof.* Work over the rationals. For small changes of a tuple only the signs of the changes count, since the order is natural. Suppose for no i a small raise of argument i wins against lowering all others. Then, for each i in turn, raise argument i by K and lower the others by 1, with K ≥ k. Each step makes the tuple smaller. But in the end every argument has grown, a contradiction. So there is an argument i whose raise always wins, for small changes. From a tuple to one with greater i-th argument one can go on a straight line in small steps, so it wins always. Now keep argument i fixed and repeat with the rest. ∎ (Known in substance, as part of the canonical orders on k-element sets.)

## 9. Two constructors [tables computed; sizes by hand, bounds tested by program]

F: two arguments, smaller one first. L: greater one first. f: one argument. "Below" and "above" are meant in the order of D for all terms. `scratch/tables.py` lists all systems, `scratch/keys.py` checks that the descriptions here cover them all.

**Two constructors of two arguments: 20 tables, 10 up to exchange.**

| system | type | bounds: first and second constructor, x, y as ranks |
|---|---|---|
| F below F | **Γ₀** | ω^(ω^x)·(y+1), φ_(1+x)(y+1) |
| L below F | **Γ₀** | y²+x+1, φ_(1+x)(y+1) |
| F below L | **φ₂(0)** [Lean, exact: `RoadFoothillTwo`, `Two.type_eq`] | ω^(ω^x)·(y+1), ε_(y²+x+1) |
| L below L | ε₀ | y²+x+1, ω^(ω^(y²+x+1)) |
| F, F mixed: x, constructor, y or x, y, constructor | ε₀ | as F, with a finite code |
| F, L mixed, x of F against y′ of L (two tables, by what happens at x = y′) | ε₀ | ω^(ω^(2x))·(y+1), ω^(ω^(2y′+1))·(x′+1), or with 2x+1 and 2y′ |
| L, L mixed (two tables) | ω | finitely many terms below each term |

**One of two arguments and one of one argument: 8 tables.** F below f: φ₂(0). F above f, and F mixed with f (two tables): ε₀. L below f: ε₀. L above f: **ω^ω**, with bounds z+2 and ω·(y²+x+1). L mixed with f (two tables): ω.

**Test** (`scratch/handrows.py`; y² is y·y, y the rank of the greater argument). The bounds of all 14 rows whose size is above ω rise with the terms, on the first 300 terms over two points and on about 5000 pairs of terms per row with arbitrary ordinals as arguments. **Two rows failed at first:** f below F and f below L had z+1 for f(z). Over two points f(0) then gets the value of the second point. With z+2 both pass; the sizes stay.

So up to this size there are only the jumps **ω, ω^ω, ε₀, φ₂(0), Γ₀**. Between ε₀ and Γ₀ two constructors of two arguments give φ₂(0) and nothing else. Mixed constructors never win anything.

*One reason for all jumps.* A constructor that lies above others lists the points that are closed under them. What counts is what the list is made from (successors, sums, ε-numbers), and whether the number of the list is itself a term. If it is a fixed number j, one reaches φ_j; if it is an argument that is compared first, one reaches Γ₀. The ceilings φ_ω(0) and Γ₀ of `../B/NOTE-5.md` (labels n < ω, labels from an ordinal supply) follow the same pattern.

*For region L.* The guess made here before is withdrawn: by `../L/NOTE-2.md`, what makes resemblance of order 1 jump over a map p(x, y) is that p(x, y), above the cut, grows with x, and `Top` is not the dividing line. This fits the tables only in part: there every constructor grows with x, F and L alike, and the order of comparison decides; the common point may be that above the cut only x is left as a parameter, so that x is the first thing compared, as in F [analogy, no proof].

## 10. The ordinal can be computed from the table [hand; bounds tested by program]

> **Theorem.** Let D be a system with finitely many constructors, each growing in each argument. The type of its collapse over n points, n at least the greatest arity, is computed from the finite comparison table by the rule below. Program: `scratch/ordinal.py`.

**Step 1: the table is a tree of priorities.**

> **Lemma 1.** There is a key p₀, a₁, p₁, a₂, …, a_k, p_k for each constructor, with a₁, …, a_k its argument places in some order and pᵢ numbers, such that all terms are compared by their keys, lexicographically. Constructors with the same p₀, …, p_{i−1} and equal values so far read their next place aᵢ in the same gap between the values already read.

*Proof.* Work over the rationals. After some values have been read, the constructors still in play have their other arguments in the gaps between these values, and the order is invariant under automorphisms of each gap separately. By section 8 each constructor c has a next place that decides. Write c ≪ d if all terms of c are below all terms of d, and c ~ d if neither c ≪ d nor d ≪ c.
(a) *If c ~ d, the next places lie in the same gap.* Otherwise let c(x) < d(y), c reading next in gap g, d in h ≠ g. An automorphism of g raises the next value of c as far as we like and leaves that of d; then one of h lowers that of d. So every c-term is below every d-term. In the same way if c has no place left.
(b) *~ is an equivalence, and its classes are ordered by ≪.* If c ~ d ~ e and c ≪ e, take c(x) > d(y) and d(z) > e(w). Move z, w down in the common gap: c(x) > d(y) > d(z) > e(w), a contradiction.
(c) *In a class the smaller next value wins.* If x₁ < y₁ but c(x) > d(y), then, as x₁, y₁ can be moved arbitrarily far down and up, every c-term is above every d-term, so d ≪ c.
Number the classes; this is pᵢ. Fix the next value and repeat. ∎

Checked: the number of such trees is the number of tables that `tables.py` finds by search, without this lemma: 6 (arity 3), 20 (2,2), 8 (2,1), 24 (1,1,1), 48 (2,1,1), 24 (3,1), 60 (3,2), 112 (2,2,1), 300 (2,2,2).

**Step 2: the rule.** A *level* is a class for p₀. The levels are taken from the lowest up. A *record* of a constructor is a place greater than all places read before it. m is the greatest number of records of a constructor in the level. Nothing else of a level counts, except at the very beginning.

| state: the ranks closed under the levels so far | level with m = 0 | m = 1 | m ≥ 2 |
|---|---|---|---|
| "short" (a, i): multiples ω^(ω^(a−1))·j, j > i (for a = 0: all j ≥ i) | i + 1 | (a + 1, 0) if all its constructors with m = 1 are unary; otherwise φ(0, j), j ≥ a, read as ω^(ω^j) | ε-numbers φ(1, j), if m = 2 and in no constructor with two records a place between the first one and the greatest is read after the greatest; otherwise φ(1, 0^{m−1}, j) |
| φ(b, j), j ≥ i, b = (…, b₂, b₁) | i + 1 | φ(b + Ω⁰, j) | φ(b + Ω^{m−1}, j) |

Begin with (0, n). **The type is the least ordinal of the last state.** Here b stands for … + Ω·b₂ + b₁, and the sum is the ordinal sum, which swallows lower terms. So, once products are there,

> **the ordinal is φ at Ω^{m₁−1} + Ω^{m₂−1} + … , summed from the lowest level to the highest.**

A level of many records above others makes these vanish; below them it does not. The bottom is special only because closure under successor, sum and product is not yet there.

**Step 3: upper bound.** Give a term of a level with state φ(b, j ≥ i) the value φ(b, i, with code₁ + 1 added at place m − 1, then code₂ + 1, …), where codeₛ = U^N + (digits: the arguments and numbers of the key from the s-th record to the next) in base U = (rank of the record) + K. In the short states it is ω^(ω^(a−1))·(…) with a linear or polynomial expression, or W·(W·(y + 1) + digits), W = ω^(ω^(a + code₁ + 1)). Two things are needed (points have the values 0, …, n − 1 and lie below all values):
(i) the arguments lie below the value: each is below its code, and the code is a component of a φ whose last entry is a successor;
(ii) p < q in D and the arguments of p below val(q) give val(p) < val(q). In one level: the first difference of the keys lies in one segment s; up to there the codes agree, and codeₛ is smaller for p, as the digits are below U. All other codes of p are below val(q), which is closed under sums and products. So the φ-comparison gives val(p) < val(q). From a lower level to a higher one: val(q) is in the state reached after the lower one, so closed under its values.
By (i), (ii) and `Col.lt_iff` the value is strictly increasing on the collapse. ∎

**Step 4: lower bound.** The rank of a term ϑ(q) is closed under all terms with smaller key and arguments below it. So the ranks at a level belong to the state before it.
*State φ(b, ·), level with m records.* Take a constructor with m records. For ordinals y₁, …, y_m let the s-th record have rank u_s = u_{s−1} + (k + 1)·(1 + y_s), and every other place the preceding record plus a small number. Places that are not records are read after the record before them, so these terms are ordered like (y₁, …, y_m). Let β be b without its last m − 1 entries. Claim: rank ≥ φ(β, y₁, …, y_m). By induction on y: let δ be the rank and γ < φ(β, y). γ < δ by induction on the normal form of γ: δ is closed under sums; if γ = φ(β′, z) with components below δ and β′ < β, then δ is closed under φ(β′, ·), as it belongs to the state; if β′ = β and z < y, use the term for z; otherwise γ is at most a component of (β, y), all below δ. So a rank δ closed under this level is closed under φ(β, ·), hence φ(β + 1, 0, …, 0, j). For m = 1, count: the y-th term has at least the y-th value of the state.
*Short states.* Unary, W = ω^(ω^(a−1)): the y-th term has rank at least W·y, and a δ closed under y ↦ W·y with δ a multiple of W is a multiple of ω^(ω^a) (look at the last exponent). One record and a further place: over a limit y₀ there are y₀ terms for each of the greatest arguments y₀ + η, so y₀·n < δ for all n, and then y₀·y₀ < δ; so δ = ω^(ω^j). Two records: for fixed first argument one is in one of these two cases. In the first, stage x multiplies by at least ω^(ω^x) (up to a finite shift), so closed ranks are ε-numbers. In the second, all stages after the first start from ω^(ω^j), and the argument for φ-states applies. The same for m ≥ 3, since x₁ fixed leaves at least the case of two records. ∎

**Tests** (`scratch/ordinal.py check`, `scratch/ordtest.py`).
- Values rise on all neighbouring pairs of the small terms (50 to 340 per system) for arities (2,2), (2,1), (1,1), 3, (2,2,1).
- Conditions (i), (ii) with arbitrary ordinals as arguments (sums, ε-numbers, Γ-numbers and beyond, as far as they are below the claimed size): no failure in all systems of arities (1,1), (2,1), (2,2), 3, 4, (2,2,1), (2,2,2), (3,2), (3,3), (3,2,1), (2,2,1,1): 1926 systems, about 770 000 pairs that meet the hypothesis.
- Control: with the clause on products left out, or a level counted with too few records, the sizes of 113 systems get too small, and the test finds a failure in every one.
- *Lower bound* (`scratch/embed.py`). If a size is right, there is an increasing map from all ordinal notations below it into the collapse; if it is too large, there is none. The program builds the map of step 4 from the key tree and the claimed states alone, on **all** notations with at most K signs, and compares neighbours in the collapse. 1948 systems (arities 2, 3, 4, (1,1,1), (2,1), (2,2), (2,2,1), (2,2,2), (3,2), (3,3), (3,2,1), (2,2,1,1)), K from 4 to 7, about 177 000 notations: no failure in the final version. In the first versions a few systems failed; the faults were in the coding of sums X^n·c + r (too little room between n and n + 1) and, for arity 4, in the choice of the places for pairs, not in a size.
- *Control:* one level at a time is claimed to have a record more than it has, or products too early. All 515 claims that are too large fail: 377 by a wrong order, the others only because no term is at hand for some notation, which is weaker.
- *Limits of this test:* small notations only, and the map is the one of the proof. It checks step 4 as a construction; it is not a search over all maps. Exact ranks of terms were not computed.
- In Lean, both bounds: one constructor of arity 2; the orders of size ω, ε₀ and Γ₀ of section 6; **F below L, exactly φ₂(0)**.

**Three constructors.** (2,2,1), 112 tables: ω 10, ω^ω 4, ε₀ 44, φ₂(0) 22, φ₃(0) 4, Γ₀ 24, φ(1,1,0) 4. (2,2,2), 300 tables: ω 24, ε₀ 108, φ₂(0) 42, φ₃(0) 6, Γ₀ 96, φ(1,1,0) 12, φ(2,0,0) 12. New is only that order matters among strong ones: for arities 3 and 2, x,y,z below F gives φ(1,1,0,0), x,y,z above F gives φ(1,0,0,0), as Ω² + Ω and Ω + Ω² = Ω² say.

*No table was found where the reason does not decide.* Mixing constructors in one level never wins anything, for any number of them. Consequences: a finite system never reaches a size that is not φ(finite numbers) or ω^(ω^j)·(i + 1) or finite; and for each such φ there is a system.

*Literature:* one search for the exact type of the lexicographic path order from precedence and arities: not found; suprema and bounds are in print (section 3).

## 11. Infinitely many levels, bounded arity [hand; both bounds tested by program]

The levels are now ordered like an ordinal α, each with finitely many constructors, m ≤ M.

> **Theorem.** Let b_λ = Σ_{ℓ<λ} Ω^(m_ℓ − 1), and S_λ the type of the collapse of the levels below λ. Then, once products are there,
> - S_{ℓ+1} is the least ordinal of the form φ(b_{ℓ+1}, j) **above S_ℓ**;
> - S_λ = sup of the S_ℓ for limits λ.

*So the rule goes on as φ at the transfinite sum, with one supplement:* if S_ℓ has already passed φ(b_{ℓ+1}, 0), the next value of the same function counts. With finitely many levels this never happens, since φ(b + Ω^(m−1), 0) is above φ(b, 0). It happens only if the sum swallows a long stretch of levels.

*Proof.* Limits: by induction on terms, each term without symbols of level ≥ ℓ is below each term that has one, so the collapses of the lower levels are initial parts. Successors: steps 3 and 4 of section 10 work with ordinals as places of b. New is only that a place of b need not be below the ranks. There are at least ℓ terms below a term of level ℓ, so no place of b is above its rank; and φ(b, 0) is at least each place of b. Ranks at level ℓ are at least S_ℓ, and S_ℓ itself is one, so S_{ℓ+1} > S_ℓ. ∎

| levels, from the lowest | type |
|---|---|
| α times F (α infinite) | **φ(α, 0, 0)**, that is φ at Ω·α |
| α times L (or f), α infinite | φ_α(0) |
| F, L, F, L, …, α limit | φ(α, 0, 0) |
| α times L, then one F, α < Γ₀ | Γ₀ |
| Γ₀ times L, then one F | **Γ₁**; the sum alone would say Γ₀ |
| ω levels with m = 1, 2, 3, … | ϑ(Ω^ω), reached |

**The new ceiling.** With m ≤ M the type stays below φ(1, 0^{M+1}) exactly as long as α does. So this ordinal is the first that these systems cannot reach by fewer levels than itself. **It is the type of one constructor with M + 1 records** (x, y, z in this order for M = 2): one more argument does the work of all levels, since the number of the level becomes a term. For F alone it is the least α with φ(α, 0, 0) = α, that is φ(1, 0, 0, 0). For α < ϑ(Ω^ω) and bounded arity the old ceiling ϑ(Ω^ω) stays. Without a bound on α there is no countable ceiling, trivially, as the type is at least α.

*If a level has β constructors, β infinite:* the same, with S_{ℓ+1} ≥ β in addition [hand, not tested].

**Tests** (`scratch/levels.py`). Upper bound: 16 systems, α = ω, ω² + 3, ω^ω, ε₀, φ₂(0), Γ₀, Γ₀ + ω, arbitrary ordinals as levels and arguments, about 7600 pairs each, no failure. Lower bound: the map of `embed.py` for F with ω + 3 and ε₀ + 1 levels and L with ω + 2 levels, 341 notations that name chosen levels only, no failure. Controls: "Γ₀ times L, then F" with size Γ₀, F^ω with size φ(5, 0, 0), and L-levels with the size of F-levels: all three fail, as they should. No program tested the lower bound of Γ₁ in the table; there the argument is short: F(0, 1), F(0, 2), … have rank at least Γ₀, and the type is closed under φ.

*In print:* finite signatures as in section 3; path orders belong to Ackermann's notations (Dershowitz and Okada 1988, quoted in the encyclopedia, not read), where the label is itself a term; this fits the ceiling φ(1, 0, 0, 0) for M = 2 [memory for the size]. A game with natural numbers as labels reaches φ_ω(0) (quoted in arXiv 2001.08478, from the search result only), the same size as ω times L. A statement for the lexicographic order with an infinite precedence and bounded arity: not found in one search.

## 12. Dead ends

- *A finite system beyond the small Veblen ordinal*: impossible (section 3).
- *A separate finite test for the collapse, next to `Up`*: not needed; the collapse asks for nothing more.
- *Sizes between ω and ε₀ from one constructor of two arguments*: none.
- *The number m, or the type over Ω, decides the size*: false (section 6).

## 13. Checks

RoadFoothillPath, RoadFoothillEpsilon, RoadFoothillThree, RoadFoothillTwo: official builds here, in no root file. Axioms propext, Classical.choice, Quot.sound; no sorry. Sections 5 and 7: rows by hand. Sections 9 to 11: proofs by hand, both bounds tested by program; no second reader.
