# Foothills E, third climb: a bound for the ladder, higher levels, and a closure richer than the language

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-e3`. Lean: `RoadFoothillBound` and `RoadFoothillAdditive` (on `RoadFoothillStage`, `RoadFoothillLadder`; axioms propext, Classical.choice, Quot.sound). [hand] proofs have no second reader. E and I are not treated and none of this was tried on them. No literature search.

S is the first stage, K the stage with parameters. The ladder: T₀ is the least point, T_{n+1} the least point below which every tuple has a copy that fixes its points below Tₙ. So T₁ = S.

## 1. Finitely many relations, copies closed under minimum: the ladder is finite (outpost 10)

> **Theorem** (`bound`) [Lean]. Given finitely many relation symbols with their arities, there is a number N such that, in every linear order with such relations in which the pointwise minimum of two copies of a tuple is a copy: if the ladder T₀, T₁, … exists, then some T_{n+1} with n ≤ N is a stage with parameters. It is then the least one, K (`ladder_ends`).

So N depends on the language only, not on M. No well-foundedness is used.

*Proof.* Let r bound the arities.
1. *What a step needs.* If T_{n+1} is not a stage with parameters, there is an r-tuple Xₙ below T_{n+1} which no r-tuple below Tₙ replaces: none sees all far points as Xₙ does (`par_of_rep`). "Far" means: beyond some t < T_{n+1}.
2. *Colours.* Let Wₙ be the set of pictures that Xₙ shows with points beyond every t < T_{n+1}. There are finitely many such sets. Compare also each place of Xₙ with the earlier T_m. By the pigeonhole principle and Ramsey's theorem for pairs, a long enough ladder has steps a < b < c < d with the same W, such that each place is either below T_a in both X_c and X_d, or at least T_b in both.
3. *Minimum.* Let Y = min(X_c, X_d) and Z = min(X_a, Y). By closure under minimum, Y and Z show all pictures in W far out, too (`far_inf`).
4. *Descent.* Take far points y and copy (Y, X_d, y) below T_{a+1}, fixing what is below T_a. The copies of Y and X_d are not smaller than Z. By closure under minimum, Z sees the copy of y as the copy of Y does, and also as the copy of X_d does. Hence Y and X_d see y in the same way. So Y, which lies below T_d, replaces X_d. This contradicts 1. ∎

**Both hypotheses are needed.**
- *Minimum.* `Tower.main` [Lean]: one colour, one binary relation, not reached in finitely many steps. By the theorem that system is not closed under minimum, which was open in `NOTE-2.md`, 3.
- *Finitely many relations* [hand]. Take the sharp example of `NOTE-2.md`, 2, with infinitely many colours: A₁ V₀ A₂ V₁ A₃ V₂ …, where V_i lists the finite admissible pictures in the colours D_j, j ≥ i+2. The relations are monotone thresholds, so copies are closed under minimum; Sᵢ is the end of Vᵢ for each i, and the ladder does not end.

**What this says.** In `NOTE-2.md` monotony seemed to be what bounds the ladder. It is not needed: closure under minimum is enough. The number from Ramsey's theorem is not meant to be good; for c monotone partial thresholds the exact value is c.

## 2. Higher levels: coloured orders (outpost 9)

Take "satisfies the same formulas of quantifier rank ≤ n" in place of "has the same picture". This gives stages Sₙ and Kₙ for each n. The proof of the tail criterion does not carry over directly: a far point y may be seen differently from x and from x′ although x and x′ look the same from the left. There is another reason for equality.

> **Theorem** (`par_of_additive`) [Lean]. Let M be a linear order with any number of colours of points, and let the pairs x < y be coloured by a **finite** semigroup such that E(x,z) = E(x,y)·E(y,z) for x < y < z. If S exists, then S = K.

> **Corollary** [Lean and a known method]. For a linear order with finitely many colours and every n: if Sₙ exists, Sₙ = Kₙ. The same holds for monadic second-order formulas.

*From theorem to corollary.* Let E(x,y) be the theory of rank n of the interval [x,y) with its first point named, and give each point x the theories of (−∞,x) and [x,∞) as colours. By the composition method (Feferman–Vaught, Läuchli, Shelah) the theory of a sum is determined by the theories of the parts, so E is additive with finitely many values, and two tuples have the same picture iff they satisfy the same formulas of rank n. This step is not in Lean; I take the method as known [memory].

*Proof of the theorem.* Take an ultrafilter on the points below S that contains all end segments. For most t, E(x,t) has a value a(x), and a(x) = e for most x, where e·e = e. So the points t with a(t) = e can stand for each other: it is enough to hold one of them, above all parameters. Let Y be the part of a tuple at or above S and b = E(t,Y). Let R be the set of those b′ which copies of Y show from most t. We want b ∈ R. Copy t, examples for all of R, and Y itself, all above some lower t₀. Seen from t₀, everything is multiplied by one element c, with c·d = e for some d. So e·c acts on the values fixed by e, it is injective there because that set is finite, and it maps R ∪ {b} into R. By counting, b ∈ R. ∎

**Finiteness is needed** (`Shift.main`) [Lean]. Colour pairs of ω+1 by differences g(y) − g(x) in the integers, where g takes each natural number infinitely often and has the value −1 at the last point. Every tuple can be shifted by 1 and copied below the last point, which is S; but with a point of value 0 fixed, the last point has no copy.

**Reading.** So there is a third typical reason for S = K, beside "one way to be seen" and "control by the core": *the view is composed of finitely many kinds of pieces*. It does not use least copies.

*Not covered:* functions beside the colours at levels n ≥ 2 (outpost 12).

## 3. A closure richer than the language (outpost 11) [hand]

Let Ω = ω₁. C(α) is the closure of {0, Ω} under +, ω^x, **x ↦ ε_x**, and ξ ↦ ψ(ξ) for ξ < α, and ψ(α) is the least ordinal not in C(α). As usual C(α) ∩ Ω = ψ(α). Let κ* be the least fixed point ε_γ = γ above Ω. Language: <, the colour "≥ Ω", the graphs of +, of ω^x, and of ψ on the points ≥ Ω. M is the set of ordinals below a large enough epsilon number.

> **Theorem.** S ≤ κ* < K = ε_{κ*+ω}. So S < K.
> If the graph of x ↦ ε_x is added to the language, S = K = the ω-th fixed point of x ↦ ε_x above Ω.

This confirms the conjecture at the end of `NOTE-2.md`, 1, for this closure.

*Preparations.*
(a) For v = ψ(y), C(y) = H(v), the closure of v ∪ {Ω} under +, ω^x, ε_x. For the values of ψ used in C(y) are countable elements of C(y), so they are below v.
(b) If y′ < y and C(y) has no element in [y′, y), then ψ(y′) = ψ(y). For then only values ψ(ξ) with ξ < y′ are used in C(y).
(c) κ* is closed under all the functions, so C(α) ⊆ κ* for all α. By (b) ψ is constant from κ* on, with value c, say. If y ∈ C(y), then ψ(y) < ψ(y+1). This holds for Ω, ε_{Ω+1}, ε_{ε_{Ω+1}}, …, which are cofinal in κ*. So ψ(y) < c for y < κ*, and c is the supremum of these values.
(d) *Terms.* Every ordinal below κ* is a term in +, ω^x, ε_x over Ω and countable epsilon numbers (its *atoms*), since ε_ξ > ξ for Ω < ξ < κ*. H(v) is the set of ordinals below κ* with all atoms below v. The order of terms depends only on the order of the atoms.

*S ≤ κ*.* Let Z be a finite tuple.
1. *Interval.* Put θ₀ = ε_{Ω+1}, θ_{k+1} = ε_{θ_k}, and d_k = ψ(ε_{θ_k+Ω}). Then ψ has the constant value d = d_k on [ε_{θ+d}, ε_{θ+Ω}), θ = θ_k. For let u ∈ H(d) lie in this interval. The greatest epsilon number ≤ u is ε_{θ+δ} with d ≤ δ < Ω. It occurs in the term of u, so the atoms of δ are below d, and δ < d, a contradiction. Now use (b). The d_k converge to c by (c).
2. *Substitution.* Write the points of Z as terms: those below κ* as in (d), the others in Cantor normal form over epsilon numbers e₁ < … < eₘ ≥ κ* and parts below κ*. Choose k such that θ is above all parts below κ*, and d is above all atoms below c that occur, also in the values ψ(y) < c of points y of Z, and above these values. Substitute d for c and ε_{θ+d+i} for eᵢ. All other atoms stay. This keeps the order of the atoms, so it keeps order, + and ω^x. The colour is kept. All images are below κ*.
3. *Values of ψ, points y ≥ κ*.* Here ψ(y) = c. The image lies in the interval of 1, so its value is d, the image of c.
4. *Values of ψ, points y < κ*.* Let v = ψ(y) < c < Ω, so v stays. The image y′ is ≤ y. If y′ < y and u ∈ C(y) = H(v) with y′ ≤ u < y, then the atoms of u are below v < d, so u is its own image, and u < y gives u < y′, a contradiction. By (b) ψ(y′) = v.
So pictures are kept in both directions, and Z has a copy below κ*.

*K.* A stage with parameters lies above κ*, since ψ grows up to κ* (`par_col` [Lean]). Then the epsilon numbers ε_{κ*+n} are forced below it one after the other: fix κ* and copy (κ*, ε_{κ*+1}, …, ε_{κ*+n}). So K ≥ ε_{κ*+ω}. There it holds: replace the epsilon numbers ≥ ε_{κ*+ω} by late ε_{κ*+m}; ψ has the value c at all points concerned.

*With ε_x in the language.* n fixed points of x ↦ ε_x above Ω are a picture, so S is at least the ω-th one, σ. Below σ there is room with parameters: write points as terms in +, ω^x, ε_x over fixed points, and replace the fixed points ≥ σ by late ones below σ. ψ is constant from κ* < σ on. So S = K = σ. ∎

**Reading.** The two cases of `NOTE-2.md` and this one fit one rule. ψ grows as far as the functions of its closure reach. If the language can speak of these functions, S lies past the last growth and S = K. If it lacks one, S stays at or below the last growth and S < K. Shown for the closures {+, ω^x} and {+, ω^x, ε_x} with the languages named; the general rule is [conj].

## 4. Left open

- Outpost 12: levels n ≥ 2 for colours with total monotone functions x ≤ f(x). I expect equality: from S on, x and y are far apart for all iterates of f, so the view should again be composed [conj].
- Outpost 13: which other closure properties of copies bound the ladder, for example closure under medians alone?
- The exact place of S in section 3. I expect it far below κ* [conj].

## For the log

26 December 2026, foothills E, third climb (lane E): with finitely many relations and copies closed under minimum, the ladder from S to K has a finite length, bounded by a number that depends only on the relations and their arities (`bound`, `ladder_ends`) [Lean]; both hypotheses are needed (`Tower.main` [Lean]; infinitely many colours [hand]). For additive colourings of pairs by a finite semigroup S = K (`par_of_additive`) [Lean], not so for infinite ones (`Shift.main`) [Lean]; with the composition method S = K for coloured linear orders at every quantifier rank [that step: known method, not in Lean]. For a collapsing function closed under x ↦ ε_x with only +, ω^x in the language: S ≤ κ* < K = ε_{κ*+ω} [hand]. E and I not treated.
