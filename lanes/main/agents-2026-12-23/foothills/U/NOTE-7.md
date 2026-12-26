# Region U, eighth climb: what makes a collapse visible (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [sketch]; [computed]. κ* = the ordinal of Π¹₁-CA₀. *Place* = the least point that reaches everything. Lemma 1′ now has a text of its own, `LEMMA-1.md`; "on Lemma 1′" means that a result rests on it.

**Answer.** The guess "strength is visible only where copies can be compared" is right in one sense and wrong in another, and visible is not the same as strong logic.

| Added to < and ≤₁ | Does some sentence show the collapse? | Theory over κ* |
|---|---|---|
| any number of arbitrary sets of points | no | decidable |
| the colour D(x): "x reaches its double", with this meaning fixed | **yes**: "some x > 0 has D" | **decidable** |
| one arbitrary binary relation Q, guessed | **yes**: "Q copies the points before some x onto the points behind x, within its reach" | for a suitable Q **decidable** |
| "x and x′ lose after the same finite number of steps" | not needed here | true arithmetic |

> **Limit** (tenth climb). "Shows the collapse" is meant against bare stretches of fixed length, as in Theorem 1. A base that itself supplies long blocks with nothing new in them can make D true without a collapse (`NOTE-9.md`, section 2).

So no relation between far points is needed to see a collapse. One bit for each point is enough. And both candidates of the task are too strong: they give arithmetic already for finite losses.

## 1. The colour side in Lean

Let s < ε₀ and give x the colour x mod ω^s. ≤₁ is resemblance over the order with these colours.

| Statement | Lean |
|---|---|
| the rule for the reach below ε₀; r(i) = the i-th closed point | `RoadFoothillsRuleMod.rule` |
| the relation for all ordinals, and **the place is ε₀** | `RoadFoothillsPlaceMod.rule_all`, `place` |
| each first-order sentence in < and ≤₁ has a constant truth value in ω^(s + a) for large a ≤ ε₀ | `RoadFoothillsTowerMod.sentences`; for ω^ω: `sentences_omega`; with quantifiers over sets `RoadFoothillsMonadicMod.sentences`, `certificate` (fourteenth climb, `NOTE-11.md`) |
| **if x > 0 reaches x·2, then x reaches everything** | `RoadFoothillsDouble.double`, `no_partial_double` |

No hypotheses besides the definition of ≤₁. So the colour side of Theorem 1 of `NOTE-6.md` is in Lean, since the fourteenth climb also for sentences with quantifiers over sets. Not in Lean: σ ≥ ε₀, stretches with reaches of their own.

## 2. One colour shows the collapse

Let D(x) mean x ≤₁ x·2.

> **Theorem 1.** (a) "Some x > 0 has D" is true in (κ*, <, ≤₁ over sums) and false in (e, <, ≤₁) for every fixed bare stretch, e the place [Lean for stretches ω^s, s < ε₀; else hand].
> (b) The monadic theory of (κ*, <, ≤₁, D) is decidable [hand, on Lemma 1′].

*Proof of (a).* Over sums, for each y the point ⟨x·2, y⟩ < κ* reaches x·2 and no further. For a fixed stretch σ a candidate of index i loses at the i-th closed point; below the place there are more than i closed points in a copy of its past, so it loses before x·2 (`NOTE-6.md`, Theorem 2).

*Proof of (b).* D(x) depends only on the term of the loss: loss ≥ x·2. So the recursion of `NOTE-5.md` stays, with two operations: R before the run has passed x·2, and R_D (the first point has the colour) after it. Lemma 1′, the layers and the certificate do not change. ∎

*Stretches with own reaches.* There S may contain a point with D, for example if S is a piece of the structure over sums. Then the sentence must be "beyond every point there is an x with D". This is true over sums and false for every fixed S: a point inside S cannot reach beyond its S, and all of its double lies there only in the first block.

*Run* (`scratch/double_run.py`) [computed]: with the colour, the certificate holds from class 1 on at depth 1, and at depth 2 from class 3 on, one class later than without it. The types of M are 13, 26, 62, 396, 390, 391 along the way, against three without D. Classes 4 and 5 confirm it.

> **Correction** (ninth climb). Here stood a sketch: chains of D-points count the collapses. That is wrong. Over rule M, too, there are chains of D-points of every length. See `NOTE-8.md`, also for a relation that does count.

## 3. The meaning of the colour does the work

> **Theorem 2** [hand, on Lemma 1′]. Let φ(X₁, …, X_k) be a monadic formula in < and ≤₁. If sets with φ exist in (κ*, <, ≤₁ over sums), they exist in (ε₀, <, ≤₁ over colours modulo ω^ω).

*Proof.* "There are X₁, …, X_k with φ" is a monadic sentence, and the two structures have the same (`NOTE-6.md`, Theorem 1). ∎

So no axioms for a colour, however many, force a collapse. For D itself one sees the twin: over colours modulo ω^(ω·2) let D′(x) mean "x reaches x + ω^ω". Then (ε₀, <, ≤₁, D′) and (κ*, <, ≤₁, D) have the same monadic theory: the run is the same, with the change of R at a place of the same type. D is "all of my past", D′ is "a fixed amount", and sets cannot tell these apart.

> **Theorem 3.** There is a first-order sentence ψ in <, ≤₁ and one binary relation Q such that
> (a) for no Q does ψ hold in (ε₀, <, ≤₁) over colours modulo ω^s, s < ε₀ [hand, from `double`];
> (b) for some Q it holds in (κ*, <, ≤₁ over sums), and then even the monadic theory of (κ*, <, ≤₁, Q) is decidable [hand, on Lemma 1′].

*ψ:* there is x > 0 such that Q is an order isomorphism from the points before x onto an initial segment of the points after x, and x reaches all of them.

*Proof.* (a) ψ says that x reaches everything before x·2, so x·2 itself. By `double` x reaches everything, but x lies below the place. (b) Let x₀ be the least point with D, and Q(a) = x₀ + 1 + a for a < x₀. The points of (x₀, x₀·2) are bare, and no point before x₀ reaches x₀; otherwise it would have D. So the part up to x₀·2 is (0, x₀) with a second, bare copy of its points. Sets of points in both are pairs of sets in (0, x₀), so its theory is interpreted in the theory of (0, x₀), which is decidable. The part after x₀·2 is not touched by Q; the composition theorem joins the two. ∎

**This is the exact form of the guess:** what forces a collapse is one comparison of a point's past with a piece of its reach. Sets cannot make it, one map can. It is needed at a single point only, and there it does no harm. Logic becomes strong when *many different* reaches are compared with each other, and that has nothing to do with collapses.

## 4. The candidates of the task give arithmetic

> **Theorem 4** [hand, on the names of `../L/NOTE-4.md`]. Let x ≈ x′ mean: there is n < ω with ℓ(x) = x + n and ℓ(x′) = x′ + n. The first-order theory of (κ*, <, ≤₁, ≈) computes true arithmetic.

*Proof.* Number n is the class of x with loss x + n. Order the classes by their least points.
*Pairs.* v holds (a, b), a > b, if some x₂ after v, of class b, has the same loss as v, and a is the greatest class of points in the reach of v. For all a > b such a v exists: go from v to the first x₁ with loss x₁ + a, then to the first x₂ after x₁ + a with loss x₂ + b, and let v be a point with this position as its loss. Between v and x₂ all other classes are smaller than a.
*Finite sets of pairs.* Order the pairs by a, then by b. For pairs P₁ > … > P_k let v₁ be the first point after w that holds P₁, vᵢ₊₁ the first after the loss of vᵢ that holds Pᵢ₊₁, and w a point that loses at the loss of v_k. Then the pairs of the set are those held by some v in the reach of w such that no point between w and v reaches v, and no later point in the reach of w holds a greater pair. For a point between vᵢ and vᵢ₊₁ that holds a pair and is reached by no other holds a pair smaller than Pᵢ₊₁, and vᵢ₊₁ comes later.
So quantifiers over points give quantifiers over finite sets of pairs a > b. Two of them, one for each direction, give all finite relations on the numbers, and so addition and multiplication. ∎

**Consequence.** "y = x + a for y in the reach of x", as a relation of x, a, y, defines ≈; so does "the losses of x and x′ have the same name" (restrict it to points with finitely many points in their reach). Both give arithmetic. The weakest form that I see, finite losses only, is enough. The same argument works over the order alone; there it sharpens Theorem 4 of `NOTE-4.md`.

## 5. What could be wrong

Theorems 1(b), 2, 3(b) stand or fall with Lemma 1′ and lane E's names. In 1(a) the case of bare σ ≥ ε₀ rests on the rule in `NOTE-6.md`. In Theorem 4 the point to check is that the first point holding a greater pair comes later; this uses that a limit of points with loss γ reaches further than γ.

## 6. Next

1. **The exact line for one map** (near). In Theorem 3 Q is used at one point. If Q copies the past of *every* point with D into its reach, one compares many reaches. Is that arithmetic, and what about one x in each class K_m only?
2. **Existential second-order logic as a scale** (middle). Theorems 2 and 3 say: guessed sets show nothing, one guessed map shows the first collapse. Can one guessed map show n collapses for every n at once, that is κ* itself, with a theory that is still decidable?
3. **Theorem 1(b) for the colours of other bases** (near): run `double_run.py` with chains of points with D for rule M. *Answered by hand in `NOTE-8.md`: every length occurs.*

## For the log

26 December 2026, foothills U, eighth climb (lane F). **The colour "x reaches its double" shows a collapse** (true over sums for some x > 0, false for every fixed bare stretch; for stretches ω^s, s < ε₀, in Lean: `RoadFoothillsDouble`), and the monadic theory with it stays decidable [hand, on Lemma 1′; run at depth 1 and 2]. Arbitrary sets show nothing; one guessed binary relation does, and may keep the theory decidable [hand]. Comparing finite losses of far points already gives true arithmetic [hand]. In Lean: rule, place ε₀ and constancy of first-order sentences for ≤₁ over the order with colours modulo ω^s (`RoadFoothillsRuleMod`, `-PlaceMod`, `-TowerMod`). Lemma 1′ has a self-contained proof in `LEMMA-1.md`; two gaps of the older proof are closed, no statement changes. Orders 2 and 3, labelled patterns, E and I not treated.
