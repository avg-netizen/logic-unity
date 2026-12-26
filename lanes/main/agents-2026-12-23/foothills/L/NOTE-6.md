# Foothills L, sixth climb: a full tower inside a block

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l6`. Lean: `RoadFoothillBaseRegion`. Everything marked [hand] is without a second reader. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Terms as in `NOTE-5.md`: place, κ*, uniform rule, kinds (I) and (II).

**The question.** Is there a uniform rule whose place lies strictly between "small after the data" and κ*?

**Answer so far.** I found none, and have no proof that there is none. But the expected bound for kind (II) is false: **there is a rule of kind (II) whose place is at least κ\*** (section 2). Nothing crosses any limit point of E, and still all collapses appear, because each block contains a longer and longer piece of y + x. So the dividing line moves once more: not "does something cross the cuts of E", but "are there regions of every size in which something crosses arbitrarily far up".

## 1. Shared lemmas [Lean]

Over any relation P:

- `trans`: ≤₁ is transitive. `closing`: if z reaches γ and not δ, no y in [z, γ] reaches δ. (This is the closing lemma of `NOTE-4.md`; it is transitivity.)
- `lost`: if c does not reach α, there is m < α such that c reaches no b > m.
- `region`: let U be a segment with least point e. Suppose P(x, y, z) implies x < y; that y and z lie both in U or both outside; and that every x < e acts on y, z ∈ U as e does. **Then for α, β ∈ U, α > e, the relation α ≤₁ β is the relation ≤₁ of U alone**, with P restricted to U.

`region` is the step "locality" that `NOTE-3.md`, section 4, and `NOTE-5.md`, section 3, used by hand. It does not contain `NOTE-5.md`, 4.1 (a): there a point of the free zone may be an argument x for a later y. That is harmless for the same reason, but it is not in Lean.

## 2. A rule of kind (II) with place at least κ* [Lean + hand]

Let E be the powers of ω from ω on. **The rule L:** p(x, b) is defined for b = e + y with e, y ∈ E, y < e, and

 p(e + x′, e + y) = e + y + x′ for x′ < y, and p(x, e + y) = e + y for x < e.

So the block [e, e·2) carries a copy of "y + x, y a power" on the ordinals below e. The rule is uniform: it is read off from normal forms. It grows weakly with x. It is of kind (II): if λ is a limit point of E and b = e + y ≥ λ, then e ≥ λ, so p(x, b) = b for all x < λ.

> **Theorem.** The place for L is at least κ*.

*Proof.* Let α ≤₁ ∞ over L, and let t be a closed term of the tower with n collapses. Let A be the base "y + x, y a power".
1. Take for e an uncountable regular cardinal > α. Over A there are then, beyond each point below e, points < e that reach every point < e (elementary submodels). By the proof of `tower_strict` there are z < e and a finite set r < e that shows that z represents t, over A cut at e.
2. The block [e, e·2) satisfies the hypotheses of `region`. So x ↦ e + x carries ≤₁ over A below e to ≤₁ over L, for x > 0.
3. Choose a power Y < e above r, and let q consist of e, of e + x, x ∈ r, x > 0, of e + Y, and of all e + Y + x. Copy q below α. Since P(e + x, e + Y, e + Y + x) and e + Y + x > e + Y, the copies of all e + x lie in the block of the copy of e + Y, above its start e′. So the copy is e′ + r′, e′ < α a power, and r′ is a copy of r over A; by `region` again it keeps ≤₁. (0 goes to 0. That a point μ ∈ r is a power is seen by P(e, e + μ, e + μ), and the copy of e is some point ≤ e′, which acts like e′.)
4. So some z′ < e′ represents t over A cut at e′. By `lower`, the terms s < t have representatives below z′, and the least ones increase strictly with s. So the order type of {s : s < t} is at most z′ < e′ < α.
This holds for all t and n, so α ≥ κ* (`NOTE-3.md`, section 2). ∎

I expect that the place is exactly κ*: each finite set of a block returns below κ*, and κ* is closed under all steps that the blocks need. Not proved.

**What the proof uses.** Only this: *for every size there is a region, isolated as in `region`, that contains the base A up to that size*, and a finite set that ties a copy to one region. So the lower bound holds for each such rule, whatever kind it has with respect to E.

## 3. "y + x if no ε-number lies in (x, y], else y" [hand]

Here each block [e, e⁺) between ε-numbers carries addition, but over its own start: all points of [e, e·ω) are there before the first new power. The block grows, and so does this first piece. What matters is the size of the block *compared with its start*.

> **Lemma.** No power z of ω with e < z < e⁺ reaches z·2.

*Proof.* Suppose it does. For e ≤ x < z let z_x be the least power > x that reaches z_x + x + 1. It exists and is < z: copy {x, z, z + x, z + x + 1} below z; the copy of z is a power in the same block, since z + x > z is shown at it. In the same way z_x < z_{x′} for x < x′. So z, the order type of [e, z), is at most the number of powers below z. If z = ω^ζ this gives ω^ζ ≤ ζ, so z is an ε-number, a contradiction. ∎

So the loss of z is at most z + x with a parameter x < z: there are no terms over z itself, hence no nested collapse as in `NOTE-4.md`, section 3. I expect a small place, an ε-number with a small index, as for one map ω^x (`NOTE-2.md`); I have not worked it out.

**For local addition over a sparser class E** (y + x if no point of E lies in (x, y]) the same count says: the longer the block compared with its start, the more nested terms occur. Rules with intermediate towers should be found here. But the place is a limit point of E, so with such E the value lies high already because of E. I do not count this as an answer to the question.

## 4. Outpost 17: a rule that does not grow with x

Let p(x, y) = y + (last summand of x), y a power, x < y. It falls whenever x goes from ω to ω + 1.

> **Theorem** (`tower_on`) [Lean]. Call x *marked* if p(0, x) = x. Suppose y ≤ p(x, y); for marked x < x′ always p(x, y) < p(x′, y); p(x, y) is defined for marked x < y if y is marked or p(x′, y) is defined for some x′ > x; and there are marked points ≤₁ ∞ beyond every point. Then the full tower lies below each α ≤₁ ∞.

Nothing is asked of p at x that are not marked. By `on_ok` the conditions on p hold for y + f(x), y ∈ E, whenever f(0) = 0 and f(x) = x on E, with f arbitrary elsewhere; the marked points are those of E. So **the place for y + (last summand of x) is at least κ\*** [Lean + hand].

**Which half survives.** The lower bound, completely: growth is needed only at points that the copies can recognize. Of the upper bound (`NOTE-5.md`, section 4), the closing lemma and the rule inside a free zone stay. *Lowering* does not: moving a free point x changes its last summand, and a later y shows that summand. A free point now has a label with unboundedly many values. So the upper bound is open.

## 5. Where the question stands

| Rule | Kind | Place | Grade |
|---|---|---|---|
| ω² blocks (`NOTE-5.md`, section 3) | II | ≤ ε₀ | [hand] |
| x ↦ ω^x | II | ε_{ε₁} | [hand] |
| y + x between ε-numbers | II | no z reaches z·2; place not computed | [hand] |
| L: y + x below e, in the block of e | II | ≥ κ* | [Lean + hand] |
| y + x, y a power | I | κ* | [hand] for "≤" |
| y + last summand of x | I | ≥ κ* | [Lean + hand] |

> **Question** (new form). Let E be the powers of ω, and let P be read off from normal forms, so that there are no data beyond a few finite numbers. Is the place either ≥ κ*, or below the first few fixed points of ε?

The reason for the guess: a uniform crossing whose upper point can move away while the lower one stays fixed, perhaps with some common parameters, can move away by any distance. It then exists in regions of every size, and section 2 gives all collapses, not only the first. If there is no such crossing, each y sees below itself only what is tied to its own parameters. The gap in this argument is the last sentence: I have no upper bound from it.

## For the log

26 December 2026, foothills L, sixth climb (lane E). No uniform rule strictly between "small" and the ordinal of Π¹₁-CA₀ was found; that there is none is open. New: a rule for which only data cross at limit points of E, with place at least the ordinal of Π¹₁-CA₀, since its blocks contain longer and longer pieces of y + x [Lean lemmas + hand, no second reader]. In Lean: transitivity and the closing lemma, ≤₁ inside an isolated region is that of the region (`region`), and the tower for rules that grow only on marked points (`tower_on`), so y + (last summand of x) has place at least that ordinal, too. For addition between ε-numbers no power z reaches z·2 [hand]. Orders 2 and 3, E and I not treated.
