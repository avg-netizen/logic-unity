# Foothills T: how many collapses

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-t1`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. [hand] = by hand, no second reader. Terms as in `../L/NOTE-7.md`: p(x, y) = y + (label that x shows at y), y a power of ω; *place* = least α ≤₁ ∞; ℓ(z) = the last point that z reaches; κ* = the ordinal of Π¹₁-CA₀; BH = ϑ(ε_{Ω+1}); ε⁺(σ) = the next ε-number after σ.

**The question.** Rule M has one collapse, y + x has all. Are there rules with exactly n?

**Answer.** Yes, if the rule may use a class D of powers besides the normal form.

| Rule | Place | Lower bound | Upper bound |
|---|---|---|---|
| y + t(x), all t(x) < ε₀ | ≤ ε₁ | – | [hand, sketch] |
| y + t(x), some t(x) ≥ ε₀ (least α > ε₀); more generally codes for larger and larger labels, cd(0) < α | ≥ BH | **[Lean]** `label_rule`, last step by hand | – |
| M | BH | **[Lean]** `rule_M`, last step by hand | [hand], `../L/NOTE-7.md` |
| M_D, D the ε-numbers | ϑ(ε_{Ω+2}) | [hand] | [hand] |
| M_D, D with long blocks (section 3) | ϑ₀(ε⁺(ϑ₁(ε_{Ω₂+1}))) | terms ϑ₀ϑ₁(…) **[Lean]** `two`, `rule_two`; the rest [hand] | [hand] |
| n − 1 classes D₁ ⊂ … ⊂ D_{n−1} | ϑ₀(ε⁺(ϑ₁(ε⁺(… ϑ_{n−1}(ε_{Ω_n+1}) …)))) | [hand, sketch] | [hand, sketch] |

So it is not true that one tie gives all collapses, and "0, 1 or all" is false for rules with classes. The values are not only "n collapses" either: ϑ(ε_{Ω+2}) lies between one and two. For rules read off normal forms alone the question for n = 2 stays open (section 6).

## 1. Every rule with unboundedly many labels has one collapse [Lean]

`RoadFoothillBaseLabel`, `RoadFoothillBaseOne`. Let p(x, y) = y + lab(x), y a power of ω, lab(x) ≤ x. Nothing else is asked of lab, except *codes*: a point cd(0) < α, and for each limit v of powers with v > cd(0) a point cd(v) ≥ v, below the next limit of powers; and lab(cd(v)) grows strictly with v. Small labels are not needed.

> **`label_rule`.** Let ≤₁ be built over such a rule, let points ≤₁ ∞ exist beyond every point, and α ≤₁ ∞. Then the closed terms 0 and ϑ(Ω·e + s), e a sum of terms ω^{Ω·e′+s′}, have values below α, strictly increasing in the order of the terms (`CLt`).

`rule_M` is the case M. That the terms have order type BH is the last step, by hand: ω^{Ω·e+s} runs through the additively indecomposable ordinals below ε_{Ω+1}.

*The proof.* A summand ω^{Ω·e+a} is a point μ that reaches p(a, g), where g lies beyond a point for e **counted from μ itself**. In `Jump.collapse` the exponent was a point counted from κ and used as argument x, and p had to grow with x. Here only the codes are arguments, and they lie below μ, so copies fix them. This is why no growth and no tie is needed.

**A gap (class of `../L/NOTE-7.md`).** Let p(x, y) = y + t(x), where t(x) is a sum of summands of x. The choice of the summands depends on the coefficients, on the exponents below ε₀, and on the *order* of the exponents ≥ ε₀, but not on their size.

> **Theorem.** Let α₁ be the least α > ε₀ with α ≤₁ ∞. Then α₁ ≤ ε₁ or α₁ ≥ BH. The second holds if and only if some t(x) is ≥ ε₀.

*Proof.* Let t(x₀) ≥ ε₀, and let ξ₁ > … > ξ_k be the exponents ≥ ε₀ of x₀. Put cd(0) = x₀ with ε₀ + k − i in place of ξᵢ, and for a limit v = ω^ζ > cd(0) of powers cd(v) = x₀ with ζ + k − i in place of ξᵢ. The same summands are chosen, and one of them is ≥ v, so the labels grow. For α > ε₀ we have cd(0) < α, as α is a limit of powers. `label_rule` applies [Lean, with these remarks by hand].
If all t(x) are below ε₀, there are countably many labels. From λ₀ = ε₀ + ω on, the blocks [ω^λ, ω^{λ+1}) all have the same codes and so the same relation ≤₁ inside. The proof of `../L/NOTE-7.md`, Theorem 1, goes through with one change: lowering keeps the exponents ≤ ε₀ and sends the greater ones to ε₀ + 1, ε₀ + 2, … . The type of the tame points is below ε₁, so α₁ ≤ ε₁ [hand, sketch for infinite labels]. ∎

*Why α > ε₀.* The rule may behave differently for exponents below ε₀, and I have not excluded that then ε₀ ≤₁ ∞ although labels ≥ ε₀ exist. For M this does not happen: there codes for all labels exist from ω on, and `rule_M` holds for every α.

So in this class no α₁ lies between ε₁ and BH, and M has the value BH.

## 2. Depth of a tie

Let z be a power, not ≤₁ ∞, and γ = ℓ(z), named over z as in `../L/NOTE-4.md`, section 3.

> **Definition.** z has *depth 1* if all labels in the name of γ are smaller than z. Otherwise its depth is 1 + the greatest depth of a power z′ > z that occurs in the name of a label ≥ z in γ (1 + 1 if there is none; ∞ if the depths are unbounded or the descent does not end). The depth of the rule is the supremum for all z.

A label ≥ z can stay in γ only if finitely many points show that it is ≥ z; otherwise it is lowered, and z reaches γ + 1. So the depth counts how often one can pass from a point to a label that is tied to it, and again to a point in the name of that label. M has depth 1 (lowering of labels). y + x has depth ∞: the label z is p(z, y), so every point ties the labels above it, and `Tower.tower` gives n steps for every n.

**Why copying does not repeat the tie.** A copy moves z and what is tied to it together. For a second step the point z′ inside the name must itself have ties *that z′ can use before it loses*. If the tie of z becomes visible only at a point that z′ can never pass, the second step has depth 1.

## 3. The rule M_D

Let D be a closed unbounded class of powers of ω (for the lower bound closed is not needed). It cuts the ordinals into *blocks* [d, d⁺), d⁺ the next point of D. Let c be a power, r < c. The label of x at y > x is

| x | label | seen at |
|---|---|---|
| c·2 + r, some point of D in (r, c] (*sort 0*) | r | every y |
| c·3 + r, no point of D in (r, c] (*sort 1*) | r | y with no point of D strictly between x and y |
| a power x | x | y ∈ D with no point of D strictly between x and y |
| x = 1 | 1 | y ∈ D (the mark of D) |
| all others | 0 | |

(`lab`, `P2` in `RoadFoothillBaseTwoRule`.) So inside a block the rule is M, with labels from the block (sort 1) and from below it (sort 0). At d⁺ the labels of sort 1 are shown together with the powers of the block: this is the tie. A sort-1 label is never shown later. A sort-0 label r is only seen to lie below the start of the block of its code; no point ever shows that r ≥ z. For D = ∅ this is M.

**3.1 Points inside a block.** Let d < z < d⁺ be a power. z does not reach beyond d⁺ + 1: the mark of d⁺ would need a point of D between d and z. So z never sees the tie. Labels ≥ z in its loss are of sort 1, and they are lowered below z, above the labels of the parameters, as in M. **Depth 1.**

**3.2 Points of D.** d⁺ itself reaches nothing beyond its mark. Let c be a limit of D, γ = ℓ(c).

> **Lowering for c.** All labels of sort 0 in the name of γ are < c. Labels of sort 1 are tied and stay.

*Proof.* Let q ⊂ [c, γ] be finite, closed under parts of names. Send the sort-0 labels ≥ c, in order, to labels < c above those of the parameters, with the same remainder below ε₀. The codes stay codes of sort 0, since a point of D between label and code is still there. The names of all other points and of the sort-1 labels are evaluated again. Sort-0 labels are compared only with each other and lie below all sort-1 labels of the same block, so all comparisons are kept; and nothing moves up. If something moved in the name of γ, the result lies below γ, is copied below c, and c reaches γ + 1. ∎

(Second climb: for M with marks the lowering is now in Lean, by another proof. That proof does not carry over to this case; see `NOTE-2.md`, section 4. The step to check here is "evaluated again".)

A label r ≥ d of sort 1 in the block of d ≥ c is seen to be ≥ d. Between two powers g < g·ω of the block nothing compares it further, so it is lowered to g + (a small position); its name is that of g. The powers g in it have depth 1 by 3.1. **So the rule has depth 2.**

## 4. The count

Over c, with sort-0 labels < c read as ordinals < Ω:
- **Inside a block of d.** The powers over d are named like the points over a base in M, with labels < Ω (sort 0) and names of the same block (sort 1). Translate by t(⟨γ, b⟩) = ϑ₁(Ω₂·(1 + o₂(γ)) + t(b)), o₂ as in `../L/NOTE-7.md`, 3.3, with Ω₂ for Ω. If the block is long, all ordinals between Ω and σ = ϑ₁(ε_{Ω₂+1}) occur. If the block ends earlier, σ is the next point of D above Ω, computed as for D itself.
- **Between blocks.** c can lose at d⁺ + g for each named power g of the block of d (and at few points in between). So the losses in one block have a type τ, σ ≤ τ < ε⁺(σ). For points of D use an index as in M: J(c) = 0, J(d⁺) = J(d) + 1, J(⟨γ, b⟩) = the least multiple of ω^{o(γ)} above the index of the last point of D that is ≤ b, o(γ) = τ·J(d) + κ if γ is the κ-th loss in the block of d. The indices are the ordinals below ε⁺(τ) = ε⁺(σ), as in the claim of 3.3 there.
- **Place:** ϑ₀(ε⁺(σ)), by the translations of `../L/NOTE-4.md`, section 5, on two levels, and by copies of the names from below as in `../L/NOTE-7.md`, 3.5. Copies are not lower than values: for a sort-1 label this is what the tie says.

**D read off the normal form in one step**, for instance ω^{ω^ξ}: the next point of D above Ω is ω^{Ω·ω} < ε_{Ω+1}. The place is BH again. So a tie alone does not raise the place; the blocks must be long enough.

**D the ε-numbers.** In a block a power z = ω^{d+ν} loses at z + r, r < z (`../L/NOTE-6.md`, section 3): it reaches z + r for all r < z only if z is an ε-number. The named powers of the block are those with ν below the next ε-number, so σ = ε_{Ω+1}, and the place is ϑ₀(ε_{Ω+2}).

**D with long blocks.** Let d⁺ be the least power z > d with z ≤₁ ∞ in the structure in which the block of d is continued for ever, and take limits (the *canonical* class). Then no power inside a block reaches the end of it, the blocks are as long as the names need, and σ = ϑ₁(ε_{Ω₂+1}). The place is ϑ₀(ε⁺(ϑ₁(ε_{Ω₂+1}))): two nested collapses and an ε-number on top, above ϑ₀(ε_{Ω₂+1}) and below three collapses. With a class D of longer blocks the same count gives the *index* of the place in D, not its size.

## 5. The lower bound for two collapses [Lean]

`RoadFoothillBaseTwo`, `RoadFoothillBaseTwoRule`. Closed terms: 0, th1 E s = ϑ₁(Ω₂·E + s), th0 E s = ϑ₀(ϑ₁(Ω₂·E + s)), E a sum of terms ω^{Ω₂·E′+s′}, s, s′ any labels.

> **`rule_two`.** Let D be any unbounded class of powers of ω, ≤₁ built over M_D, and let each block be *long*: beyond each point of the block there is a limit κ of powers in it that reaches every point of the block. If α ∈ D and α ≤₁ ∞, then all terms th0 E s have values in D below α, strictly increasing in the order of the terms.

- `base2`: M_D satisfies all conditions of the general theorem `two`, for every D. So these conditions are not empty.
- "Long" and "α ≤₁ ∞" are hypotheses. D = the uncountable cardinals satisfies both [hand]: in a block [ℵ_ξ, ℵ_{ξ+1}) take κ from the closed unbounded set of elementary submodels. For the canonical D the hypothesis "long" fails by the choice of d⁺, and the lower bound there is by hand.
- The theorem counts points of D below α. So it says something about the index of α in D, which is what matters when D is sparse.
- The last step, that the terms th0 E s have order type ϑ₀(ε_{Ω₂+1}), is by hand.

**n classes.** For D₁ ⊂ D₂ ⊂ … ⊂ D_{n−1} take n sorts of labels; sort i lies between the last points of D_{i−1} and of D_i below its code, is seen up to the next point of D_{i−1}, and is tied there. A point of D_i outside D_{i−1} lowers the sorts ≤ i and has the sorts > i tied, so its depth is n − i + 1: n for the first class, 1 for the powers in no class. The count of section 4, repeated from the inside, gives the value in the table. I have checked this only for n = 2; for larger n it is a sketch. The supremum over n is κ*.

## 6. What this says

- The number of collapses is the depth of the tie. It is the number of *classes of points that a loss cannot pass*, not the amount that is shown.
- y + x gets all collapses because there the tie is not kept inside a block: a power inside the name of a label has the same ties as the power it started from.
- **Open:** a rule read off normal forms, without a class, with place strictly between BH and κ*. The classes that a normal form shows (for instance ε-numbers, if "x = ω^x" counts) have short blocks, and this gives ϑ(ε_{Ω+2}) and similar values, but not two full collapses.
- **Open:** whether every rule y + lab(x, y) has one of the places ϑ₀(ε⁺(σ)), or κ*, or a small one.

**What could be wrong.** The two lowering statements in section 3 carry both upper bounds. The part to check first is that a sort-0 label is tied to nothing. I looked at: comparison with sort-1 labels in the same block (always "smaller", since the sort-0 label lies below the start of the block); the position of its code (free, and moved together with the label); the fact that a point is *no* code (this is why sort 0 is defined by the code alone and not by y: a code that shows nothing in its own block and something later would tie its label from below).


## For the log

26 December 2026, foothills T, first climb (lane E). **How many collapses: every n occurs, for rules that may use classes of powers.** (1) [Lean, `label_rule`, `rule_M`] Every rule p(x, y) = y + lab(x), y a power of ω, with codes for larger and larger labels has the closed terms of one collapse below each α ≤₁ ∞; the order type (Bachmann–Howard) is the last step, by hand. With the upper bound by hand, rule M has exactly this place, and in the class of rules y + t(x), t read off normal forms, there is a gap: the least α > ε₀ with α ≤₁ ∞ is at most ε₁ (all labels below ε₀; sketch) or at least the Bachmann–Howard ordinal. (2) [Lean, `two`, `rule_two`, `base2`] With a class D of powers with long blocks, and a second sort of labels that is tied only at the next point of D, the terms ϑ₀(ϑ₁(Ω₂·E + s)) lie below α. By hand, without a second reader: the place is ϑ₀ of the next ε-number after ϑ₁(ε_{Ω₂+1}) for the canonical class D, so two nested collapses and not three; it is ϑ(ε_{Ω+2}) if D is the class of ε-numbers, between one and two; n classes nested in one another give n + 1 collapses [sketch]. So "one tie gives all" is false. Open: a rule read off normal forms only, with two full collapses. Orders 2 and 3, labelled patterns, E and I not treated.
