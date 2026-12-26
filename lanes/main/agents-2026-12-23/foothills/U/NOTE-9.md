# Region U, tenth climb: ties without a collapse (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [sketch]. *Place* = the least point that reaches everything; BH = ϑ(ε_{Ω+1}); ε⁺(σ) = the next ε-number after σ; ℓ, D(x), T(x, s) as in `NOTE-8.md`; rules M and M_D as in regions L and T.

**Answer.** Tie and collapse can be separated, and further than asked. For *every* class D of powers whose blocks contain two powers, T occurs beyond every point below the place [Lean]. So T does not see how much a tie gives:

| Rule | T below the place | Place | Grade of the place |
|---|---|---|---|
| B_D, D = {ω^(ω·λ)}: nothing is shown but the tie | beyond every point | **≤ ε₁, no collapse at all** | hand |
| M_D, D = {ω^(ω^ξ)} | beyond every point | **BH, one collapse** | hand, `../T/NOTE.md`, section 4 |
| M_D, D = the ε-numbers | beyond every point | ϑ(ε_{Ω+2}) | hand, there |
| M_D, D with long blocks | beyond every point | two collapses | upper bound hand, terms below it Lean, there |

Lane E had already said that a tie alone does not raise the place (the row with ω^(ω^ξ)). New here are the proof that points which stop exactly at the tie do occur, for all D at once, and the first row.

## 1. Ties occur everywhere [Lean]

`RoadFoothillsTies`. A rule z = y + lab(x, y), y a power, *ties blocks* of D (`Tying`) if a point y of D shows a mark, and shows each power x of the last block before it as the label x, and powers x are shown nowhere else. At all other x the rule is free.

> **`tie`.** Let α ∈ D reach everything, and let its block contain a second power. Then beyond every point below α there are c < α in D, the next point e of D, and a power q with c < q < e, such that c reaches e + q, but not e + q + 1, and q does not reach q + 1.

So T(c, q) holds. *Proof.* Let c be the least point of D after a given β that reaches e + q for some power q of its block; α is one. If c reached e + q + 1, copy 1, c, c + 1, q, e, e + 1, e + c, e + q below c, above β. The marks show that c′ and e′ are in D; the value e + c shows that c′ is a power of the *last* block before e′; so c′ is a smaller example. So c stops there. If q reached q + 1, there would be a smaller power q′ with c < q′ < q, and c would stop at e + q′. ∎

Instances: `tying_two` for M_D, any D ⊆ powers; `tying_bare` for B_D.

## 2. A tie without any collapse

B_D: lab(x, y) = x if x is a power, y ∈ D and no point of D lies strictly between; lab(1, y) = 1 for y ∈ D; else 0. Take D = {d_λ = ω^(ω·λ) : λ ≥ 1}.

> **Theorem 1** [hand]. The place for B_D is at most ε₁, and T occurs beyond every point below it.

*Proof.* Inside [d_k, d_{k+1}) call the powers and the values *distinguished*.
- *They reach nothing further*, if d_k is not a limit of D: the last power before z, or x and y with z = p(x, y), are parameters and fix z. For z = d_{k+1} the mark of a point of D cannot be copied between d_k and d_{k+1}.
- *Free points* between two neighbouring distinguished points p, p⁺ have the relation of the order alone, cut off at p⁺.
- So take the blocks e_μ = d_{ω·μ}. Such a point shows only its mark, so the rule joins no points of different blocks [e_μ, e_{μ+1}), except that powers can be recognized. All blocks have the same tame points: for each of the ω·ω distinguished points the free points at positions below ε₀·ω^ω. Finite sets are lowered into them as in `../L/NOTE-7.md`, Theorem 1. Their type τ is below ε₁.
- The block lemma of `../L/NOTE-7.md`, section 1, gives that e_{ε₁} = ε₁ reaches everything.
For the second part: the place α is in D, since D is closed and marks of later points of D are copied below α; and α·ω is in its block. Now `tie`. ∎

**So D is fooled, too.** In B_D the point c of `tie` reaches e + q > c·2, and it does not reach everything. So "some x > 0 reaches its double" is true, with a place ≤ ε₁. The colour D shows a collapse only against *bare stretches of fixed length*, as in the theorem of `NOTE-7.md`. If the base itself supplies long blocks that contain nothing new, x·2 is no hard thing to reach. Both D and T compare *lengths*; a collapse needs *new names* (and names that last, see `NOTE-10.md`). In M every a < x is shown behind x, in B_D only the labels of the last block.

*Correction.* `NOTE-7.md` and `NOTE-8.md` are right for the bases that they name. The sentences Φₙ of `NOTE-8.md` do not measure strength over arbitrary rules: Φ₂ is true for B_D.

## 3. What one tie needs in order to give more

Let M_D be the rule with labels of sort 0, seen for ever, and of sort 1, tied at the next point of D. By the count of `../T/NOTE.md`, section 4, the place is ϑ₀(ε⁺(σ)), σ = the next point of D above Ω, for D given by a uniform description.

> **Theorem 2** [hand, on that count]. If c⁺ < ε⁺(c) for the next point c⁺ of D after c, read over c = Ω, the place is exactly BH. Otherwise it is at least ϑ(ε_{Ω+2}). Nothing lies between.

*Proof.* If Ω < σ < ε_{Ω+1}, then ε⁺(σ) = ε_{Ω+1}. If σ ≥ ε_{Ω+1}, then ε⁺(σ) ≥ ε_{Ω+2}. ∎

*Why.* A tie makes the stretch of new positions behind c longer: from c to c⁺. The recursion over a point with a stretch of length σ runs through ε⁺(σ) losses anyway (`NOTE-6.md`, Theorem 2). A longer stretch counts only if it passes the next ε-number. D = the ε-numbers is the least case, and it gives one ε-number more, not a second collapse. A second collapse needs blocks that are closed under the names which M itself makes.

**So "T occurs ⇒ beyond BH" needs two hypotheses, and neither can be left out:**
1. *labels beyond every bound that are seen for ever* (without them: B_D, ≤ ε₁);
2. *blocks that reach the next ε-number* (without them: D = {ω^(ω^ξ)}, BH).

I have this only within the class M_D. For arbitrary rules y + lab(x, y) I do not know a proof.

**Longer chains do not help** [sketch]. Take nested classes with short blocks, D_i = the points given by towers of i + 1 letters ω over ξ. All next points above Ω lie below ε_{Ω+1}. So by the same count the place should stay BH, while T-chains of n − 1 steps occur for n − 1 classes. So the length of T-chains is only an upper guide: without a tie of depth n − 1 the n collapses do not arise in these rules, but the ties do not guarantee them.

## 4. Labels that do not depend on y

All examples above close a window: a label is seen at the next point of D and never again. Let now lab(x) depend on x alone.

- *Bounded ties are harmless* [sketch]: take lab(x) = x for x < η, and M beyond η, with η < BH. Below η there are ties as for sums; beyond η the labels < η are constants. The place stays BH.
- *Ties beyond every point:* in all examples of region L the place is then at least κ*. I found neither a proof nor a counterexample. A proof would have to turn "x stops at the label s ≥ x" into a finite pattern that also holds for points which reach everything. For uncountably many such x at once this is impossible: by Fodor's lemma two of them would have the same pattern over the same parameters, and one would be a copy for the other.

## 5. What could be wrong

Section 1 is Lean. Theorem 1: the lowering of free points is taken from region L; for this rule all other relations are known explicitly, so I regard it as the safest of the hand proofs here. Theorem 2 is as good as lane E's count.

## 6. Next

1. **Rules y + lab(x) with ties beyond every point: is the place always at least κ*?** (middle; section 4)
2. **New names instead of lengths** (middle). *Answered in `NOTE-10.md`: N fails, too; codes that last suffice.* Replace D(x) by N(x): "every a < x is the label of some value that x reaches". It fails for B_D and holds for M. Does N count correctly, and is the theory with N decidable? It is again a colour, computed by the run.
3. **Theorem 1 in Lean** (near): the block lemma for a rule where all relations inside a block are known.

## For the log

26 December 2026, foothills U, tenth climb (lane F). **Ties and collapses are separate.** For every class D of powers with blocks of at least two powers, and every rule that ties blocks of D, points that stop exactly at a later power of their own reach occur beyond every point below the place [Lean, `tie`]. The rule that shows nothing but such ties, for D = {ω^(ω·λ)}, has a place ≤ ε₁ [hand]. Within the rules M_D the place is Bachmann–Howard if the blocks end before the next ε-number, and at least ϑ(ε_{Ω+2}) otherwise [hand, on the count of `foothills/T/NOTE.md`]. The relation T and the colour "reaches its double" therefore measure lengths, not strength, unless the base is restricted. Orders 2 and 3, labelled patterns, E and I not treated.
