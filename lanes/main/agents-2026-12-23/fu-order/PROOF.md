# Well-orders for all terms over c, g, h, k, f, and for the trees of KT(Σ)

24 December 2026 · Claude (Opus 5.6), subagent · claim `fu-order` · [by hand; tested by program `scratch/two.py`; not in Lean]

**Claim.** RCA₀ proves: (1) `fuSent` ⟺ no sequence in the system F of section 1 descends; (2) `ktSent` ⟺ no sequence in the system K of section 3 descends.

`fuSent`: Kruskal's theorem for all terms over c, g x, h x y, k x y, f x y z. `ktSent`: KT(Σ), Kruskal's theorem for the trees with four constants a₀…a₃ and four symbols b₀…b₃ with three places each (`KT 𝔐 sig4 sig4`).
References: "F 8.4" etc. are to `finite-paper/PROOF.md`, "SO" is `../swap-order/PROOF.md` (its two directions are in Lean for c, g, h, f), M_Γ is the system of `../nt-order/PROOF.md`. Expressions ⟨n;p,q;s⟩ with the comparator of F 2.3, all exponents 0; G(s) = ⟨0;seed,seed;s⟩. The comparator is a linear preorder on all expressions, also for stages that go down inside, with F 8.4 (parts) and F 8.6 (monotone).

## 1. The system F

> ⟨0;p,q;s⟩, ⟨1;seed,q;s⟩, ⟨2;seed,q;s⟩ **with any q in F**, ⟨3;seed,seed;s⟩.

M_Γ is the part with q ≤ Γ at stage 2 and without stage 3. In words F ends at φ(1,2,1,0); this reading is not used.
*What changes against `ntSent`:* there the second place of k holds labels, a class that is fixed beforehand; its length Γ bounds q. Now h and k are two symbols of the same kind. As long as f and one of them are there, the other gives any number of boxes with one free place, and q has no bound. While all three are there, only g and terms are used up: this is stage 3.

## 2. fuSent ⟺ no descent in F

**Lower side.** z = g c, L[] = c, L((a)::r) = f(I a, c, L r), I seed = z, and
> I⟨0;p,q;s⟩ = f(I p, I q, L s); I⟨1;seed,q;s⟩ = h(I q, f(z, I q, L s)); I⟨2;seed,q;s⟩ = k(I q, f(z, I q, L s)); I⟨3;seed,seed;s⟩ = g(f(z, z, L s)).

I u in I v ⟹ u ≤ v: SO, Lemma D. The stages 0 and 1 are the same, the last stage is as stage 2 there, and the new stage 2 is as stage 1 with k for h. Between two different symbols of h, k, g nothing goes in at the root, so a term goes into a part, and the parts are images of q′ ≤ v and of ⟨0;seed,q′;s′⟩ ≤ v. ∎

**Upper side.** [Written out completely in `../fu-upper/PROOF.md`; what follows is the sketch.] Names as in SO 2, with boxes c, g[p], h[p,q], k[p,q], f[p,q,r]. A_i, m(b), R as there. Kinds and values:

| Kind | In W | V(W) |
|---|---|---|
| 3 | f, h, k with free places only; A₁ empty | ⟨3; seed, seed; R⟩ |
| 2 | f and exactly one of h, k with free places only | ⟨2; seed, G(A₁); R⟩ |
| 1 | f with free places only, A₂ empty | ⟨1; seed, G(A₁); R⟩ |
| 0 | A₃ empty | ⟨0; G(A₂), G(A₁); R⟩ |

The first name W₀ (all places free) has no value. W₀/t is of kind 3, 2, 2, 0 for t = g, h, k, f. In kind 3 no box with one free place can come up again without h or k being lost. The step is SO, Lemma B: a term h or k that uses up its box with two free places lowers the stage by one and gives new boxes with one free place; their members are below V(W). f lowers the stage to 0. In all other steps the stage stays and (G(A₂), G(A₁), R) goes down lexicographically. ∎

## 3. The system K

> ⟨n;p,q;s⟩ **with n ≤ 3 and any p, q in K**; and three further members w_i = ⟨4;seed,seed;[seed, …, seed]⟩ with i atoms, i = 0, 1, 2.

F is a part of K. In words: without the w_i, K would end at φ(4,0,0,0); with them it ends at φ(4,0,0,3). This reading is not used.

## 4. KT(Σ) ⟺ no descent in K

**Lower side.** I seed = b₁(a₀,a₀,a₀), L[] = a₀, L((a)::r) = b₀(I a, a₀, L r), and
> **I⟨n;p,q;s⟩ = b_n(I p, I q, L s)** for n ≤ 3; I w_i = a_{i+1}.

I u in I v ⟹ u ≤ v: with four symbols no mark is needed. One induction on the right side, as SO, Lemma D.
 - Into a part of I v: u ≤ p′, u ≤ q′ or u ≤ an atom of s′, all ≤ v (F 8.4).
 - At the root b_n = b_{n′}: p ≤ p′, q ≤ q′, s ≤ s′, so u ≤ v (F 8.6).
 - Into a constant or into I seed: only that constant, or the seed. Each I u differs from a₀, so nothing goes at the root into b₀(I b, a₀, L r) but a sum.
 - Sums: L s into b₀(I p′, I q′, L s′) at the root gives a ≤ p′ < v for the first atom a, so s < [v]. Two sums as in SO. ∎

**Upper side.** Boxes a_i and b_j[p,q,r]. A name without a box without free places stands for the empty set. The kind of W is the number n of its boxes with three free places, 0 ≤ n ≤ 4.
> n ≤ 3: V(W) = **⟨n; G(A₂), G(A₁); R⟩**. n = 4: V(W) = w_{j−1}, where j is the number of constants in W.

The first name has n = 4, j = 4 and no value. In kind 4 all other boxes are constants. Steps:
 - t a constant: kind 4: j goes down, or the class becomes empty. n ≤ 3: R loses an atom.
 - t = b_j(x,y,z) in a box with three free places: n goes down by one. The new boxes have two free places and members below V(W).
 - In a box with 2, 1, 0 free places: A₂, or A₁, or R goes down, and only later ones get new members, all below V(W). ∎

*Why the w_i are needed.* The four constants are not comparable. The trees over three, two or one of them are proper parts of the class, still with all four symbols, and they come up as names inside boxes.
*The start.* A sequence of trees without a good pair contains each constant at most once. So it has a first tree that is no constant; begin there. Then the first value has n = 3.

## 5. What lies between

- All of M_Γ is below **κ₁ = ⟨2; seed, G([Γ,seed]); []⟩**, a member of F: at stage 2 because q ≤ Γ < G([Γ,seed]), at lower stages by induction on the parts, as `Ntg.ml_top` in Lean.
- All of F is below **κ₂ = ⟨3; seed, G([]); []⟩**, a member of K: at stage 3 because the second part is the seed, at lower stages by the same induction.

So both pairs are in the situation of `separation-full-2` and `nt-order`: second-order arithmetic on codes with transfinite induction along the shorter system, for all formulas, and heights in the longer one.

## 6. KT(Σ) is not a coding of `fuSent`

A coding would be a function from the trees of Σ to terms over c, g, h, k, f such that embedded images have embedded originals. If RCA₀ proved that a given function does this, it would derive fuSent ⟹ ktSent. By section 5 and the method above this is not expected to hold even in ACA₀ with induction for all formulas. The reason in one line: each symbol with three places raises the stage by one, and `fuSent` has one such symbol, KT(Σ) four.

## 7. Over RCA₀

As SO 4: the maps, W/t and V are given by recursion on finite objects, the lemmas are inductions for statements without set quantifiers.
