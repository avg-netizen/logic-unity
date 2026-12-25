# The well-order of Kruskal's theorem for the terms behind all recognized tapes

24 December 2026 · Claude (Opus 5.6), subagent · claim `nt-order`

**Claim.** RCA₀ proves: `ntSent` ⟺ no sequence in the system M_Γ of section 1 descends (`mgSent`).
The direction ⟹ is proved in Lean (`Uni.nt_mg`). The direction ⟸ is by hand, tested by program (`scratch/sys_g.py`, `upper_g.py`).

`ntSent`: each sequence of terms over c, g x, h x y, k x b, f x y z, where b is a *label*, a term over c, h, k, has i < j with t_i embedded in t_j. References: "F" is `finite-paper/PROOF.md`, "SO" is `../swap-order/PROOF.md`, "CO" is `../cover-order/PROOF.md`.

## 1. The system M_Γ

Expressions ⟨n;p,q;s⟩ with the comparator of F 2.3, all exponents 0; G(s) = ⟨0;seed,seed;s⟩. **Γ = ⟨0; G([]), seed; []⟩.**

> **M_Γ** is built from the seed by ⟨0;p,q;s⟩, ⟨1;seed,q;s⟩ and **⟨2;seed,q;s⟩ with q ≤ Γ**.

M_ℓ of CO is the same with ℓ = ⟨0;seed,Ω;[]⟩ in place of Γ, and ℓ < Γ.
*Below Γ:* the seed and the ⟨0;seed,q;s⟩ with q and all atoms of s below Γ [Lean `Ntg.el_ne`].
In words: ⟨0;seed,q;s⟩ is φ(q,s), Γ is Γ₀, and M_Γ ends at φ(1,1,Γ₀+1,0). This reading is not used.

## 2. ntSent ⟹ no descent in M_Γ [Lean]

**Labels.** ρ(seed) = c, ρ⟨0;seed,q;s⟩ = k(ρ q, σ s); σ[] = c, σ((a)::r) = h(ρ a, σ r).
**Lemma 1** (`Rg_refl`). ρu in ρv ⟹ u ≤ v. One induction on the right side, with the three statements for sums as in SO, Lemma D. At the root of k: q ≤ q′ and s ≤ s′, so F 8.6. Into ρq′ or σs′: u ≤ q′ ≤ v, or u ≤ the first atom of s′ ≤ v. ∎

**The map**, z = g c: as in SO 3 at the stages 0 and 1, and
> I⟨2;seed,q;s⟩ = g(f(z,z,L s)) if q ≡ Γ; k(f(z,z,L s), ρ q) if q < Γ.

**Lemma 2** (`Qg_refl`). I u in I v ⟹ u ≤ v. As CO, Lemma 10. Each I u, and each L s with s ≠ [], contains g or f; a label contains neither, so nothing goes into a label. ∎
A descending sequence in M_Γ would give a sequence of terms without a good pair.

*Why the canonical codes give only ℓ:* there the label is an exponent, and k(x, b) stands with a tail whose length depends on b. Here a label is any term over two symbols with two places, without a tail.

## 3. The labels are ranked below Γ [by hand]

Ranked sets, v, ⊕, φ₀, φ₁ as in CO, section 3; φ_q(s) = ⟨0;seed,q;s⟩. The empty set has v = [], a set with one element v = [seed].

**The sets T(A,C)**, A and C ranked: the trees over one symbol b(x,y), symbols a(x) with label a in A, constants in C, ordered by embedding, with ≤ on A and C. Value
> v(T(A,C)) = φ_{G(v(A) ⊕ seed)}( v(C) ⊕ seed ), and [] if C is empty.

**Lemma 3.** T(A,C) is ranked. *Proof.* By induction on t, for all A, C. Let x in T(A,C), t not in x.
 - t = c₀ in C: all constants of x are in C/c₀. T/t = T(A, C/c₀). The argument goes down.
 - t = a₀(t₁): take the outermost nodes a(y) of x with t₁ not in y as constants (a,y); y is in T/t₁. For all nodes a(y) above them, a₀ ≰ a. T/t = T(A/a₀, C + A × T/t₁). The index goes down. The new argument is below v(T): the atoms of v(A) are below the index, v(T/t₁) < v(T) by induction, and v(T) is closed under ⊕ and φ₀.
 - t = b(t₁,t₂): for each node b(y,z) of x, t₁ is not in y or t₂ is not in z. Go down from the root: at a(y) into y; at b(y,z) into z with the letter y in T/t₁, or into y with the letter z in T/t₂. So x is a word over A + T/t₁ + T/t₂ and a constant at the end. T/t = (A + T/t₁ + T/t₂)* × C. Its value is made by φ₀, φ₁, ⊕ from values below v(T), and the index of v(T) is above G([]); so it is below v(T).
 If the codes of x, x′ are in order, then x is embedded in x′: a letter goes to a letter of the same kind that is at least as large, and the rest into the rest. ∎

**Lemma 4.** The set Lab of the labels is ranked, with v(Lab) = Γ. *Proof.* Lab/c is empty. Let t = h(t₁,t₂) (for k the same). As above, each node h(y,z) of x becomes a node with one place and the label y in Lab/t₁ or z in Lab/t₂, and k keeps its two places: Lab/t = T(Lab/t₁ + Lab/t₂, {c}). By induction the values of Lab/t₁, Lab/t₂ are below Γ, so also that of Lab/t. ∎

[`sys_g.py`: 724 steps in sequences of up to 5 labels, all down, all values below Γ; 29,026 elements, none lost; 141,200 pairs, the order of the codes always implies the embedding.]

## 4. No descent in M_Γ ⟹ ntSent [by hand]

Names as in CO 4, without tails: boxes c, g[p], h[p,q], f[p,q,r], k[p;L], where L is Lab or one of the sets Lab/b/b′… A place is free (∗) or a name. W₀ = {c, g[∗], h[∗,∗], f[∗,∗,∗], k[∗;Lab]}.
**Good names** have good names in their places and are of one of three kinds:
 (2) f[∗,∗,∗] and h[∗,∗] are in W; the boxes with one free place are at most g[∗] and one k[∗;L]; not both g[∗] and L = Lab;
 (1) f[∗,∗,∗] is in W, no box has two free places;
 (0) no box has three free places.
**Members.** m(b) = G([V(p) : p a name in b]); for k[p;L] with v(L) added, for k[∗;L]: G(v(L) ⊕ seed). A_i = all members of boxes with i free places, R = A₀ + {seed}.
**Values.** ⟨0; G(A₂), G(A₁); R⟩, ⟨1; seed, G(A₁); R⟩, ⟨2; seed, q; R⟩ in the kinds 0, 1, 2, where q = Γ if L = Lab (then g[∗] is not in W), else q = G(v(L) ⊕ seed) if g[∗] is in W and q = G(v(L)) if not; v(L) is [] if there is no box k[∗;L]. So q ≤ Γ and V(W) is in M_Γ.

**W/t:** W/c is empty. For t = g, f, h: each box that contains t is replaced by the boxes with one place p changed to p/x, for a free place W/x. For t = k(x,b): k[p;L] is replaced by **k[p; L/b] and k[p/x; L]**. Clearly each term of W in which t is not embedded is in W/t.

**Lemma 5.** *W good (or W₀), t ∈ W, t ≠ c ⟹ W/t is good and, for W ≠ W₀, V(W/t) < V(W).* Induction on t, for all W; facts (a) to (d) of SO 2 hold as there, since Γ and the atoms of v(L) are below each value of stage 1 or 2, and in kind 0 below V(W) if v(L) is counted in it.
 - Kinds 0 and 1: as SO, Lemma B. New for k[∗;L]: the member G(v(L) ⊕ seed) of A₁ becomes G(v(L/b) ⊕ seed), and A₀ gets G([V(W/x)] ⊕ v(L)), which is below V(W) by (b). For k[p;L]: two smaller members for one.
 - Kind 2. f: kind 0. h: kind 1. A box without free place: R gets smaller. g x in g[∗]: q falls from G(v(L) ⊕ seed) to G(v(L)); from W₀ one gets q = Γ. k(x,b) in k[∗;L]: q falls, since v(L/b) < v(L); from W₀ one gets q = G(v(Lab/b) ⊕ seed) < Γ. The new members of R are below V(W) by (b). ∎
[`upper_g.py`: 900 steps in sequences of up to 6 terms, all down, all values in M_Γ; 71,547 allowed terms, none lost.]

**End** as in CO 4: a sequence of terms without a good pair would give a descending sequence V(W₁) > V(W₂) > … in M_Γ. (The term c can only be the last one.) ∎

## 5. Over RCA₀

As CO 7: names, ranked sets and values have finite descriptions; X/t and W/t are given by recursion on t; the lemmas are inductions for statements without set quantifiers. No bound on sizes is used.

## 6. The separation from the covering of the canonical codes

By CO, `covcSent` ⟺ no descent in M_ℓ (`mlSent`) [⟹ Lean `covc_ml`; ⟸ by hand]. In M_Γ all of M_ℓ lies below κ = ⟨2; seed, G([ℓ,seed]); []⟩ [Lean `ml_top`, `ml_kap`], and M_ℓ is an initial part [Lean `ml_initial`]. This is the situation of `separation-full-2`, with M_ℓ for M and M_Γ for M_ℓ: second-order arithmetic on codes with transfinite induction along M_ℓ, for all formulas, and heights in M_Γ. So:
 (a) ACA₀ with induction for all formulas does not derive mlSent ⟹ ntSent [Lean `Gts.SepKG.full`];
 (b) if RCA₀ derives mlSent ⟹ covcSent, that system does not derive covcSent ⟹ ntSent [Lean `Gts.SepKG.full_covc`]; the hypothesis is by hand (CO).
