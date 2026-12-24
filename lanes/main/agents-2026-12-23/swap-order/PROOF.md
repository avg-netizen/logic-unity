# A well-order for the terms over c, g, h, f, with or without exchange in h

24 December 2026 · Claude (Opus 5.6), subagent · [proved in Lean: `fo_mo_iff_prv`, `sw_mo_iff_prv`, `fo_sw_iff_prv` in `RoadWeakBaseSwapOrdSen.lean`; tested by program: `scratch/circle.py`]

**Claim.** RCA₀ proves that these are equivalent: `foSent` (Kruskal's theorem for the terms over c, g x, h x y, f x y z), `swSent` (the same with the places of h exchangeable), and WO(M) for the system M below. References "F" are to `finite-paper/PROOF.md`. foSent ⟹ swSent is clear: an ordered embedding is one with exchange (`fo_sw_prv`).

## 1. The system M

An expression ⟨n;p,q;s⟩ of F 2.2, compared by cmp of F 2.3, can be read as φ(n,p,q,s) with four places. The canonical codes use only expressions whose stages do not fall from outside to inside. But cmp is a linear preorder on **all** expressions (F 8.5), decidable, with 8.4 (parts) and 8.6 (monotone). So nothing new has to be defined:

> **M** is the set of the expressions built from the seed by ⟨0;p,q;s⟩, ⟨1;seed,q;s⟩, ⟨2;seed,seed;s⟩, with p, q in M and s a sorted sum of terms (a,0), a in M.

WO(M): no infinite sequence in M descends in <. In words: φ(0,α,β,γ), φ(1,0,β,γ), φ(1,1,0,γ), so M ends at φ(1,1,1,0) [this reading of the type is not used]. M is a test, and RCA₀ proves that ≤ is linear on M up to ≡.
Write G(s) = ⟨0;seed,seed;s⟩, and a sum also as the multiset of its atoms.

## 2. WO(M) ⟹ foSent

E's proof (`../wo-kruskal-back/PROOF.md`) with one more symbol. *Names, S(W), W/t, Lemma A* are as there, with boxes g[p], h[p,q], f[p,q,r]; Lemma A does not depend on the symbols. W₀ = {g[free], h[free,free], f[free,free,free]}.

**Good names.** Let A_l be the multiset of m(b) = G({V(p) : p a name in a place of b}), b a box of W with l free places. W is *good* if each name in it is good and one of these holds:
 (0) A₃ is empty;
 (1) A₃ has one member, A₂ is empty;
 (2) A₃ and A₂ have one member each, A₁ is empty.
**Values.** With R = A₀ + {seed}: V(W) = ⟨0; G(A₂), G(A₁); R⟩, ⟨1; seed, G(A₁); R⟩, ⟨2; seed, seed; R⟩ in the cases 0, 1, 2. So V(W) ∈ M.

*This is the answer to the place where E's argument stops.* E needs "with f[free,free,free] no box with two or one free places", since the codes have only φ(1,0,0,γ) for such names. Here h[free,free] stands beside it, then the boxes h[p,free], h[free,q]. The values φ(1,1,0,γ) and φ(1,0,β,γ) serve for this. Two boxes with two free places beside f[free,free,free], or one with two and one with one, never occur after the first step: g[free] is used up, or h[free,free] is, or f[free,free,free] is.

**Facts.** (a) If a multiset s′ comes from s by replacing one member by finitely many smaller ones, then G(s′) < G(s) and s′ < s.
(b) If all v_i < V(W), then G({v_i}) < V(W). For the stage of V(W) is above 0, or its p is G(A₂) > seed; and seed, the v_i are < V(W); so the scan that decides is <.
(c) If p is a name in W, V(p) < V(W); and m(b) < V(W) for each box b with at most two free places that is counted in V(W). For V(p) ≤ m(b) (F 8.4), and m(b) is an atom of G(A₂), of G(A₁) or of R. The first two are parts p, q of V(W); q ≡ V(W) only if R = [], but R has the atom seed. An atom a of R is ≡ V(W) only if R = [(a,0)] (F 8.2 (ii)); but R contains the seed besides, or a = seed. In case 2 the box h[free,free] is not counted; it holds no names.
(d) V′ < V if (stage, p, q, s) of V′ is lexicographically below that of V and p, q and the atoms of the sum of V′ are < V. If only the sums differ, this last condition is not needed. (F 2.3.)

**Lemma B.** *If W is good and t ∈ S(W), t ≠ c, then W/t is good and V(W/t) < V(W).* Induction on t, for all W. Let B be the box that is replaced, l the number of its free places.
A new box for a place with a name p has l free places again, and its m is < m(B), since V(p/t_i) < V(p) by the hypothesis. A new box for a free place has l−1 free places; its names have values < V(W) (by (c), and V(W/t_i) < V(W) by the hypothesis), so its m is < V(W) by (b).
 * l = 0: only A₀ changes; R gets smaller by (a). The case stays.
 * l = 1 (case 0 or 1): A₁ gets smaller, A₀ gets new members < V(W). The case stays; (a), (b), (d).
 * l = 2, case 0: A₂ gets smaller, A₁ gets new members. Case 0; (d).
 * l = 2, case 2: B = h[free,free] holds no name; A₂ becomes empty, A₁ gets one or two members: case 1. The stage falls from 2 to 1; (d).
 * l = 3 (case 1 or 2): B holds no name; A₃ becomes empty: case 0. The stage falls to 0; (d).
The new names W/t_i and p/t_i are good by the hypothesis. ∎

**Lemma C.** *If t ≠ c, then W₀/t is good.* Induction on t. The new names are W₀/t_i, good by the hypothesis. t = g x: case 2 (h[free,free] and f[free,free,free] stay, g[free] is gone). t = h x y: case 1. t = f x y z: case 0. ∎

**End.** Let (t_n) be a sequence without i < j and t_i ⊴ t_j. As in E's section 7, W_{n+1} = W_n/t_n is defined for all n, and V(W₁) > V(W₂) > … is a sequence in M. ∎

## 3. swSent ⟹ WO(M)

Let z = g(c). The map I into the terms, and L for sums:

> I(seed) = z; I⟨0;p,q;s⟩ = f(I p, I q, L s);
> I⟨1;seed,q;s⟩ = h(I q, I⟨0;seed,q;s⟩) = h(I q, f(z, I q, L s));
> I⟨2;seed,seed;s⟩ = g(I⟨0;seed,seed;s⟩) = g(f(z, z, L s));
> L [] = c; L((a,0)::r) = f(I a, c, L r).

**The point.** At stage 1 the first place of h repeats q. This does two things. It is the mark against the exchange: if the places are exchanged, then I⟨0;seed,q;s⟩ goes into I q′, which makes q small against q′. And it replaces the raise: without it (g in place of h, one place) the map is false [computation: control `noh`], since f(z, I q, L s) can go into L s′ while q > q′.

**Lemma D.** Let ⊴ be the embedding with exchange in h. For u, v in M, and s, t sorted sums over M:
 (A) I u ⊴ I v ⇒ u ≤ v; (B) I u ⊴ L t ⇒ t ≠ [] and u ≤ the first atom of t;
 (C) L s ⊴ I v ⇒ s ≤ [(v,0)]; (D) L s ⊴ L t ⇒ s ≤ t.
*One induction on the right side* (v or t), for all u, s. For v = ⟨n;p,q;s⟩ with n ≥ 1 let v₀ = ⟨0;p,q;s⟩; its code is smaller, it is in M, and v₀ ≤ v (F 8.6). So the hypothesis holds for v₀, too. The seed and [] are clear on the left side. For u ≠ seed, I u contains f, so it does not go into z or c; L s for s ≠ [] neither.

(A), v = ⟨0;p′,q′;s′⟩. Into a component: by the hypothesis u ≤ p′, u ≤ q′, or u ≤ the first atom of s′; all are ≤ v (F 8.4). Componentwise: then I u begins with f, so u has stage 0; p ≤ p′, q ≤ q′, s ≤ s′, and F 8.6.
(A), v = ⟨1;seed,q′;s′⟩, I v = h(I q′, I v₀). Into a component: u ≤ q′ ≤ v or u ≤ v₀ ≤ v. Else u = ⟨1;seed,q;s⟩, with u₀ = ⟨0;seed,q;s⟩.
 * *Straight:* I q ⊴ I q′ and I u₀ ⊴ f(z, I q′, L s′). So q ≤ q′. The second: into z impossible; into I q′: u₀ ≤ q′, see (+); into L s′: u₀ ≤ b, the first atom of s′, so s ≤ [(u₀,0)] ≤ [(b,0)] ≤ s′, and u ≤ v by F 8.6; componentwise: s ≤ s′, and F 8.6.
 * *Exchanged:* I u₀ ⊴ I q′, so u₀ ≤ q′, (+).
 * (+) *u₀ ≤ q′ gives u ≤ v.* q ≤ u₀ ≤ q′ and s ≤ [(u₀,0)] ≤ [(q′,0)] (F 8.4). If q ≡ q′, then q ≡ u₀, so s = [] (F 8.4) and s ≤ s′; F 8.6. If q < q′: cmp(u,v) = s₃(u;v) = cmp(s,[(v,0)]), and s ≤ [(q′,0)] ≤ [(v,0)].
(A), v = ⟨2;seed,seed;s′⟩, I v = g(I v₀). I u ⊴ I v₀: u ≤ v₀ ≤ v. Else u = ⟨2;seed,seed;s⟩ and I u₀ ⊴ I v₀, so u₀ ≤ v₀. The stages, p and q of u₀ and v₀ agree, so s ≤ s′ and u ≤ v.
(B), t = (b,0)::r, L t = f(I b, c, L r). Into I b: u ≤ b. Into c: no. Into L r: u ≤ the first atom of r, which is ≤ b, as t is sorted. Componentwise: u has stage 0 and I q ⊴ c; no.
(C), s = (a,0)::r, L s = f(I a, c, L r). v = ⟨0;p′,q′;s′⟩, into a component: s ≤ [(p′,0)], s ≤ [(q′,0)], or s ≤ s′; all ≤ [(v,0)]. Componentwise: a ≤ p′ < v, so s < [(v,0)]. Stage 1: L s begins with f, so it goes into I q′ or I v₀; stage 2: into I v₀. Then s ≤ [(q′,0)] or s ≤ [(v₀,0)], both ≤ [(v,0)].
(D), t = (b,0)::r′. Into I b: by (C) s ≤ [(b,0)] ≤ t. Into c: no. Into L r′: s ≤ r′ < t (F 9.1). Componentwise: a ≤ b, r ≤ r′, so s ≤ t. ∎

**End.** A sequence in M with v_{n+1} < v_n for all n gives the sequence I(v_n) of terms; swSent gives i < j with I(v_i) ⊴ I(v_j), so v_i ≤ v_j, against v_j < v_i. ∎

## 4. Over RCA₀

M, cmp, I, L, S, W/t, V are primitive recursive. Lemma D is an induction for "for all u, s: test"; Lemmas A, B, C likewise. The two sequences of terms and of expressions exist by Δ⁰₁-comprehension. No bound on sizes is used.

**In the Lean version** each symbol has three places, c in the ones it does not use; so the boxes of g and h hold the empty name ∅ there, and m(b) has V(∅) as further atoms. V(∅) is the least value (`V0_le`), so in case 2 a smaller A₂ is still empty (`A2_ge`).

## 5. What this does not say

Nothing on covcSent or ntSent. The reading of M as the ordinals below φ(1,1,1,0) is not proved here and not needed.
