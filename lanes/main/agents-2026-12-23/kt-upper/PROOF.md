# KT(Σ) is equivalent to the well-order of K⁺, the system K with its three members w₀, w₁, w₂

25 December 2026 · Claude (Opus 5.6), subagent · claim `kt-upper` · [proved in Lean, `Uni.kt_iff_kp`, see `NOTE.md`; each lemma tested by program, `scratch/upper_k.py`; no second reader yet]

**Theorem.** RCA₀ proves: KT(Σ) ⟺ no sequence in K⁺ descends.

KT(Σ), in Lean `ktSent`: each sequence of trees over Σ has i < j with t_i embedded in t_j. Σ has four constants a₀…a₃ and four symbols b₀…b₃ with three places each. Expressions, comparator, G(s) = ⟨0;seed,seed;s⟩, "s < [v]" and the facts (a) to (d) are as in `../fu-upper/PROOF.md`, section 1. "F 8.4" etc. are to `finite-paper/PROOF.md`.

## 1. Two systems, and which one is needed

> **K** (Lean: `Kto.Kk`, `kkSent`): the seed and ⟨n;p,q;s⟩ with n ≤ 3, p, q and the atoms of s in K.
> **K⁺**: the same clauses, and three further members **w_i = ⟨4;seed,seed;[seed,…,seed]⟩ with i atoms, i = 0, 1, 2**. They may stand in all places p, q and in s.

**The three members are needed for this proof.** Take t = b₀(a₃,x,y). The trees in which t is not embedded include all b₀(u,∗,∗) with a₃ not in u. So "all trees over a₀, a₁, a₂, with all four symbols" stands inside a box, and it needs a value. That class still has all four symbols with free places. Its value must be above the values of all classes that lack one symbol, that is, above all values of stage 3: this is w₂. The classes over two and one constants give w₁ and w₀.

**For the short K the equivalence fails over ACA₀ with induction for all formulas** [Lean, `Gts.OrdCG.full`; no second reader yet]. All of K lies below w₀ (`Ktp.kk_w0`): induction on the expression; for ⟨n;p,q;s⟩, n ≤ 3, all parts are below w₀, so (d1) decides. So K and K⁺ are related as F and K are, and as M_Γ and F are (`Gts.OrdAG.full`, `Gts.OrdBG.full`), and the method of those modules applies: this theory derives neither the well-order of K⁺ nor KT(Σ) from the well-order of K. So w₀, w₁, w₂ cannot all be left out. Whether w₀ alone, or w₀ and w₁, would be enough is not known. Nothing below uses this paragraph.

## 2. KT(Σ) ⟹ no descent in K⁺

> I seed = **b₁(a₀,a₀,a₀)**, **I w_i = a_{i+1}**, I⟨n;p,q;s⟩ = b_n(I p, I q, L s) for n ≤ 3; L [] = a₀, L((a)::r) = b₀(I a, a₀, L r).

The map of `Uni.kt_kk_prv` has I seed = a₁. That cannot stay: a₁ is needed for w₀. [Computation: with a₁ for both, 635 false embeddings.]

**Lemma 1.** For u, v in K⁺ and sorted sums s, t over K⁺:
(A) I u ⊴ I v ⟹ u ≤ v. (B) I u ⊴ L t ⟹ t ≠ [] and u ≤ the first atom of t. (C) L s ⊴ I v ⟹ s ≤ [v]. (D) L s ⊴ L t ⟹ s ≤ t.
One induction on the right side, for all left sides. First: I u is never a₀, and L s is a₀ only for s = []; so (0) I u ⋬ a₀, and L s ⋬ a_i for s ≠ [].

(A) u = seed: clear. Let u ≠ seed.
 - v = seed. Into a₀: no, (0). At the root: u is no w_i, as that is a constant; so u = ⟨1;p,q;s⟩ and I p ⊴ a₀, against (0).
 - v = w_i. Then I u = a_{i+1}. For u = ⟨n;p,q;s⟩ I u is no constant, so u is a w_j with j = i.
 - v = ⟨n′;p′,q′;s′⟩. Into a part: u ≤ p′, u ≤ q′ or u ≤ the first atom of s′, all ≤ v (F 8.4). At the root (only if u is no w_i): n = n′, p ≤ p′, q ≤ q′, s ≤ s′, so u ≤ v (F 8.6).
(B) t = []: against (0). t = (b)::r, L t = b₀(I b, a₀, L r). u = seed: clear. Into I b: u ≤ b. Into a₀: no. Into L r: u ≤ the first atom of r ≤ b. At the root (u no w_i, no seed): I q ⊴ a₀, no.
(C) s = []: clear. s = (a)::r. v = seed: into a₀: no; at the root: b₀ is not b₁. v = w_i: no, (0). v = ⟨n′;p′,q′;s′⟩: into a part: s ≤ [p′], s ≤ [q′] or s ≤ s′, all ≤ [v]. At the root: I a ⊴ I p′, so a ≤ p′ < v and s < [v].
(D) s = []: clear. t = []: no, (0). t = (b)::r′: into I b: s ≤ [b] ≤ t. Into a₀: no. Into L r′: s ≤ r′ < t. At the root: a ≤ b, r ≤ r′, so s ≤ t. ∎

A descending sequence (v_n) in K⁺ gives trees I(v_n); a good pair i < j gives v_i ≤ v_j, against v_j < v_i. ∎

## 3. Names

A **name** W is a finite list of boxes. A box is a constant a_i, or (b_j; e₁,e₂,e₃) where each place e_i is **free** (∗) or a name. S(W): a_i ∈ S(W) iff the box a_i is in W; b_j(t₁,t₂,t₃) ∈ S(W) iff W has a box (b_j; e₁,e₂,e₃) with t_i ∈ S(e_i) for all i, where S(∗) = S(W). *Against `fu-upper`:* no constant is in all S(W); S(W) can be empty; no symbol has unused places.
> **W₀** = { a₀, a₁, a₂, a₃, (b₀;∗,∗,∗), …, (b₃;∗,∗,∗) }.

**Lemma 2.** S(W₀) contains all trees over Σ. *Induction on t.* ∎

**W/t** for t ∈ S(W): take the first box B that contains t (a constant contains itself).
 - t = a_i: B is taken away.
 - t = b_j(t₁,t₂,t₃): B = (b_j; e₁,e₂,e₃) is replaced by B₁, B₂, B₃; B_i is B with e_i/t_i for e_i, where ∗/t_i = W/t_i.

**Lemma A.** *If t, s ∈ S(W) and t is not embedded in s, then s ∈ S(W/t).* Induction on t, for all W, s; for given t, W induction on s.
s = a_i: then t ≠ a_i, so the box a_i is not the one that is replaced: if t is a constant it is another one, and if t is a node, B is no constant.
s = b_j(s₁,s₂,s₃), b a box of W that contains it. For a free place e_i of b, s_i ∈ S(W/t) by the hypothesis on s. (∗∗) If b stays, it contains s in W/t. Else b = B, so t is a node with the same symbol, and there is an i with t_i ⋬ s_i. Both are in S(e_i) or S(W). By the hypothesis on t_i, s_i ∈ S(e_i/t_i). So B_i contains s, with (∗∗) for the other places. ∎

## 4. Values

For a box b with a symbol, m(b) = G([V(p) : p a name in a place of b]); for a constant, m = G[]. For i ≤ 2, A_i(W) = the multiset of m(b) for the boxes with exactly i free places; the constants count for i = 0; A₀ has one more atom, the seed. **n(W)** = number of boxes with three free places, **j(W)** = number of constants.

| | V(W) |
|---|---|
| n(W) ≤ 3 | ⟨n(W); G(A₂), G(A₁); A₀⟩ |
| n(W) ≥ 4 | ω(j(W)), where ω(0) = seed, ω(1) = w₀, ω(2) = w₁, ω(j) = w₂ for j ≥ 3 |

So V(W) ∈ K⁺ for each name W, by induction on W.

**Good names:** all names in places are good; n(W) ≤ 4; and if n(W) = 4, then W has only constants and boxes with three free places, and j(W) ≤ 3.
No condition is needed for n(W) ≤ 3: G(A₂), G(A₁) have their places at each stage. This is why K is simpler than F.

**Lemma 3.** (3a) If W has only constants and boxes with three free places, and S(W) is not empty, then W has a constant. (3b) If W is good, and j(W) ≥ 1 in the case n(W) = 4, then A_k(W) < [V(W)] for k = 0, 1, 2.
*Proof.* (3a) Induction on t ∈ S(W). A constant t is a box of W. If t = b_j(t₁,…), its box has only free places, so t₁ ∈ S(W).
(3b) Let v = V(W). n(W) ≤ 3: k = 2: G(A₂) = p < v by (c), so A₂ < [v] by (b), which applies as p ≠ seed. k = 1: q = G(A₁) ≤ v, and ≡ only if A₀ = [], which is false; (b). k = 0: A₀ ≤ [v] by (c), and ≡ only if A₀ has one atom, ≡ v; but the seed is an atom of A₀ and v is not the seed. n(W) = 4: A₂ = A₁ = []; the atoms of A₀ are the seed and G[], both below w_i, as [] < [w_i] and the stage is above 0. ∎

## 5. The value falls

**Lemma 4.** *Let W be good, t ∈ S(W). Then W/t is good and V(W/t) < V(W).* Induction on t, for all good W. v = V(W), W′ = W/t, B the box that is replaced, A′_k the sums of W′.

By (3a), Lemma 3 (3b) holds for W: A_k < [v] for k ≤ 2.

**New boxes** (t a node, l = number of free places of B). By the hypothesis on t_i: V(e_i/t_i) < V(e_i) for a name e_i, V(W/t_i) < v for a free place, and these names are good. So
 (4a) B_i has l free places and m(B_i) < m(B), or it has l − 1; (4b) all values of names in B_i are < v, and m(B_i) < v. [For the old names of B: l ≤ 2, m(B) is an atom of A_l, so m(B) < v by (3b), and (b).]

**n(W) = 4.** W has only constants and boxes with three free places.
 - t = a_i: W′ has the same boxes without one constant; n = 4, j(W′) = j(W) − 1 ≤ 2; good. ω(j(W′)) < ω(j(W)): for j(W) = 1 seed < w₀; else (d4), one atom less.
 - t a node: l = 3, n(W′) = 3, so W′ is good. The stage falls from 4 to 3: G(A′₂), G(A′₁) < v and A′₀ < [v] by (4b), (b). (d1). (v is a w_i and not the seed, by (3a).)

**n = n(W) ≤ 3.**
 - t = a_i: one atom G[] of A₀ goes; n, A₂, A₁ stay. (d4).
 - l = 3: n(W′) = n − 1. All new members are < v: G(A′₂), G(A′₁) < v, A′₀ < [v]. (d1).
 - l = 2: A′₂ < A₂ by (a), (4a); n stays; G(A′₁) < v, A′₀ < [v]. (d2).
 - l = 1: A₂ stays, A′₁ < A₁, A′₀ < [v]. (d3).
 - l = 0: A₂, A₁ stay, A′₀ < A₀. (d4).
In all cases n(W′) ≤ 3, so W′ is good. ∎

**Lemma 5.** *For each tree t, W₀/t is good; n(W₀/t) = 4 for a constant, 3 for a node.* Induction on t. t = a_i: three constants and the four free boxes stay. t = b_j(t₁,t₂,t₃): one free box goes, the new boxes have two free places and the names W₀/t_i, good by the hypothesis. ∎ (W₀ has j = 4; it is not good, and its value is not used.)

## 6. End, and what RCA₀ needs

Let (t_n) be a sequence of trees without a good pair. W₁ = W₀/t₀, W_{n+1} = W_n/t_n. For all n ≥ 1: W_n is good and t_m ∈ S(W_n) for all m ≥ n (induction on n; Lemmas 5, 2, A and 4). So V(W₁) > V(W₂) > … in K⁺. ∎
The sketch in `../fu-order/PROOF.md` began at the first tree that is no constant. That is not necessary.

**Over RCA₀:** as `../fu-upper/PROOF.md`, section 7. The maps I, L, W/t, A_i, n, j, V are primitive recursive. Lemma 1 is an induction for "for all left sides: test", Lemma A for "for all W, s: test", Lemma 4 for "for all W: test", the statement on W_n in this section for "for all m: test", all Π⁰₁; the sequences exist by primitive recursion in (t_n) and Δ⁰₁-comprehension. No size bounds.

## 7. Tests

`scratch/upper_k.py 200 1000 7`, log `scratch/log/upper_k.log`.

| Statement | Cases | Failed |
|---|---|---|
| Lemma 1 (A), (B), (C), (D), embedded pairs | 24,751; 20,192; 5,554; 7,614 | 0 |
| K below w₀ | 2,788 | 0 |
| Lemma 4 with (4a), (4b), the sums, the numbers n and j, value in K⁺ | 14,659 steps, each of the 21 cases at least 125 times | 0 |
| Lemma A | 191,866 trees | 0 |
| Lemma 3 | 7,776 names | 0 |
| Lemma 5 | 800 | 0 |

Wrong variants: I seed = a₁ (635 false embeddings); values for n = 4 taken from the short K, ⟨3;seed,seed;[seed]*j⟩ (Lemma 4 fails 401 times of 3,670); only w₀ in place of three members (838 times); one new box left out (1,394 trees lost).

## 8. Plan for Lean

| Module | Content | Model |
|---|---|---|
| `RoadWeakBaseKtUpLow` | K⁺ (`Kp`, `Kps`), the map, Lemma 1, `kpSent`, `Uni.kt_kp_prv`, K a part of K⁺ | `RoadWeakBaseKtOrdK` |
| `RoadWeakBaseKtUpName` | names with constants as boxes, `Q`, `Tail`, Lemma A, Lemma 2 | `RoadWeakBaseWoBackName` |
| `RoadWeakBaseKtUpVal` | A_i, n, j, V, good, Lemmas 3, 4, 5, V ∈ K⁺ | `RoadWeakBaseFuUpVal` |
| `RoadWeakBaseKtUpSen` | the end, `Uni.kt_iff_kp : ktSent ⟺ kpSent` | `RoadWeakBaseFuUpSen` |

New against the models: a constant is a box and can be taken away; the two counters; the kind n = 4.
