# If no sequence in F descends, then Kruskal's theorem holds for all terms over c, g, h, k, f

24 December 2026 · Claude (Opus 5.6), subagent · claim `fu-upper` · [proved in Lean: `Uni.ft_fu`, `Uni.fu_iff_ft` in `RoadWeakBaseFuUpSen.lean`; each lemma also tested by program, `scratch/upper_f.py`; no second reader]

**Theorem.** RCA₀ proves `ftSent` ⟹ `fuSent`.

`fuSent`: each sequence of terms over c, g x, h x y, k x y, f x y z has i < j with t_i embedded in t_j. `ftSent`: no sequence in the system F of section 1 descends. The other direction is in Lean (`Uni.fu_ft_prv`), so over RCA₀ the two are equivalent.

This file replaces the upper side in section 2 of `../fu-order/PROOF.md`, which gave only the changes against `../swap-order/PROOF.md` ("SO"). "F 8.4" etc. are to `finite-paper/PROOF.md`. Everything is written in the form that the Lean modules of SO have, so that each step below has one lemma there (section 8).

## 1. Expressions

An expression is the seed or ⟨n;p,q;s⟩, s a sorted sum of expressions (all exponents are 0, so a sum is a finite multiset). **F**: the seed and
> ⟨0;p,q;s⟩, ⟨1;seed,q;s⟩, ⟨2;seed,q;s⟩, ⟨3;seed,seed;s⟩, with p, q and the atoms of s in F.

The comparator (F 2.3) is a linear preorder on all expressions; u ≡ v means that neither is smaller; sums are compared lexicographically from the largest atom on. Write G(s) = ⟨0;seed,seed;s⟩ and **s < [v]** for "all atoms of s are < v".

**Facts**, for all expressions:
 (a) If s′ comes from s by replacing one atom by finitely many smaller ones (perhaps none), then s′ < s. And G(s) < G(t) iff s < t.
 (b) If v = ⟨n;p,q;r⟩ with n > 0 or p ≠ seed, then G(s) < v iff s < [v].
 (c) If v = ⟨n;p,q;r⟩, then p < v; q ≤ v, and q ≡ v only if r = []; r ≤ [v]. (F 8.4)
 (d) v′ = ⟨n′;p′,q′;s′⟩ < v = ⟨n;p,q;s⟩ holds in each of these cases:
  (d1) n′ < n, p′ < v, q′ < v, s′ < [v]; (d2) n′ = n, p′ < p, q′ < v, s′ < [v];
  (d3) n′ = n, p′ ≡ p, q′ < q, s′ < [v]; (d4) n′ = n, p′ ≡ p, q′ ≡ q, s′ < s.

(d) is the definition of the comparator. (b): G(s) and v differ first in the stage or in p, and the seed is < v, so (d1) or (d2) decides by s < [v]. The condition in (b) is needed: for v = G(r) the claim is false. So are the conditions on the parts in (d) [computation: controls].

## 2. Terms

A term is c or **node (j; x, y, z)** with j one of the four symbols; the places that a symbol does not use hold c:
> h x y = (h; x, y, c), k x y = (k; x, y, c), f x y z = (f; x, y, z), g x = (g; c, c, x).

t ⊴ s ("embedded") iff t = c, or t ⊴ s_i for a place i of s, or t and s have the same symbol and t_i ⊴ s_i for i = 1, 2, 3.

## 3. Names

A **name** W is a finite list of boxes (j; a₁, a₂, a₃), j a symbol; each a_i is **free** (∗) or a name. The set S(W) of terms: c ∈ S(W); a node t is in S(W) iff W has a box with the symbol of t such that t_i ∈ S(a_i) for i = 1, 2, 3, where S(∗) = S(W). The box *contains* t. The empty list is ∅, S(∅) = {c}.
> **W₀ = { (g; ∅,∅,∗), (h; ∗,∗,∅), (k; ∗,∗,∅), (f; ∗,∗,∗) }.**

**Lemma 1.** S(W₀) contains all terms. *Induction on t.* ∎

**W/t**, for t ∈ S(W): W/c = ∅. For t ≠ c take the *first* box B = (j; a₁,a₂,a₃) of W that contains t and put in its place the new boxes B_i, one for each i with t_i ≠ c:
> B_i is B with a_i replaced by a_i/t_i, where ∗/t_i means W/t_i.

All other boxes stay, also others that contain t. In places that hold ∅ we have t_i = c, so there is no new box for an unused place.

**Lemma A.** *If t, s ∈ S(W) and t is not embedded in s, then t ≠ c and s ∈ S(W/t).*
Induction on t, for all W and s; for given t and W, induction on s. t = c is embedded in all s. s = c is in every S. Let s = node (j;s₁,s₂,s₃), and b a box of W that contains s. No s_i has t embedded in it. So if a place b_i is free, s_i ∈ S(W/t) by the hypothesis on s. (∗∗) Hence s_i is in S of the place i of b, read in W/t, for each i.
 - If b is in W/t, then b contains s there.
 - Else b = B is the box that was replaced. So b contains t, and t and s have the same symbol j. As t ⋬ s, there is an i with t_i ⋬ s_i. Both are in S(a_i) (a_i a name, or W). By the hypothesis on t_i: t_i ≠ c and s_i ∈ S(a_i/t_i). So B_i exists, and with (∗∗) for the other two places it contains s. ∎

Nothing here depends on which symbols there are. In particular h and k need no case of their own.

## 4. Sums, kinds, values

For a box b let m(b) = G([V(p) : p a name in a place of b]), and for i ≤ 3
> A_i(W) = the multiset of m(b), b a box of W with exactly i free places; for i = 0 with one more atom, the seed.

Put **e = V(∅) = ⟨0; G[], G[]; [seed]⟩** and **a₀ = G([e])**. a₀ is m(b) for the boxes (h; ∗,∗,∅) and (k; ∗,∗,∅), and m((f; ∗,∗,∗)) = G[]. The **kind** of W and its value, by recursion on W:

| Kind | Condition | V(W) |
|---|---|---|
| 0 | A₃ = [] | ⟨0; G(A₂), G(A₁); A₀⟩ |
| 1 | A₃ ≠ [], A₂ = [] | ⟨1; seed, G(A₁); A₀⟩ |
| 2 | A₃ ≠ [], A₂ ≡ [a₀] | ⟨2; seed, G(A₁); A₀⟩ |
| 3 | A₃ ≠ [], all other A₂ | ⟨3; seed, seed; A₀⟩ |

So V(W) ∈ F for *each* name W, by induction on W.

**Good names.** W is *good* if all names in its places are good and
> if the kind is not 0, then A₃ = [G[]]; and if the kind is 3, then A₂ ≡ [a₀,a₀] and A₁ = [].

In words, with ∅ in unused places: kind 3 has the boxes f, h, k with free places and no box with one free place; kind 2 has f and one of h, k; kind 1 has f. The condition is on the sums only, up to ≡ for A₂, because this is what Lemma 5 can keep. W₀ itself has A₁ ≠ [] and kind 3, so it is not good; its value is not used. ∅ is good, of kind 0.

**Lemma 2.** (2a) V(∅) ≤ V(W) for each name W.
(2b) A₃ is [] or ≥ [G[]].
(2c) A₂ is [], or ≡ [a₀], or ≥ [a₀,a₀].
(2d) If W is good, then A_k(W) < [V(W)] for k = 0, 1, 2.
*Proof.* First, e < u for each u of a stage above 0: by (b) G[] < u, the seed is < u, and (d1).
(2a) If the kind is not 0, this is the case just seen. In kind 0 both have stage 0; [] ≤ A₂, [] ≤ A₁, and [seed] ≤ A₀, as the seed is an atom of A₀; F 8.6 (monotone).
(2b) A box with three free places has m(b) = G[].
(2c) A box b with two free places has one name p, so m(b) = G([V(p)]) ≥ a₀ by (2a). All atoms of A₂ are ≥ a₀. With one atom, m: m ≡ a₀ gives [a₀], and m > a₀ gives [m] > [a₀,a₀], since the first atoms decide. With two or more atoms, compare the first and the second one with a₀.
(2d) Let v = V(W).
 k = 0: A₀ ≤ [v] by (c). A₀ ≡ [v] would mean that A₀ has only one atom, ≡ v; but the seed is an atom of A₀, and v is not the seed. So A₀ < [v].
 k = 1: in kind 3, A₁ = []. In the kinds 0, 1, 2 the part q of v is G(A₁). By (c) q ≤ v, and q ≡ v only if A₀ = [], which is false. So G(A₁) < v, and (b) gives A₁ < [v].
 k = 2: in kind 0, G(A₂) is the part p of v, so G(A₂) < v by (c), and (b). In kind 1, A₂ = []. In the kinds 2 and 3 each atom of A₂ is ≡ a₀; e < v, as the stage is above 0, so a₀ = G([e]) < v by (b).
 (b) can be used for v in each kind: the stage is above 0, or p = G(A₂) ≠ seed. ∎

## 5. The value falls

**Lemma 5.** *Let W be good, t ∈ S(W), t ≠ c. Then W/t is good and V(W/t) < V(W).*

Induction on t, for all good W. So for each i with t_i ≠ c: if a_i is a name in B, then a_i/t_i is good and V(a_i/t_i) < V(a_i); and W/t_i is good and V(W/t_i) < V(W). Let v = V(W), B the box that is replaced, l the number of its free places, W′ = W/t.

**Lemma 3 (the new boxes).** For each new box B_i: (3a) if a_i is a name, B_i has l free places and m(B_i) < m(B); if a_i is free, B_i has l − 1. (3b) All V(p), p a name in B_i, are < v; so m(B_i) < v.
*Proof.* (3a) If a_i is a name, one atom V(a_i) of m(B) is replaced by the smaller V(a_i/t_i); (a). (3b) First for the names p in B. If l = 3 there is none. If l ≤ 2, m(B) is an atom of A_l, so m(B) < v by (2d), and V(p) < v by (b). The new name has a value below V(a_i) < v, or it is W/t_i with value < v. Then m(B_i) < v by (b). ∎

**Lemma 4 (the sums).** (4a) A_k(W′) = A_k(W) for k > l. (4b) A_l(W′) < A_l(W). (4c) A_k(W′) < [v] for k < l.
*Proof.* The other boxes stay. (4a) No new box has more than l free places. (4b) The atom m(B) is replaced by at most three smaller ones, (3a); (a). (4c) The old atoms by (2d), as k ≤ 2; the new ones by (3b). ∎

**End of the proof of Lemma 5.** All names in places of W′ are good, by the hypothesis. The rest depends on the kind and on l only. Write A_k, A′_k for the sums of W, W′.

**Kind 0.** A₃ = [], so l ≤ 2 (4b), and A′₃ = []. W′ is of kind 0 and good.
 l = 2: p falls: G(A′₂) < G(A₂). G(A′₁) < v and A′₀ < [v] by (4c), (b). (d2).
 l = 1: p stays, q falls: G(A′₁) < G(A₁); A′₀ < [v]. (d3).
 l = 0: p, q stay, A′₀ < A₀. (d4).

**Kinds 1, 2, 3, l = 3.** The term is f. A₃ = [G[]], A′₃ < A₃, so A′₃ = [] by (2b). W′ is of kind 0, so it is good. The stage falls to 0; G(A′₂), G(A′₁) < v and A′₀ < [v] by (4c), (b). (d1).

In all that follows l ≤ 2, so A′₃ = A₃ = [G[]] by (4a), and W′ is not of kind 0.

**Kind 1.** A₂ = [], so l ≤ 1 (4b), and A′₂ = []. W′ is of kind 1 and good.
 l = 1: G(A′₁) < G(A₁), A′₀ < [v]; (d3). l = 0: A′₁ = A₁, A′₀ < A₀; (d4).

**Kind 2.** A₂ ≡ [a₀].
 l = 2: the term is h or k, whichever has the box with two free places. A′₂ < A₂ ≡ [a₀], so A′₂ = [] by (2c). W′ is of kind 1 and good. The stage falls from 2 to 1; seed < v, G(A′₁) < v, A′₀ < [v] by (4c), (b). (d1).
 l = 1: A′₂ = A₂, so W′ is of kind 2 and good. G(A′₁) < G(A₁), A′₀ < [v]; (d3).
 l = 0: A′₂ = A₂, A′₁ = A₁, A′₀ < A₀. Kind 2, good; (d4).

**Kind 3.** A₂ ≡ [a₀,a₀], A₁ = [].
 l = 2: the term is h or k. A′₂ < [a₀,a₀], so by (2c) A′₂ ≡ [a₀] or A′₂ = []. (The second does not occur, but nothing has to be shown for this.) W′ is of kind 2 or 1 and good, as there is no condition on A′₁. The stage falls; the parts are below v as in kind 2, l = 2. (d1).
 l = 1: not possible, as A₁ = [] (4b).
 l = 0: A′₂ = A₂ and A′₁ = A₁ = [], so W′ is of kind 3 and good. p = q = seed, A′₀ < A₀; (d4). ∎

**The same by symbols.** What a symbol can do is given by the number of its places: l ≤ 1 for g, l ≤ 2 for h and k, l ≤ 3 for f.

| t | Kind 3 | Kind 2 | Kind 1 | Kind 0 |
|---|---|---|---|---|
| g x | l = 0: A₀ falls | l = 1: q falls; l = 0: A₀ | l = 1: q falls; l = 0: A₀ | l = 1: q; l = 0: A₀ |
| h x y | l = 2: to kind 2; l = 0: A₀ | l = 2: to kind 1; l = 1: q; l = 0: A₀ | l = 1: q; l = 0: A₀ | l = 2: p; l = 1: q; l = 0: A₀ |
| k x y | as h | as h | as h | as h |
| f x y z | l = 3: to kind 0; l = 0: A₀ | l = 3: to kind 0; l = 1: q; l = 0: A₀ | l = 3: to kind 0; l = 1: q; l = 0: A₀ | l = 2: p; l = 1: q; l = 0: A₀ |

These are 7 + 11 + 9 + 11 = 38 cases, and all occur in the test. In kind 3, g x and f x y z can lie only in a box without free places, or f in (f; ∗,∗,∗).

**Why stage 2 takes any q.** In kind 2 one of h, k is used up, f and the other one are there. The boxes with one free place left by the used one, by g and by f can be any number, with any members. So A₁ has no bound, and q = G(A₁) runs through values of all kinds. In `../nt-order/PROOF.md` the second place of k holds only labels, which bounds q by Γ.

## 6. The first step

**Lemma 6.** *For t ≠ c, W₀/t is good, of kind 3, 2, 2, 0 for t = g x, h x y, k x y, f x y z.*
Induction on t. The new names in places are W₀/t_i with t_i ≠ c, good by the hypothesis, and ∅.
 - t = g x: (g; ∅,∅,∗) goes; for x ≠ c a box (g; ∅,∅,W₀/x) without free places comes. h, k, f stay: A₃ = [G[]], A₂ = [a₀,a₀], A₁ = [].
 - t = h x y: (h; ∗,∗,∅) goes; at most two boxes (h; W₀/x,∗,∅), (h; ∗,W₀/y,∅) with one free place come. g, k, f stay: A₃ = [G[]], A₂ = [a₀]. Kind 2; no condition on A₁.
 - t = k x y: the same with h and k exchanged.
 - t = f x y z: (f; ∗,∗,∗) goes; the new boxes have two free places. A₃ = []. Kind 0. ∎

## 7. End, and what RCA₀ needs

Let (t_n) be a sequence of terms without i < j and t_i ⊴ t_j. Then t_n ≠ c for all n, since c ⊴ t_{n+1}. Put W₁ = W₀/t₀, W_{n+1} = W_n/t_n for n ≥ 1.

**Lemma 7.** *For all n ≥ 1: W_n is good, and t_m ∈ S(W_n) for all m ≥ n.* Induction on n. n = 1: Lemmas 6, 1 and A. Step: t_n ∈ S(W_n), so W_{n+1} is good by Lemma 5; for m > n, t_m ∈ S(W_n) and t_n ⋬ t_m, so t_m ∈ S(W_{n+1}) by Lemma A. ∎

By Lemma 5, V(W_{n+1}) < V(W_n) for all n ≥ 1, and all V(W_n) are in F. This contradicts `ftSent`. ∎

**Over RCA₀**, step by step. "Test" means a relation that is decidable by a primitive recursive function of its arguments (Δ⁰₁); induction for "for all y: test" is Π⁰₁ induction, which RCA₀ has.

| Step | Needed |
|---|---|
| Expressions, comparator, facts (a)–(d), F as a class | primitive recursion; in Lean for the lower side already |
| Terms, ⊴ | primitive recursion |
| t ∈ S(W) and W/t | *one* recursion on the sum of the codes of t and W: a call for t goes to (t_i, a_i) and (t_i, W), and t_i has a smaller code. "t ∈ S(W)" for a free place asks for (t_i, W), so the recursion is on t, not on W |
| Lemma 1 | induction on t for a test |
| Lemma A | induction on t for "for all W, s: test"; inside, for fixed t and W, induction on s for a test |
| A_i, V, kind, good | recursion on the code of W; each is a test or a function |
| Lemma 2 | inductions along the list W for tests |
| Lemma 5 | induction on t for "for all W: test". Lemmas 3 and 4 are used inside, for the given t and W; Lemma 4 is an induction along the list for a test |
| Lemma 6 | induction on t for a test |
| The sequence W_n | primitive recursion with the sequence (t_n) as a parameter |
| Lemma 7 | induction on n for "for all m: test", with (t_n), (W_n) as parameters |
| The sequence V(W_n) | Δ⁰₁-comprehension |

No bound on the size of W_n is used, and no comprehension beyond Δ⁰₁. The theorem holds in each model of RCA₀, also with nonstandard elements: the number of free places is ≤ 3 and the number of new boxes is ≤ 3, both standard; all other inductions are internal.

## 8. Tests

`scratch/upper_f.py 160 1000 6`, log `scratch/log/upper_f.log`. The program has the same form as sections 2 to 6: node with three places, ∅ in unused places, only the first box replaced. Each statement is checked on its own, on names that come from W₀ by up to 7 terms and on 1920 random good names; (2a) to (2c) also on random names that are not good.

| Statement | Cases | Failed |
|---|---|---|
| (a), (b), (c), (d) | 61,500; 56,617; 60,838; 20,891 | 0 |
| Lemma 5 with (3a), (3b), (4a), (4b), (4c), value in F | 13,307 steps, each of the 38 cases at least 63 times | 0 |
| Lemma A | 382,935 terms | 0 |
| Lemma 2 | 6,071 names; (2d) on the good ones among them | 0 |
| Lemma 6 | 480 | 0 |

**Wrong variants**, to see that the test can fail:

| Variant | Fails |
|---|---|
| (b) without its condition; (d1) without conditions on the parts | 152; 7,601 |
| Kind 3 gets stage 2 with q = seed | Lemma 5: 626 of 3,314 |
| Kind 2 gets q = seed (as at stage 2 of SO) | Lemma 5: 1,012 of 3,314 |
| Good names of kind 3 may have boxes with one free place | Lemma 5: 298 of 3,300; (2d): 20 |
| One new box left out | Lemma A: 3,870 terms lost |
| A₀ without the seed | **nothing** |

The last line: the seed in A₀ is used in the proof of (2d), and the test does not show that it is necessary. It costs nothing and is kept.

## 9. Plan for Lean

[Carried out as planned on 24 December 2026; the result is in `NOTE.md`. The text below is the plan as it was written before.]

**This does not depend on `gamma-upper`, nor on `cover-upper`.** Those modules carry sets of labels and boxes k[p;L]. For `fuSent`, k is a plain symbol like h. The model is the Lean proof of SO, which is built: `RoadWeakBaseSwapOrdName` (96 lines), `SwapOrdVal` (649), first part of `SwapOrdSen`. Three new modules, namespace for example `Wob.Ff` (not used so far):

| New module | Port of | New or changed |
|---|---|---|
| `RoadWeakBaseFuUpName` | `SwapOrdName` | `fou_cases` → `fu_cases` from `Uni.fu_iff` (five cases); `c_emb sig_all sig_all`; **`quo_mem5`** = Lemma A, text of `quo_mem4` with `Fu` for `Fou`; `bk = node 1 0 0 1`, `top5 = [bg, bh, bk, bf]`, `mem_top5` = Lemma 1 |
| `RoadWeakBaseFuUpVal` | `SwapOrdVal` | see below |
| `RoadWeakBaseFuUpSen` | `fo_of_mo`, `fo_mo_iff_prv` | `fu_of_ft`; `Uni.ft_fu_prv : Prv RCA (ftSent ⟹ fuSent)`; `Uni.fu_ft_iff_prv` with `Uni.fu_ft_prv`; imports `RoadWeakBaseKtOrdF` for `Ft`, `dFtN` |

Used without change, by import: all of `Wob` in `WoBackName` (`Q`, `qq`, `Tail`, `nx`, `tail_ex`, `Q_mem`) and `WoBackOrd`/`WoBackVal` (`ins`, `insL_lt`, `Bd`, `bd_ins`, `bd_insL`, `gE_bd` = (b), `parts` = (c), `cE_ne` = (d)).

`FuUpVal`, by statement:

| Here | In `SwapOrdVal` | Change |
|---|---|---|
| A_i, V | `Vt`, `tb_ex`, `A`, `V`, `VF0`–`VF2` | `Vt` has four cases. The test for kind 2 is `cC (pr 2 c) (cons (at' aa) 0) = .eq`, with `aa = gE (cons (at' ee) 0)`, `ee = mv 0 (gE 0) (gE 0) (cons (at' 0) 0)` as closed terms, so that V is not used in its own definition; then `V 0 = ee` is a lemma. New `VF3` |
| (3a), (3b), (4a)–(4c) | `new1`–`new3`, `A_put`, `A_nx`, `Dn`, `down4` | none but `Fu` and the names |
| good | `Iv`, `he_ex`, `He`, `Nm` | `Iv W := A 3 W ≠ 0 → A 3 W = [gE 0] ∧ (A 2 W = 0 ∨ A 2 W ≡ [aa] ∨ (A 2 W ≡ [aa,aa] ∧ A 1 W = 0))`, ≡ as `cC … = .eq`. SO has an equation there; that is not kept in the step from kind 3 to 2 |
| (2a), (2b) | `V0_lt`, `V0_le`, `A3_ge` | `V0_le`: the case A₃ ≠ 0 is one line, as there |
| (2c) | `A2_ge` | a third case. New small lemma: `cC [aa,aa] (ins d s) ≠ .gt` if aa ≤ d and [aa] ≤ s; and if s = 0 and aa < d. By `ins_cmp`, `cC_cons`; `ins` into a list with one element is computed |
| (2d) | `bd_A` | A₂ ≡ [aa] or [aa,aa] gives `Bd` through `cC_T3` (≡ on the left of <) |
| Lemma 5 | `V_down`, `V_quo4` | `V_down`: `same` and `less` stay; the kinds 1 and 0 stay; kind 2 is new for l = 1 (as kind 1) and l = 2; kind 3 is the old kind 2 with `A2` in three cases |
| Lemma 6 | `nm_top4` | one more box in the list, one more case, t = k x y; a `ht` that fails for the label h |
| V ∈ F | `ms_cons`, `ms_ins`, `mo_gE`, `mo_V` | from `fts_iff`, `ft_mv` of `RoadWeakBaseKtOrdF`; four shapes |

Order: `FuUpName`, then `FuUpVal`, then `FuUpSen`. The only places with new proof work are `V_down` for the kinds 2 and 3, (2c), and `nm_top5`.

**What this would give.** `Gts.OrdBG.full` says that ACA₀ with induction for all formulas does not derive `ktSent` from `ftSent` [Lean]. With `ft_fu_prv` it follows at once that this theory does not derive `ktSent` from `fuSent`: `fuSent ⟹ ktSent` and `ftSent ⟹ fuSent` would give `ftSent ⟹ ktSent`. The step below, that this theory does not derive `fuSent` from `ntSent`, does not need this file: it follows from `Gts.OrdAG.full` (`mgSent` does not give `fuSent`) and `mgSent ⟹ ntSent`, which is `gamma-upper`.

## 10. What is not claimed

Nothing on order types: "F ends at φ(1,2,1,0)" is a reading and is not used. Nothing on K and KT(Σ); the corresponding step there is still only the sketch in `../fu-order/PROOF.md`, section 4.
