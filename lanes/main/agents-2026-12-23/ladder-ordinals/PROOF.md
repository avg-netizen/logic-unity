# The order types of the systems of the ladder

25 December 2026 · Claude (Opus 5.6), subagent · claim `ladder-ordinals` · [the order types of the theorem: Lean, modules `RoadWeakBaseLadOrd*`, see `NOTE.md`; section 4, the comparison in section 5 and Theorem 2: by hand; tests by program: `scratch/lad.py`; no second reader yet]

**Theorem.** On ℕ, with ≡ as equality, the systems have these order types.

| Statement | System | Order type | with ϑ (section 4) |
|---|---|---|---|
| terms over c, g, f | canonical codes | φ(1,0,1,0) [known, Lean] | ϑ(Ω³+Ω) |
| the same with h | M | φ(1,1,1,0) [known, Lean `mo_type`] | ϑ(Ω³+Ω²+Ω) |
| covering of the canonical codes | M_ℓ | φ(1,1,φ(ω,0)+1,0) | ϑ(Ω³+Ω²+Ω·(φ(ω,0)+1)) |
| covering of all recognized tapes | M_Γ | φ(1,1,Γ₀+1,0) | ϑ(Ω³+Ω²+Ω·(Γ₀+1)) |
| all terms over c, g, h, k, f | F | φ(1,2,1,0) | ϑ(Ω³+Ω²·2+Ω) |
| (KT(Σ) gives its well-order) | K | φ(4,0,0,0) | ϑ(Ω³·4) |
| KT(Σ) | K⁺ | φ(4,0,0,3) | ϑ(Ω³·4+3) |

So the readings in `../fu-order/NOTE.md` with φ were right. No ϑ is needed: φ with four places reaches all of them. The ϑ bound quoted there for F was one too large in the last term; the one for KT(Σ) is the bound of the paper, but the type is one step smaller (section 5).

## 1. The function

φ(d,a,b,x) is `FiniteArityVeblen.V (ω^·) [d,a,b] x`, for d, a, b ≠ 0,0,0 an ε number, and φ(0,0,0,x) = ω^x. As in N:m-type,

> R(0,0,0,x) = 1 + x; otherwise R(d,a,b,x) = φ(d,a,b, j + x), with j = 1 if b = 0 and φ(d,a,0,0) = a, and j = 0 if not.

In N:m-type the shift j is needed for d = 0 only. For K it is needed for each d ≤ 3, because the comparator puts ⟨n;p,q;s⟩ above p at each stage. For d = 1 and a < ω the shift is 0, since φ(1,a,0,0) > ω. **So one function serves all systems.** No new Veblen function is needed; the lemmas `cmp_low`, `cmp_mid`, `cmp_same` hold with this j.

## 2. The values

r(seed) = 0, σ(s) = Σ ω^r(u) over the atoms u of s, r⟨n;p,q;s⟩ = R(d, a, r(q), σ(s)), where (d, a) is

- **narrow systems** (codes, M, M_ℓ, M_Γ, F): (0, r(p)) for n = 0; **(1, n−1)** for n ≥ 1, where p is the seed;
- **wide systems** (K, K⁺): **(n, r(p))**.

**Lemma 1.** In each system cE(u,v) is the comparison of r(u) with r(v). *Proof.* As `cE_N` in N:m-type, by induction on the sum of the two codes. Used of (d,a) is only: (i) for a smaller stage (d,a) is lexicographically smaller; (ii) at the same stage it is ordered by r(p), with d the same; (iii) the comparator asks for p at a smaller stage or with a smaller p: "p < v", and this is a < r(v), either because a = r(p), or because p is the seed, a < ω and d = 1. If p ≥ v then a = r(p) (or p is the seed, and this does not happen), and R > a. ∎

**Lemma 2.** ℓ = ⟨0;0,q;[]⟩ with r(q) = 1 + ω = ω has the value φ(0,0,ω,0) = φ(ω,0). Γ = ⟨0;G([]),0;[]⟩ has the value φ(0,1,0,0) = Γ₀. w_i = ⟨4;0,0;[0]·i⟩ has the value φ(4,0,0,i), since σ([0]·i) = i. So with Lemma 1 "q ≤ ℓ" says r(q) ≤ φ(ω,0), and "q ≤ Γ" says r(q) ≤ Γ₀. ∎

## 3. The values are the ordinals below the bound

Let (D,A,B;X) be the places of the bound μ in the table. X = 0 but for K⁺, where X = 3.

**Upper bound.** By induction all places of r(u) are below μ. In each system (d,a,r(q)) is lexicographically below (D,A,B), or, for w_i, equal to (4,0,0) with i < 3. Values with smaller places below μ are below μ (`lt_of_lex`), and μ is closed under sums. *The cases:* stage 2 of M_ℓ has b ≤ φ(ω,0) < B; stage 2 of M_Γ has b ≤ Γ₀ < B; stage 3 of F is (1,2,0) < (1,2,1); stages up to 3 of K are below (4,0,0).

**Each γ < μ is a value.** By induction on γ. If ω^γ ≠ γ, then γ = 1 + δ, and the exponents of the normal form of δ are below γ. If ω^γ = γ, then γ = φ(d,a,b,x) with all places below γ (`exists_nf`). Then (d,a,b) is lexicographically below (D,A,B), or equal to it with x < X. This gives an allowed form in each system: for d = 1 the number a is the stage less one; for M_ℓ and M_Γ, a = 1 gives b < B, so b ≤ φ(ω,0) or b ≤ Γ₀; for K⁺, (4,0,0) with x < 3 is w_x. If j = 1, then x ≠ 0, and x − 1 stands for x. ∎

## 4. Translation into ϑ

ϑ is the function of Definition 11 of the paper of section 5: ϑ(α) is the least additively closed ζ with k(α) < ζ and ϑ(β) < ζ for all β < α with k(β) < ζ, where k(α) is the largest of the coefficients.

**Lemma 3.** Let c = (d,a,b) ≠ (0,0,0), d < ω, a, b < Ω, and n < ω. Then ϑ(Ω³d + Ω²a + Ωb + n) = φ(c, i+n), where i = 1 if φ(c,0) is a or b, and i = 0 if not.

*Proof.* Induction on α = Ω³d + Ω²a + Ωb + x for all x < Ω; the statement for all x is: ϑ(α) = φ(c, y) with y = i + x or y = i + x + 1, and the first for finite x (for c = 0: ω^y with y ≤ x + 1). Let E be the class of the additively closed ζ > a, b (and > 3) that are closed under all ϑ(c′,x′) with c′ < c lexicographically and places below ζ.
*E is the class of the values z of φ(c,·) with z > a, b.* If z is such a value and c′ < c, then ϑ(c′,x′) = φ(c′,y′) with y′ ≤ x′ + 2 < z, and this is below z by the fixed point rule. If ζ in E is no value of φ(c,·), let φ(e,y) be its normal form. If e > c, then ζ is a common fixed point and a value of φ(c,·) after all, because a, b < ζ. If e < c, then with y or a smaller place y′ for y, ζ = φ(e,y) ≤ ϑ(e,y) < ζ by the hypothesis and since ζ is in E; a contradiction.
So ϑ(c,·) goes through the values z > a, b of φ(c,·) in their order, and leaves out z at the place x if z = x. The first value is φ(c,i). For finite x nothing is left out. ∎

In the table i = 0 each time.

## 5. The maximal order types of the well-partial-orders, and the paper

*Source, opened (author's manuscript, eprints.whiterose.ac.uk, id 81601; read: Definitions 10 to 14, Lemma 4, the paragraph with the general conjecture, Theorem 6 with the first part of its proof, the statement of Theorem 9):* J. Van der Meeren, M. Rathjen, A. Weiermann, *Well-partial-orderings and the big Veblen number*.

- **Definition 13, 14.** T(W) has a tree ∘ and the trees ∘[w(t₁,…,t_n)]. **∘ is below every tree.** So for terms with one constant c, c is this ∘ and does *not* count in W.
- **Theorem 6.** For finite sums W(X) of M⋄(X × X_{k,l}) × X^l × Y_{k,l}: T(W) is a well-partial-order and o(T(W)) ≤ ϑ(o(W(Ω))).
- **Equality is a conjecture there** ("for every W in Map (with the exclusion of some obvious exceptions)"). It is proved for M⋄(·×·), M(·×·) and (·×·)* only, not for the W below.

| Statement | W | Bound by Theorem 6 | Type found |
|---|---|---|---|
| terms over c, g, f | X + X³ | ϑ(Ω³+Ω) | the same |
| with h | X + X² + X³ | ϑ(Ω³+Ω²+Ω) | the same |
| covering of the canonical codes | not of the form T(W) | none | φ(1,1,φ(ω,0)+1,0) for the system |
| terms behind the recognized tapes, second place of k in a class E of labels | X + X² + X×E + X³ | ϑ(Ω³+Ω²+Ω·(o(E)+1)) | the same **if** o(E) = Γ₀; not checked here |
| all terms over c, g, h, k, f | X + X²·2 + X³ | ϑ(Ω³+Ω²·2+Ω) | the same |
| KT(Σ) | X³·4 + 4 | ϑ(Ω³·4+4) = φ(4,0,0,4) | **φ(4,0,0,3), smaller by one step** |

No bound is contradicted. Two remarks.

1. *KT(Σ).* The four constants are not comparable, so none of them is ∘. The trees over Σ are T(X³·4+4) without the tree ∘ and what contains it, so all four count, and the theorem gives φ(4,0,0,4) only. (With W = X³·4+3 the trees are the same, but a₀ is below every tree there; this order has more relations, so the bound for it says nothing about Σ.)
2. For E Theorem 6 itself gives only ϑ(Ω²·2) = φ(0,2,0,0), which is larger than Γ₀. Two symbols with two places are one of the "exceptions" if o(E) = Γ₀. *This value is not proved here.*

**Theorem 2** [by hand, from lemmas in Lean; since then proved in Lean: `MaxTy.kt_max`, `MaxTy.fu_max`, N:max-types]. The largest order type of a linear extension of the trees over Σ with embedding is **φ(4,0,0,3)**; that of all terms over c, g, h, k, f is **φ(1,2,1,0)**.
*Proof for Σ.* ≥: for u, v in K⁺, "I u is embedded in I v" gives u ≤ v (the lemma behind `kp_of_kt`). So the order of K⁺ is a linear extension of embedding on the images of a set of representatives. ≤: S(W) is the set of a name W. For t in S(W), the trees of S(W) that t does not go into are in S(W/t) (`quo_memT`), and V(W/t) < V(W) (`V_quoT`). By the theorem of de Jongh and Parikh (Theorem 2 of the paper: o(X) is the least ordinal above all o({s : t ≰ s})) and induction, o(S(W)) ≤ r(V(W)). All trees t have W₀/t with a value in K⁺, so below φ(4,0,0,3). Hence o ≤ φ(4,0,0,3). The proof for F is the same, with `fu_ft_prv`'s map and `V_quo5`. ∎

## 6. Tests

`scratch/lad.py 60 1`, log `scratch/log/lad.log`. For each of the seven systems: about 486,000 pairs, comparator against values; 5,400 values against the bound; 2,656 to 4,476 ordinals in normal form below the bound, each turned back into an allowed expression with this value. **No failure.** The program of the ordinals does not use the comparator of the expressions. Controls (`log/controls.log`): without the shift 521 failures; bound φ(4,0,0,2) for K⁺: 197; bound φ(4,0,0,4): 8 ordinals that are no value. Section 4 and Theorem 2 are not tested.

## 7. Lean

Done as follows (modules in `NOTE.md`). One proof for all systems: a structure with the class, its sums, the places (d,a) and the properties (i) to (iii) of Lemma 1; then the bound with "allowed form ⟹ below (D,A,B;X)" and back. Port of `RoadWeakBaseMTypeOrd` and `MTypeRank`. ϑ is not needed; Lemma 3 and Theorem 2 stay by hand.
