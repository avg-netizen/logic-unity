# A well-order for the covering of the canonical codes

24 December 2026 · Claude (Opus 5.6), subagent · [the claim is in Lean since 22:17, no second reader yet; this text: by hand; tested by program: `scratch/lowmap.py`, `parse.py`, `labrank.py`, `upper.py`]

**Claim.** RCA₀ proves: `covcSent` (each sequence of canonical codes has i < j with the i-th covered by the j-th) ⟺ no sequence in the system M_ℓ of section 1 descends.

**In Lean:** `Uni.covc_iff_ml` (`RoadWeakBaseCovUpEndFin`), that is, RCA₀ derives covcSent ⟺ mlSent. Sections 2 to 4 (`Uni.ml_covc`): `../cover-upper/NOTE.md` and `NOTE-terms.md`; sections 5 and 6 (`Uni.covc_ml`): `../cover-lower/NOTE.md`. The Lean proof differs from this text in some definitions; those notes say where.

References: "F" is `finite-paper/PROOF.md`, "SO" is `../swap-order/PROOF.md`, "KS" is `../kruskal-sizes/NOTE.md`. Covering of canonical codes is embedding of the trees of their canonical sources (Lean: `Rco.cov_rows`).

## 1. The system M_ℓ

Expressions ⟨n;p,q;s⟩ with the comparator cmp of F 2.3, all exponents 0; G(s) = ⟨0;seed,seed;s⟩, as in SO 1. Put
- N_0 = seed, N_{j+1} = G([seed,…,seed]) with j seeds, Ω = G([G([])]), **ℓ = ⟨0; seed, Ω; []⟩**.

> **M_ℓ** is built from the seed by ⟨0;p,q;s⟩, ⟨1;seed,q;s⟩ and **⟨2;seed,q;s⟩ with q ≤ ℓ**.

M is the part with q = seed at stage 2. cmp is linear on M_ℓ up to ≡, as on all expressions.

*Below ℓ.* The expressions < Ω are the N_j. The expressions < ℓ are the seed and ⟨0;seed,N_j;s⟩ with all atoms of s below ℓ. (F 2.3: an expression of stage ≥ 1, or with p > seed, or with q > Ω, is above ℓ.) Write φ_j(s) for ⟨0;seed,N_j;s⟩.
In words: φ_j is the j-th Veblen function, ℓ stands for φ(ω,0), and M_ℓ ends at φ(1,1,φ(ω,0)+1,0). This reading is not used.

## 2. The terms behind the canonical codes

**Labels.** E is the set of binary trees: 0 and K(P,b). An exponent a = P + ω^b below ε₀ (ω^b its last term) is the tree K(P,b). rd 0 = 0, rd K(P,b) = 1 + rd b. The order on E (KS 3), for trees x, x′ and numbers m, m′:
- (P,m) → (Q,m′) iff m ≤ m′ and P ≤ Q, or some node K(Q₁,q) in Q has (P,m) → (Q₁, rd q);
- K(P,b) ≤ K(P′,b′) iff K(P,b) ≤ P′, or K(P,b) ≤ b′, or b ≤ b′ and (P, rd b) → (P′, rd b′). 0 ≤ all.
This is the embedding of the trees of the exponents [KS: tested on 712 exponents]. Clearly (P,m) → (Q,m′) implies P ≤ Q, and ≤ is transitive.

**Terms.** Tree of a canonical source = term over constants c (seed), n (empty sum), g x (raise), f x y X (move), h X Y (sum of two), k_b X (factor ω^(ω^b)), b in E [`parse.py`: 6,000 canonical trees]. A sum with factor ω^e, e = ω^(b₁)+…+ω^(b_r), is k_{b_r} … k_{b₁} X. In trees, with tail₁ = a₀, tail_{r+1} = b₀(a₀, tail_r, a₀):
- k_b X = b₁(b₀(X, tail_{rd b}, a₀), E_b, a₀) for b ≠ 0, where E_b is the tree of ω^b; k₀ X = b₁(X, a₁, a₀).
- n occurs only at the third place of f. So **each part other than n contains c**, and **a term without n has none of g, h, k** (their trees contain a₀): it is a term over c, f.

**The relation ⊑** on these terms (tail_r also read as a term over n, h):
 - c ⊑ t iff t contains c; n ⊑ t iff t contains n, g, h or k;
 - s ⊑ t if s ⊑ a direct part of t; g, f, h place by place;
 - k_b x ⊑ k_{b′} X if b ≤ b′ and: rd b ≤ rd b′ and x ⊑ X, **or X has a part h Y Z with x ⊑ Y, tail_{rd b} ⊑ Z, or a part k_d Y with x ⊑ Y, rd b ≤ rd d.**
**Lemma 1.** s ⊑ t implies that the tree of s is embedded in the tree of t. For the last clause: b₀(x, tail, a₀) goes into b₀(Y, Z, a₀) or into b₀(Y, tail_{rd d}, a₀). ∎ [`upper.py` (R): 58,952 pairs, 0 false.]

So for "no descent in M_ℓ ⟹ covcSent" it is enough to find i < j with t_i ⊑ t_j.

## 3. The labels are ranked below ℓ

A *ranked set* is a set X with an order, a value v(X) in the expressions < ℓ (for E itself: ℓ), and for each t in X a ranked set X/t of smaller value that contains all x in X with t ≰ x (given by a map that reflects the order). All sets here have finite descriptions, and X/t is computed from X and t by recursion.
Sums of values are sorted sums of atoms (⊕); φ₀(s) = "ω^s".

**Lemma 2.** Finite sums, finite products and sets of words over ranked sets are ranked, with
 v(ΣX_i) = ⊕v(X_i), v(ΠX_i) = φ₀(⊕v(X_i)), v(X*) = φ₁(v(X) ⊕ 1); the numbers have value ω.
*Proof.* Products: Π/(t_i) is the sum over i of the product with X_i/t_i at place i; its value is a finite sum of φ₀ of smaller arguments. Words: a word w that does not contain x₁…x_k is w₁y₁w₂y₂…w_{j+1} with j < k, w_i in (X/x_i)*, y_i ≥ x_i (first possible letters). So X*/x₁…x_k is a finite sum of finite products of X and sets (X/x_i)*. All their values are below φ₁(v(X)⊕1), which is closed under ⊕ and φ₀. ∎

**The sets S_F.** Let F give for each depth d "free" for d < m, and a ranked subset F(d) of E for d ≥ m, not increasing, constant from some M on. S_F = the trees in which each node K(P,b) has P ∈ F(rd b) or F(rd b) free. m = ∞ gives E. Values: v(E) = ℓ, and for m < ∞
> v(S_F) = φ_{m+2}( ⊕_{m≤d<M} φ₀(v(F(d))) ⊕ φ₀(v(F(M)) ⊕ 1) ).

**Lemma 3.** Let t = K(t₁,t₂) ∈ S_F, r = rd t₂. Let C be the set of Q in S_F in which no node K(Q₁,q) has t₁ ≤ Q₁ and rd q ≥ r. Then C = S_{F′} with v(C) < v(S_F), where F′(d) = F(d) for d < r and F(d)/t₁ for d ≥ r (S_F/t₁ if F(d) is free; F(d) itself if t₁ ∉ F(d)).
*Proof.* v(S_F/t₁) < v(S_F) by induction on t; and v(F(d)) < v(S_F).
 r < m: F′ is free only below r, so v(C) = φ_{r+2}(…) with an argument whose atoms are < φ_{m+2}(…). 
 r ≥ m: t ∈ S_F gives t₁ ∈ F(r). The number m stays. Below r nothing changes; if r > M, the constant part gives finitely many further φ₀(v(F(M))). At r the member goes down, later ones do not go up. If r ≥ M, φ₀(v(F(M)) ⊕ 1) is replaced by finitely many φ₀(v(F(M))) and φ₀(v(F(M)/t₁) ⊕ 1), so the argument goes down. ∎

**Lemma 4.** S_F is ranked, with S_F/t inside the words over blocks (b; Q₁…Q_j), b in S_F/t₂ or no b, Q_i in C.
*Proof.* Let x ∈ S_F, t ≰ x. For each node K(Q,b) of x: t₂ ≰ b, so b ∈ S_F/t₂; or t₂ ≤ b, and then not (t₁,r) → (Q, rd b), so Q ∈ C. Go down from the root: in the first case into Q, with the letter b; in the second into b, with the letter Q. Up from the 0 at the end this is a word of letters; cut it before each letter b.
 Blocks are ordered by: b ≤ b′ and rd b ≤ rd b′ (no b ≤ all), and the words of the Q's as words. *This reflects ≤:* let the word of x go into that of x′. By induction each letter's rest is ≤ the rest of its image. For a letter b: K(Q,b) ≤ K(Q′,b′) since b ≤ b′, rd b ≤ rd b′, Q ≤ Q′. For a letter Q in the i-th place of a block: rd of its rest is i−1, or i + rd b if the block has a label b; the image stands at a place i′ ≥ i of a block with b′ ≥ b, so rd does not go down, and K(Q,x₁) ≤ K(Q′,x₁′).
 The value: v(S_F/t₂) < v(S_F) by induction on t, v(C) < v(S_F) by Lemma 3, and v(S_F) = φ_{m+2}(…) is closed under ⊕, φ₀, φ₁. For E the same with ℓ. ∎
[`labrank.py`: 6,792 steps in sequences of up to 6 trees, all down; 145,698 trees coded, none lost; the order of codes implies ≤. `labdeep.py`: the same inside sets S_F with several depths, 903 cuts, 1,600 quotients, no exception.]

This is KS's sketch λ ≤ φ(ω,0), with the parts that were open there.

## 4. No descent in M_ℓ ⟹ covcSent

Names as in SO 2, with boxes c, n, g[p], h[p,q], f[p,q,r] and **k[p; L, d]**: the terms k_b x with x in p, b in L, rd b < d (d ≤ ∞). A place is free (∗) or a name. L is E or one of the sets E/b/b′… of section 3. W₀ = {c, n, g[∗], h[∗,∗], f[∗,∗,∗], k[∗;E,∞]}.

**Good names** have good names in their places and are of one of three kinds:
 (2) f[∗,∗,∗] and h[∗,∗] are in W, also c and n; the boxes with one free place are at most g[∗] and one k[∗;L,∞]; not both g[∗] and L = E;
 (1) f[∗,∗,∗] is in W, no box has two free places;
 (0) no box has three free places.
**Members.** For a box b with names p, p′, … in its places: m(b) = G([V(p),V(p′),…]). For b = k[·;L,∞]: G([…, v(L), seed]). For b = k[·;L,d], d < ∞: d times G([…, v(L)]). A_i = the multiset of all members of boxes with i free places, R = A₀ + {seed}.
**Values.** Kind 0: ⟨0; G(A₂), G(A₁); R⟩. Kind 1: ⟨1; seed, G(A₁); R⟩. Kind 2: ⟨2; seed, q; R⟩ with
 q = ℓ (L = E, no g[∗]); q = G([v(L)]) (no g[∗]); q = G([v(L), seed]) (g[∗] in W). If no box k[∗;L,∞] is left, v(L) is G([]).
So q ≤ ℓ and V(W) ∈ M_ℓ. For all labels but E, q < ℓ. Facts (a)–(d) of SO 2 hold as there; in kind 2, q ≤ ℓ < V(W), since ℓ has stage 0 and parts < V(W).

**W/t**, for t in S(W); x/p means p/x if x ∈ S(p), else p, and for a free place W/x:
 - W/c = {n}; W/n = the boxes c and f of W.
 - t = g, f, h: each box that contains t is replaced by the boxes with one place p changed to p/x.
 - t = k_b x, r = rd b, box k[p;L,d] containing t, **if not (W of kind 2 and p free):** k[p; L/b, d], k[p; L, r], k[p/x; L, d].
 - t = k_b x, **W of kind 2, box k[∗;L,∞]:** k[∗; L/b, ∞] and k[**N**; E, ∞], where N = W/x if r = 0, and for r ≥ 1
 > N = W with h[∗,∗] replaced by h[W/x, ∗], h[∗, W/tail_r], and k[∗;L,∞] replaced by k[∗;L,r], k[W/x;E,∞].

**Lemma 5.** W/t contains each s in S(W) with t ⋢ s (s a part of a canonical tree).
*Proof.* s without c is n; s without n, g, h, k is over c, f. The clauses for g, f, h are SO's. t = k_b x, s = k_{b′} X: if b ≰ b′, s is in the first box. Else, first clause: rd b′ < r or x ⋢ X. Second clause: X has no part h Y Z with x ⊑ Y, tail_r ⊑ Z and no part k_d Y with x ⊑ Y, rd d ≥ r. So each part h Y Z of X is in one of the two boxes h of N, each part k_d Y in one of its boxes k, and X ∈ S(N). ∎

**The point.** The sizes of KS leave open whether labels with a longer tail count as new labels (λ·ω in place of λ). They do not: what k_b x excludes is a long tail beside x anywhere in X, *also in a sum*. So N has no box h[∗,∗]; it is of kind 1, and V(N) < V(W), however many labels N keeps free.

**Lemma 6.** *W good (or W₀), t ∈ S(W), t ≠ c if W = W₀ ⟹ W/t is good and, for W ≠ W₀, V(W/t) < V(W).*
*Proof.* First for t = n and t = tail_r (terms over n, h), then for all t by induction; the parts of t come first, for all W.
 - W/c, W/n: fewer boxes. W/n: if W is of kind 2, the stage falls; else the box n is lost, and no member goes up. W/c: W has the box c; {n} has the value G([G([]), seed]) if n ∈ W, else W/c is empty. In both cases a member G([]) of R is lost.
 - g, f, h, and k_b x in the first clause, in kinds 0, 1: as SO Lemma B. The members go down: V(p/x) < V(p), V(W/x) < V(W), v(L/b) < v(L), and d members G([…,v(L)]) are replaced by d smaller ones and r < d old ones; for d = ∞ one member G([…,v(L),seed]) by finitely many smaller ones. A box of i free places gives new members only in A_i (smaller than the old one) and in A_{i−1} (< V(W), fact (b)).
 - Kind 2: f: kind 0. h: kind 1. A box without free place: R gets smaller. g x in g[∗]: g[∗] is lost, q falls from G([v(L),seed]) to G([v(L)]) (from W₀: q = ℓ). k_b x in k[∗;L,∞]: q falls, as v(L/b) < v(L) (from W₀: q = G([v(E/b),seed]) < ℓ); the new member of R is G([V(N), ℓ, seed]), or with v of the lost box; it is < V(W) if V(N) < V(W), by (b).
 - V(N) < V(W), r ≥ 1: N is good of kind 1; W/x and W/tail_r have values < V(W) by induction and by the first part (c, n, h are in W, so tail_r ∈ S(W)); v(L), ℓ < V(W). So all members of N are < V(W), and the stage is lower. ∎
[`upper_seeds.py`: 778 steps, all down, all values in M_ℓ; 40,131 allowed terms, none lost; 27 of 80 seeds with canonical codes were cut off at 90 s and are not counted. Controls, about 17,640 terms each: N replaced by W/x: 40 lost; the box k[p;L,r] left out: 51 lost.]

**End.** Let (t_n) be terms of canonical trees without i < j and t_i ⊑ t_j. No t_n is c but perhaps the last one, as c ⊑ all; so none is. W_{n+1} = W_n/t_n is defined, and V(W₁) > V(W₂) > … in M_ℓ. ∎

**Corrections (2026-12-24, 20:40; from a critical reading of Lemmas 5 and 6 by lane D: no step fails).**
1. Kind 2 uses G([]) < v(L), strictly, for each L in a box k[∗;L,∞]: if L/b is empty and the box is dropped, q goes from G([v(L)]) to G([G([])]). The text did not say it. If the box k[∗;L/b,∞] is kept also for an empty L/b, as in the Lean definitions, v(L/b) < v(L) is enough.
2. The value of {n} is ⟨0; G([]), G([]); [G([]), seed]⟩, and not G([G([]), seed]). Nothing depends on it.
3. One t can lie in several boxes of W. The text replaces each of them. The Lean text of SO replaces the first one in the list and keeps the others; W/t is then larger, Lemma 5 holds all the more, and the value still falls, because one member is replaced by smaller ones.

## 5. The labels take all values below ℓ

**Terms T_v:** a constant o; a pair p(x,y); symbols v_m(x), m ≥ 2. Order ⊴: o ⊴ all; into a part; p(x,y) ⊴ p(x′,y′) straight or crosswise; v_m(x) ⊴ v_j(y) if m ≤ j, x ⊴ y.

**The map ρ from expressions < ℓ to T_v**, with σ for sums: ρ(seed) = o, ρ(φ_j(s)) = v_{j+3}(σ s), σ[] = o, σ((a)::r) = p(v₂(ρ a), σ r).
**Lemma 7.** ρu ⊴ ρv ⟹ u ≤ v.
*Proof.* One induction on the right side, with: (B) ρu ⊴ σt or v₂(ρu) ⊴ σt ⟹ t ≠ [] and u ≤ the first atom of t [for u ≠ seed in the first form]; (E) v₂(ρu) ⊴ ρv ⟹ u ≤ v; (C) σs ⊴ ρv ⟹ s ≤ [v]; (D) σs ⊴ σt ⟹ s ≤ t.
 v = φ_j(s′), ρv = v_{j+3}(σs′). ρu into σs′: (B), u ≤ an atom of s′ ≤ v. At the root u = φ_i(s), i ≤ j, s ≤ s′ by (D), so u ≤ v (F 8.6). (E): into σs′ by (B); at the root ρu ⊴ σs′, so u ≤ v, or u = seed. (C): σs begins with p, so σs ⊴ σs′, s ≤ s′ ≤ [v].
 t = (b)::r′. (B): into v₂(ρb): then ρu ⊴ ρb, or v₂(ρu) ⊴ ρb, (E); or into σr′. (D), s = (a)::r: into v₂(ρb): σs ⊴ ρb, (C); into σr′: s ≤ r′. Straight: a ≤ b, r ≤ r′. Crosswise: v₂(ρa) ⊴ σr′, so a ≤ first atom of r′ ≤ b; and σr ⊴ v₂(ρb), so r = [] or r ≤ [b]. If a < b, s < t. If a ≡ b, then b ≤ the first atom of r′, so r ≤ [b] ≤ r′. ∎

**The map τ from T_v to exponents below ε₀.** f(x) = ω^(x+1) = K(0,K(x,0)); T₀ = 0, T_{m+1} = ω^(T_m) = K(0,T_m), so rd T_m = m. π(x,y) = f(x)+f(y), the larger first, = K(f(x),K(y,0)). **τ(o) = π(0,0), τ(p(x,y)) = π(τx,τy), τ(v_m(x)) = f(π(τx,T_m)) + ω^(T_m) = K(f(π(τx,T_m)),T_m).** These are normal forms, as T_m ≤ π(·,T_m)+1.
**Lemma 8.** τs ≤ τt in E ⟹ s ⊴ t.
*Proof.* Write x, y for values of τ.
 (i) x ≰ T_m: x has a node K(P,b) with P ≠ 0, in T_m all first parts are 0. The same for f(x), K(x,0), π(x,·).
 (ii) f(x) ≤ f(y) ⟹ x ≤ y, K(x,0) ≤ K(y,0) ⟹ x ≤ y. If K(P,b) with P ≠ 0 and b ≠ 0 goes into f(y), it goes into y.
 (iii) π(x,T_m) ≤ π(y,T_j) ⟹ x ≤ y: into a part by (ii) and (i); at the root the second parts give one of the two, by → the first parts the other; x to T_j is excluded by (i).
 (iv) If m ≥ 2 and (f(y),m) → (Q₁, rd q) for a node K(Q₁,q) inside a value of τ, it is the root of some τ(v_j(z)), j ≥ m, and f(y) ≤ f(π(τz,T_j)): the other nodes have rd q ≤ 1 or first part 0.
 Induction on t. t = o: τo = K(f(0),K(0,0)); by (i) nothing goes into its parts, and at the root K(y,0) ≤ K(0,0) or T_m ≤ K(0,0), m ≥ 2, is false.
 t = p(a,b). s = p: into a part means into τa or τb by (ii); at the root (ii) gives the pairs, straight or crosswise. s = v_m(x): at the root T_m ≤ K(τb,0) and (f(π(τx,T_m)),m) → (f(τa),1); as m ≥ 2, it goes into a node inside, by (iv) τ(v_j(z)) in τa with j ≥ m, and τx ≤ τz by (ii), (iii). So s ⊴ v_j(z) ⊴ a.
 t = v_j(a). s = p(x,y): into f(π(τa,T_j)): into π(τa,T_j), so into τa, or at its root one of τx, τy ≤ T_j, against (i). At the root: K(τy,0) ≤ T_j, against (i). s = v_m(x): into f(π(τa,T_j)): as for p, by (iv) into τa. At the root: T_m ≤ T_j, so m ≤ j, and π(τx,T_m) ≤ π(τa,T_j), so τx ≤ τa by (iii). ∎

For q < ℓ put a(q) = τ(ρ(q)). So a(q) ≤ a(q′) in E ⟹ q ≤ q′. [`lowmap.py` (1): 56,026 embedded pairs, 0 false; control, v_m with the tail T₂ for all m: 729 false.]

## 6. covcSent ⟹ no descent in M_ℓ

**Terms T_k:** c, g x, h x y, f x y z as in SO, and κ_a(x) for exponents a < ε₀. Order ⊴ as in SO 3 (exchange in h), and κ_a(x) ⊴ κ_{a′}(x′) if a ≤ a′ in E and x ⊴ x′.
**Sources:** J as in Lean (`Ksw.J`): c ↦ empty move, g ↦ raise, f(x,y,z) ↦ ⟨x,y,[z·ω]⟩, h(x,y) ↦ ⟨seed,seed,[x,y]⟩ sorted; and **κ_a(x) ↦ ⟨seed, seed, [J x · ω^(ω^(ω^(a+1)))]⟩**, with the label b = ω^(a+1), so rd b = 2 for all a. They are canonical: a sum with one term and an exponent ≠ 0 is reduced (`Kcn.tid_red`).
**Lemma 9.** Tree of J s in tree of J t ⟹ s ⊴ t.
*Proof.* As `Ksw.Z_both`, by induction on t; Z x is the tree of J x, with root b₂ or b₃. New: let N_a(x) = b₁(b₀(Z x, tail₂, a₀), E_b, a₀), so Z(κ_a x) = b₂(a₂,a₂,N_a(x)). The trees E_b and tail₂ contain no b₂, b₃, so nothing that contains a Z x goes into them.
 - (★) N_a(x) into Z t ⟹ κ_a(x) ⊴ t. It has root b₁ and second place E_b ≠ atom. In c, g, h, f it can go only into the parts: the only b₁ there is b₁(Z z, a₁, a₀), and E_b ≰ a₁. In κ_{a′}(x′): into Z x′, or at the root of N_{a′}(x′): then E_b ≤ E_{b′}, so f(a) ≤ f(a′) and a ≤ a′ by (ii), and b₀(Z x, tail₂, a₀) goes into b₀(Z x′, tail₂, a₀), at the root or through Z x′; both give Z x ≤ Z x′.
 - Z s into Z(κ_{a′} x′): not at the root unless s = c, or s = κ_a x with (★), or s = h x y with b₀(Z x, Z y, a₀) into N_{a′}(x′); this goes into Z x′ (Z y ≰ tail₂), and there h x y ⊴ x′ as in Lean. Else Z s goes through N_{a′}(x′) into Z x′. ∎
(In general labels a term with a longer tail can go in through a part inside; here all tails are equal, and then this gives nothing new.)

**The map I** from M_ℓ to T_k: as in SO 3 at stages 0 and 1, and with z = g c
> I⟨2;seed,q;s⟩ = g(f(z,z,L s)) if q ≡ ℓ; κ_{a(q)}(f(z,z,L s)) if q < ℓ.
**Lemma 10.** I u ⊴ I v ⟹ u ≤ v. *Proof.* SO Lemma D, with the same four statements. Only v = ⟨2;seed,q′;s′⟩ is new; v₀ = ⟨0;seed,seed;s′⟩ ≤ v. Into the part I v₀: u ≤ v₀ ≤ v; for L s: s ≤ [(v₀,0)] ≤ [(v,0)]. At the root u = ⟨2;seed,q;s⟩ with the same symbol, so q ≡ q′ ≡ ℓ or q ≤ q′ (section 5), and I u₀ ⊴ I v₀, so u₀ ≤ v₀ and s ≤ s′. So u ≤ v (F 8.6). ∎
**End** as in SO 3: a descending sequence in M_ℓ would give a sequence of canonical codes without a covered pair. ∎
[`lowmap.py` (2): 3,595 sources, all canonical; 35,378 embedded pairs, 0 false. Control, one label for all q: 8,527 false.]

## 7. Over RCA₀

M_ℓ, ≤ on E, the maps, names, W/t, the descriptions of ranked sets and their values are given by programs that RCA₀ proves total: X/t by recursion on t, for finitely many described sets at each step. The lemmas are inductions for statements without set quantifiers that are decidable or Π⁰₁. The sequences W_n and I(v_n) exist by Δ⁰₁-comprehension. As in SO, no bound on sizes is used.

## 8. What this does not say

- Nothing on `ntSent` beyond ntSent ⟹ covcSent. (The converse is not derivable in ACA₀ with induction for all formulas: `Gts.SepKG.full_covc'` [Lean, no second reader yet].)
- That M_ℓ has the type φ(1,1,φ(ω,0)+1,0) is a reading. It agrees with KS: between φ(1,1,λ,0) and φ(1,1,λ·ω+1,0), with λ = φ(ω,0).
