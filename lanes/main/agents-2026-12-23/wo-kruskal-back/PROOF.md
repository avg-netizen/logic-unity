# From the well-order of the canonical codes to Kruskal's theorem for c, g, f

[hand; tested by program: `scratch/boxes.py`; since 24 December, 17:00 CST, proved in Lean: `nd_gf_prv` in `RoadWeakBaseWoBackSen.lean`] Claim: RCA₀ derives `ndSent ⟹ gfSent`. Terms: c, g x, f x y z, with the embedding ⊴ of `KTm.Le`. A finite sequence is *bad* if no earlier term is embedded in a later one. The map sends a bad sequence (t₁, …, tₙ), n ≥ 1, to an expression V(Wₙ), and V(Wₙ₊₁) < V(Wₙ).
It is the map behind Theorem 2.2 of Rathjen and Weiermann and Theorem 6 of Van der Meeren, Rathjen and Weiermann, in a form without images of terms: only the *sets* of terms that are still allowed get names.

**1. Names.** A name W is a finite list of boxes g[p] and f[p,q,r]. Each place is *free* or holds a name. The set S(W) of terms: c ∈ S(W); g x ∈ S(W) iff x ∈ S(p) for some box g[p]; f x y z ∈ S(W) iff x ∈ S(p), y ∈ S(q), z ∈ S(r) for some box f[p,q,r]; where S(free) means S(W) itself. This is a recursion on the term. W₀ = {g[free], f[free,free,free]}; S(W₀) contains all terms.

**2. The step.** For t ∈ S(W), t ≠ c, take the first box B of W that contains t. W/t is W without B, and with a new box for each place i of B: there p_i is replaced by p_i/t_i (by W/t_i if p_i is free); if t_i = c, the new box is left out. Recursion on t.

**3. Lemma A.** t, s ∈ S(W) and t ⋬ s give s ∈ S(W/t) (so t ≠ c). *Induction on t, for all W; inside, induction on s.* s = c: clear. Let s be in the box B′. In a free place of B′ stands a part s_j ∈ S(W) with t ⋬ s_j, so s_j ∈ S(W/t). If B′ ≠ B, the box is still there. If B′ = B, then t and s have the same symbol, so t_i ⋬ s_i for some i, and s_i ∈ S(p_i/t_i) by the hypothesis for t_i. So s is in the new box for i. ∎

**4. Values.** Expressions ⟨n;p,q;s⟩, seed 0, sums s with all exponents 0, written as multisets of atoms (the comparison looks at the sorted list). G(s) = ⟨0;0,0;s⟩. For a box b let m(b) = G({V(p) : p a place of b that holds a name}). For l ≤ 3 let A_l be the multiset of the m(b), b in W with l free places.
 V(W) = ⟨0; G(A₂), G(A₁); A₀ + {0}⟩ if A₃ is empty, and V(W) = (G(A₀ + {0}))⁺ if not, where u⁺ is u with all stages raised by one.
The extra atom 0 is needed: without it V(W) can equal the value of one of its parts (fixed points), and the test fails.

**5. Order.** Facts used: (a) G(s) < G(s′) iff s < s′ lexicographically; so a multiset gets smaller if one member is replaced by finitely many smaller ones. (b) u⁺ < v⁺ iff u < v, and u ≤ u⁺. (c) Atoms of V(W) are below V(W), and if all v_i < V(W), then G({v_i}) < V(W). (d) A value of the first kind is below another one if the triple (A₂, A₁, A₀) is smaller, compared in this order, and its atoms are below it. (e) A value of the first kind is below one of the second kind if its atoms are.

**6. Lemma B.** t ∈ S(W), t ≠ c, with the property "if A₃ is not empty, then it has one member, and A₂ and A₁ are empty" for W and for each name in W, gives V(W/t) < V(W), and W/t has the same property. *Induction on t.* Let B have l free places. The new box for a place that holds p has l free places, and m gets smaller, since V(p/t_i) < V(p). The new box for a free place has l − 1 free places and the new value V(W/t_i), which is < V(W) by the hypothesis. So A_l gets smaller, the A_k with k > l stay, and all new atoms are below V(W) by (c). If A₃ is not empty: either l = 0, then A₀ gets smaller, use (b); or l = 3, then W/t is of the first kind, use (e). Otherwise use (d). ∎
For W₀ no value is needed: W₁ = W₀/t₁ has the property (t₁ = g x: the box g[free] goes; t₁ = f x y z: the box f[free,free,free] goes, and A₃ is empty; the names in the new boxes are quotients of W₀ again, so this is an induction on t₁).
**In the Lean version** g x is the tree with c in two more places, and its box holds the empty name there, whose only term is c. So all boxes have three places and there is one case instead of two; the values get two more atoms V(∅) for such a box, which changes nothing in the proof.

**7. End.** Let (t_n) be a sequence without i < j, t_i ⊴ t_j. Then t_n ≠ c for all n, W_{n+1} = W_n/t_n is defined by recursion from the sequence, and by Lemma A all t_m with m ≥ n are in S(W_n) (induction on n; the statement is Π⁰₁). So V(W₁) > V(W₂) > …, a descending sequence of printable expressions, so of canonical codes. ∎

**Over RCA₀.** S, W/t, V are functions on codes, defined by recursion on the code with finitely many earlier values: primitive recursive. Lemmas A and B are inductions on t for statements "for all W (and s)" with a decidable part after the quantifier, Π⁰₁. Sizes: W/t has at most 2 boxes more than W; nothing else is bounded, and nothing has to be.

**The expressions reached.** Those with stages from 0 up to the depth of the A₃-nesting. All stages occur: a box in A₀ can hold a name of the second kind. This is why φ(1,0,0,·), that is the raise, is needed once for g and f together, and why the notations of `lower-phi` (stage 0 only) are not enough.
