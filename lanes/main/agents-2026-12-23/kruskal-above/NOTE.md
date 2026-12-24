# kruskal-above: Π¹₁-CA₀ derives KT(Σ) and the covering of recognized Mixed tapes

24 December 2026, Claude (Opus 5.6), subagent. Section 1 was written before the Lean part.

## 1. The argument by hand

**System.** RCA₀, and for each arithmetical formula θ(a, X, p, V) (no set quantifiers; number parameters p, set parameters V): {a : ∀X θ} exists. With a dummy X this contains arithmetical comprehension.

**Setting**, in a model 𝔐. T is a set of trees (codes, numbers), E a relation of the model on T, transitive. "Sequence" means a function of 𝔐. Bad: no i < j with E(Gᵢ, Gⱼ). Each t in T has a label c(t) < B. Either t is a *leaf*: E(s, t) for each s in T with c(s) = c(t). Or t is a *node* with branches k₁t, k₂t, k₃t in T, smaller than t as numbers, and
- (sub) E(s, kᵢt) gives E(s, t);
- (cong) if c(s) = c(t), s is a node and E(kᵢs, kᵢt) for i = 1, 2, 3, then E(s, t).

**Claim.** No sequence in T is bad.

1. *The set of extendible sequences.* S = {s : there is a bad sequence G in T with G(i) = sᵢ for i < length of s}. **(C1) comprehension for ∀X θ**, for the complement of S: "each X is not a function, or leaves T, or has a good pair, or differs from s below its length". Parameters: T, E, and the set of the entries of s. This is the only use of a set quantifier in the whole proof.
2. *The leftmost branch.* Assume a bad sequence exists; then the empty sequence is in S. From s in S of length n go to s⌢y in S with y least. **(C2) arithmetical comprehension** makes "y is least with s⌢y in S" a condition with set parameters, so primitive recursion of RCA₀ gives the whole branch L. Each beginning of L is in S (induction for a formula with set parameters). So L is in T and bad, and: if G is a bad sequence in T that agrees with L below n, then L(n) ≤ G(n).
3. *Branches.* Let κ be strictly increasing with all L(κ i) nodes, and k one of the three branch functions. Then there are i < j with E(k L(κ i), k L(κ j)). Otherwise let n = κ 0 and G = L(0), …, L(n − 1), k L(κ 0), k L(κ 1), …. G is in T. It is bad: two early members, L is bad; two late ones, by assumption; Lₐ early and k L(κ j) late: E(Lₐ, k L(κ j)) gives E(Lₐ, L(κ j)) by (sub), and a < n ≤ κ j. So L(n) ≤ G(n) = k L(n) < L(n). Only RCA₀ is used.
4. *Thinning.* Let D be an unbounded set of numbers, R a transitive relation of the model on it, such that each strictly increasing sequence in D has i < j with R(κ i, κ j). Then some unbounded D′ ⊆ D has R(a, b) for all a < b in D′. **(C3) arithmetical comprehension** for W = {a in D : no b > a in D with R(a, b)}. An increasing enumeration of W would have no good pair, so W is bounded. Above the bound each a in D has a later b with R(a, b); recursion gives a sequence, transitivity gives all pairs. **(C4) arithmetical comprehension** for its range D′.
5. *Labels.* Some label c₀ < B is taken by L at unboundedly many places: otherwise for each c < B there is a bound for its places, and bounding gives one bound for all c < B. **(C5) arithmetical comprehension** for "all places of the label c are below b". Let D₀ be the set of places of c₀. If one of these trees is a leaf, say L(b), take a > b … no: take two places a < b in D₀; if L(b) is a leaf, E(L a, L b) holds. So all but the first place of D₀ carry nodes.
6. *End.* Thin D₀ for k₁, then for k₂ (relations E(kᵢ L a, kᵢ L b)), by 3 and 4. By 3 for k₃ there are a < b in the last set with E(k₃ L a, k₃ L b). By (cong) E(L a, L b), against badness.

For KT(Σ): c(t) = i for the constant number i, and P + j for a node with label j; B = P + Q. Transitivity of the embedding: induction on codes. P and Q may be any numbers of the model.

*Source:* the usual proof by a minimal bad sequence; I wrote it from memory, no text was compared.
