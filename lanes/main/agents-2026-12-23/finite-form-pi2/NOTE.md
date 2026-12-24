# finite-form-pi2: the finite form as ∀k ∃n over a bounded formula

24 December 2026, Claude (Opus 5.6), subagent. Section 1 was written before the Lean part.

## 1. By hand

**Which functions need a table.** All that are given by recursion: for `Ls`, `leng`, `nth`, `app` a table over the tails of a list; for `Rcg` the parser `DD`, the stream `St`, the rows `RR`, `wr`, `Tb`, the maps `act`; for `Cov` in addition `sh`, `sA`, `rd` and `Emb`; for `Der` and `need` the functions `ins`, `ng`, `rem`, `app`, `need` and the relations `Tm`, `Fm`, `Oc`, `Mem`, `Der`; for `HDer` the same kind.
The present formulas (`Af` in `FnfArr`) say "some table s satisfies the clauses, in each table s′ that extends s". This has a quantifier over all s′, so the shape is not visible.

**Tables with a bounded condition.** The clause for x uses the function at arguments y with μ(y) < μ(x), y < B(x) only. Call s *closed* if for each entry x of s, all y < B(x) with μ(y) < μ(x) have an entry in s. A closed table in which each entry satisfies its clause *in s itself* gives the right values, by induction on μ; and such a table exists for each x (the table that `tab_iff` builds is closed). All quantifiers in "closed and correct" are bounded, once μ, B and the clause are given by formulas of the same kind. So "y = F(x)" is ∃s (bounded).

**Both sides.** Let a relation P be *decidable* here if P and ¬P are each ∃x θ with θ bounded, one θ for all models of RCA₀. A total function whose graph is ∃x θ is decidable: y ≠ F(x) iff some z ≠ y is the value. The class is closed under ¬, ∧, ∨, functions put into relations, quantifiers ∀x < F(v), ∃x < F(v) (for ∀ by bounding, that is Σ⁰₁ induction), and the recursion above.

**A bound for the sequences inside RCA₀: there is one.** In `kruskal-above`, `list_cap` used arithmetical comprehension, only because it was stated as "there is a bound". With the function rep(c, 0) = 0, rep(c, m+1) = cons c (rep(c, m)), which is total in RCA₀, the claim "a list with at most m entries ≤ c has a code ≤ rep(c, m)" is bounded in L, m, and strong induction of RCA₀ is enough. The entries are bounded in RCA₀ already (`sb_RR`). So a recognized tape with at most N rows has a code ≤ cap(N), an explicit function; and the sequences may be taken as lists L of n tapes, so L ≤ rep(cap(N(k, n)), n), where N(k, n) bounds the numbers of rows: k + n, and 2^((k+1)^n) for the other form.
Hence "each sequence of n tapes with the bound on the rows has a good pair" is decidable, and the finite form is ∀k ∃n over a decidable part; its two number quantifiers ∃n ∃x can be joined.

**Consistency.** "No d with Der(d) and need(d) = 0" is ∀d over a decidable part, so ∀x θ with θ bounded.
