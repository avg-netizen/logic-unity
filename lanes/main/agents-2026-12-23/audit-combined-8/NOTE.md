# audit-combined-8: second reader for `RoadWeakBaseClr*` and for the counts of `RoadMixedCost*`

24 December 2026, Claude (Opus 5.6), subagent. Not the author of either part. Read: (a) agent B's `MinD`, `AnyMin`, `OneMin`, `MinFun`, `SdC`, `SdL`, `Iso`, `PrD`, `PrL`, all formulas of `ClrSen` with their `tru_…`, and the statements listed in the task; (b) agent D's `rl`, `nE`, `nX`, `nC`, `nCmp`, `nT`, `nTs`, `sz`, `ssz`, `esz`, `nsz`, `segs`, the statements `move_local`, `descend_local`, `canonical_shortest`, `rewrite_len`, and section 5 of N:mixed-cost.

**No error** in a definition, a formula or a Lean statement. **One error in a text that is already in ROADMAP-DETAILS** (a1), and one step count by hand that is too small as written (b1). No conclusion changes.

## Errors and missing things

**(a1)** "N(X) is the union of the N(X↾s) if X has no greatest element" is false for X = ∅: the union is empty, but 0 is a name over ∅ (`zero_name` in `scratch/Clauses.lean`). `ord_lim` and `limX` have the hypothesis that X is not empty; the text in ROADMAP-DETAILS and the table of N:clos-rest leave it out.

**(a2)** The clauses determine the order type only from outside. For a well-order X on ℕ they do, see below. In a model of RCA₀ nothing is proved, as point 5 of N:clos-rest says. For linear orders that are not well-orders the clauses are true but determine nothing: there the limit clause is not a recursion.

**(b1)** Section 5 says that a script is built with O(n²) operations, since a step does not enter exponents. But `process` tests `a.live` for the exponent a of every loop that it meets, and this test, as written, can visit up to about 2n nodes of a. That gives O(n²) for each letter and O(n³) for the word. O(n²) is right if each node stores whether it is live. A program in Lean has to do one of the two.

**(b2)** `nE` does not count the comparisons of notations below ε₀ (`cmpNONote`, `0 < e`). Each counted call of a function on sums makes at most one `cmpNONote` (two comparisons of notations) or one test. So there are at most 4·ℓ·m of them, each linear in the number of terms, which is at most ℓ or m [hand]. "At most 2·ℓ·m calls" is right for calls of the three functions of the comparator; the sentence for the page should say this. The same holds for `calls_tidy`. The computation of the fuel (`wt`) is not counted either.

**(b3)** `move_local` says that the *result* of `readMove` depends only on the values of the reader on segments, for a reader that is sound. It does not speak about calls. For a program with a table for the segments this is exactly what is needed: the table may answer anything elsewhere. The first reader must be `Sound`; the second need not be.

**(b4)** The number of stages of raise (the number in `Expr.move`) and coefficients are not in `esz`, `nsz`, `wt`. Both are at most ℓ (section 3 of the note says it for coefficients).

All readers so far are sessions of the same model as the authors.

## (a) Definitions and formulas

- `MinD`: c is a copy, and a copy c' with c'(p) ≤ c(p) at all places is c. Since names are linearly ordered, this is "no other copy is place by place below". For n = 0 the only copy is the empty tuple; the hypothesis 0 < n in `min_ex` and `MinFun` loses nothing.
- `AnyMin`, `OneMin`: C is a set of the model, not empty, all its elements copies; minimal inside C. In `AnyMin` D is any number, also one that is no table.
- `MinFun`: F may depend on the well-order, and serves all D at once. A D without a copy gets any value.
- `SdL`: e is increasing and lists exactly the seed places p < n. The bound p < n + e + 1 loses nothing, since the entries of e are at most e. So m is determined by D. `SdC`: at the place e(i) stands the name of the seed t(i). In `seed_least` D satisfies `AxD`, t is increasing; the least copy is least among those with *these* seeds.
- `Iso`: total function of the model, onto, order kept in both directions on D; injective, since both orders are linear in all uses. `PrL`: first place first, so the type of `PrD` A B is type(B)·type(A). With the first factor N(∅) this is N(X∖{z})·N(∅), as claimed.
- `ord_zero` holds for every set L, since no element of L is used.
- `dec_ex`: the seven relations of P are all false at the one place; for a sum "x + x = x" excludes x = 0, "closed" excludes 0 and 1, "indecomposable" excludes one term. So the copies are exactly the names with at least two terms.

Formulas (variables from the innermost quantifier): in `seedX` D, m, e, t = v3, …, v0, then the copy. In `succX` D, L, D₀ = X2, X1, X0, and after `∃F` one more each. In `limX` the bound set D₀ is universally quantified under `∃s`; since D₀ is determined and exists, this is the same as "for some". `any1X` has D outside the set quantifiers, `anyX` inside; no difference. The right sides of all `tru_…` are the statements of the theorems, or `AnyMin`, `MinFun`, and `∀ P, fst P = 1 → OneMin P`. `restX` has the ten parts of the table.

**Do the clauses determine the order type?** On the ordinals yes [Lean, `clauses` in `scratch/Clauses.lean`]: if f(0) = ω^(ω^ω), f(a+1) = f(a)·f(0), and f(a) is the least upper bound of the earlier values for limits a, then f(a) = ω^(ω^ω·(1+a)) for every a. From `ord_init` and `ord_lim` one gets the third hypothesis: for a limit X the N(X↾s) are initial parts, their union is everything, and each X↾s is a well-order of smaller type, to which the clauses apply again [hand]. So on ℕ they agree with `type_nor`, which N:clos-rest had claimed without proof.

## (b) The counts

- **`nE`, `nX`, `nC`, `nT`, `nTs`, `sz` count every call** [Lean, `scratch/Cnt.lean`]. I wrote copies of `cmpExprFuel`, `cmpCnfExprFuel`, `cmpCnfFuel`, `tidy`, `tidySum`, `cnf` that add 1 to a counter when they are entered, clause by clause from the library. Theorems `count`, `cT_eq`, `cc_eq`: the value is the library's, the counter goes up by exactly D's number. In `tidy` the comparisons of `collapse` are included; `collapse` and `leading` themselves are not counted as calls.
- `sz` is the number of nodes, so of calls of `cnf`. `scriptToCnf` enters the same nodes once each, partly through `cnf`; so `script_size` is right for `toExpr`, and 2^(m+3) − 5 > 2^(ℓ/2 − 20) for ℓ = 2m + 43, m ≥ 1.
- `ssz` counts a child at each letter that names it, with that letter. A child that no letter names is not counted; the parser returns none (`pack`).
- `rl` is tied to the tapes by `rows_len`, so it needs no trust.
- `canonical_shortest`: p and q legal, equal rank for the F of `Jumps T F`; the conclusion is on tapes over the same T. `rewrite_len`: same base step for reading and writing. Both say what the text says.

**Section 5.** The claim that `St` is called at most once at each position is right. I went through the proof with the definitions:
- Every row of a step of any stage begins with the label 3 or is `node(j, ·)` = (0,1,2,j,…) with j ≥ 5; its first row begins with 3 (induction on the stage: `T`, `Bl`). The labels 3 and 4 are below o and are not moved, so the first row of a child block contains 3, and a link row does not.
- A payload row has labels 0, 1, 2 or at least o + W, and o + W comes from 3 only: 3 goes to 3 + min(o−3, o−4+λ) = o, since λ ≥ 1; larger labels go to at least o + λ.
- If two divisions differ first by two children with n < n' payload rows, the first division has a next event at row n, since both reach a common later position. It is no child. If it is a link, its fourth label is at most o + W, so it is o + W, and row n of the second payload is (0,1,2,3,…) with n ≥ 5.
- No row of R(k,p) other than row 0 has this form: in the seed by inspection; in a move the rows of the first part by induction, rows of steps and of `Bl` by the first point, shifted rows because 3 has become at least 5, links because their fourth label is at least 9. The note has the induction in one line; "a row of a step" needs the first point, which is not written there. Now it is proved for all stages, not only computed for 0 to 2.

The numbers: fuel at most ℓ − 20, stages at most (ℓ−15)/6 + 1, segments (ℓ+1)²; for one entry at most (ℓ+1)²/2 pairs with at most (ℓ+1)² look-ups each, and at most ℓ+1 others. So (ℓ+1)⁸ is right for ℓ ≥ 21. For the program in Lean: `(p.rows T)` need not be computed again, since it is the segment that was read (soundness).

Twelve mentions of the earlier step in `largeRows`: 2 in `capStep`, 6 in `movePosition`; right.

## Checks

`scratch/chk.sh Cnt`, `scratch/chk.sh Clauses`: exit 0, only the three standard axioms, no `sorry`.

## Suggested text

ROADMAP-DETAILS.md. Old: "and N(X) is the union of the N(X↾s) if X has no greatest element". New: "and N(X) is the union of the N(X↾s) if X is not empty and has no greatest element; on ℕ these clauses determine the type ω^(ω^ω·(1+α)) (N:audit-combined-8)".

In the texts on comparison. Old: "comparing them takes at most 2·ℓ·m calls". New: "comparing them takes at most 2·ℓ·m calls of the functions on terms and sums, comparisons of notations below ε₀ not counted". And "not audited" can become "second reader: N:audit-combined-8" for `RoadMixedCost*` (counts and statements) and `RoadWeakBaseClr*` (definitions, formulas, statements).
