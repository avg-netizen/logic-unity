# finite-models: the chain of FINITE PROOF inside every model of RCA₀

Target: the proof of `finite-proof-second/PROOF.md` in Lean, in every model of RCA₀ (`RoadWeakBaseModel`), without a new library. Grades: [Lean], [hand], [computation], [conj].

## 1. Plan

**One recursion theorem is enough.** `rec_size` (module `FinRec`): for functions μ, b, h of the model there is a function F of the model with F x = h x ⟨F y : y < b x, μ y < μ x⟩. This is Lemma R′ of PROOF.md.
Functions of the model are the functions whose graph is a bounded formula with sets as parameters. Such formulas are closed under Δ⁰₁ definitions (`Sig0.of_delta`), so a new function can be used at once in the next formula, recursion or induction.

**Where are trees of unbounded depth used, and do sequences help?** Everywhere: trees, expressions, sums, notations, scripts, sources. But a tree is just a number: `cons x y` = pair x y + 1 has parts smaller than itself. So the size of an object is its code, recursion on objects is
recursion on smaller numbers, and sequences are used only once, inside the proof of `rec_size`. A representation of trees by sequences (positions, or Polish notation) would avoid no recursion and would make each clause longer. Sequences remain useful for tapes (rows, words), where parts are cut out and lengths matter.

| Objects | Code | Recursion | Module | Lines (estimate) |
|---|---|---|---|---|
| recursion, induction, functions in formulas | | | `FinRec` | 300 |
| trees, ⊴, KT(Σ); on ℕ: `Four`, `Four.Emb` | atom `cons 0 i`, node `cons (j+1) (x,y,z)` | smaller codes; ⊴: smaller sum of two codes | `FinTree` | 250 |
| notations: order; expressions, sums; comparator | 0 or `cons e (cons n r)`; 0 or `cons n (p,q,c)`; list of (o,e) | smaller sum of two codes, both comparators in one function | `FinCmp` | 250 |
| L1 (section 5) | | induction on sums of codes | `FinOrd` | 700 |
| the same on ℕ: `cmpExpr`, `cmpCnf` | | | `FinStd` | 200 |
| notations: +, ⊙, normal forms, laws N1–N5 (section 4) | as above | smaller codes | `FinNota` | 500 |
| ⊕, ⊙ on sums, scripts, live, sel, cnf, `process`, `read`, sum_K, A, E, sh, p⟨n⟩ (sections 2, 3) | scripts: tag and two parts; sources: tag and parts, K and w lists | smaller codes; `process` with its result as argument: R′ on (x,t), size t; p⟨n⟩: R′ on (n,p), size p | `FinScript`, `FinSource` | 600 |
| the same on ℕ | | | `FinSourceStd` | 400 |
| (5), (6), (C0), (7), (b\*) (sections 6, 7) | | Π⁰₁ inductions | later | 900 |
| tidy, real, digits, rows, print, parser; L2 (section 8), linearity (9) | tapes: lists of rows | R′; parser: section 3, items 5 and 9 | later | 2500, the least certain number |
| chain (section 10) | | `no_descent` of `RoadWeakBaseChain` | later | 100 |

Order of the modules: as in the table.

