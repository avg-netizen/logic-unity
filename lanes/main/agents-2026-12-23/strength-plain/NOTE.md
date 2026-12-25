# strength-plain (lane F, 25 December 2026)

The lower bound for the core of Rₙ with addition, in a form that can be checked without knowing this repository [Lean, no hypotheses]. **To be read:** `lean/LogicUnity/CrossRepo/RoadStrengthPlain.lean`, and sections 1 and 3 of `RoadOrderThreePlain.lean` (≤ₖ, isominimal sets, core), which it imports. Nothing else is needed but mathlib. The conjunction of all statements is `Results`, proved as `Strength.strength` in `RoadStrengthPlainProof.lean`; axioms propext, Classical.choice, Quot.sound.

| File | Content |
|---|---|
| `RoadStrengthPlain` | 23 definitions, 10 statements, no proofs |
| `RoadStrengthPlainMat` | matrices, expansion, standard matrices, order: the same as those of the project (`expands_up`, `matIso`) |
| `RoadStrengthPlainProof` | order types, cores, chains, 1^∞; `strength` |

Built, no name clashes. Rows 33, 35 to 38 not touched; no safeguard stop. The proofs are bridges to `PatMat.Add.addVal_lt`, `type_std_le_of_chains`, `RoadChainsTwo.core_lt_chain`, `RoadTwo.type_two_oneInf`. **Two points are new:**

* `addVal_mem_cov`: the value of a matrix lies also in the core by *coverings*, a subset of the core. So the bound holds for the order type of that smaller set, for all n ≥ 1.
* `core_eq`: for every n the core in the sense of Carlson 2009, Definition 2.6 (`OrderThree.Core n true`), is `canonicalCore n true`. So `canonicalCoreType` in all earlier theorems is the type of the plain core.

## 1. Statements

| Statement | Name |
|---|---|
| A[n] exists and is unique | `ExpansionUnique` |
| The standard matrices with at most N rows are (0…0)(1…1)…(k…k) with N rows and what arises from these by expansions | `FromStairs` |
| They are well-ordered, each core has an order type, and the types are unique | `Types` |
| **For n ≥ 1 the standard matrices with at most n+1 rows have order type at most that of the core of Rₙ⁺** | `Bound` |
| The same for the core by coverings, n ≥ 1 | `BoundCov` |
| The same for the core by sets that lie below all their copies, n = 2, 3 | `BoundLeast` |
| If a set of ordinals contains a chain of order n of each finite length, every ordinal above all its members is at least the type of these matrices | `BoundChains` |
| All forms of the core contain such chains | `ChainsInCores` |
| n = 2, 3: each point of the core lies below the last but one point of each long enough chain; so Λ is above the core exactly if there are chains of each finite length below Λ | `CoreBelowChains` |
| The standard matrices with at most two rows have type 1^∞ | `TwoRows` |

**Which form of the core.** "Type": the order type of the core is at least that of the matrices. "Supremum": every ordinal above all members of the core is at least that type; this is weaker, since a core need not be an initial segment.

| Core | Printed | Name | Proved |
|---|---|---|---|
| no other *closed* isomorphic set lies below | Carlson 2009, Def. 2.6 | `Core` | type, n ≥ 1 |
| lies below every isomorphic closed set | Wilken 2020, p. 421 | `LeastCore` | type, n = 2, 3 (there it is `Core`); n = 1 and n ≥ 4: not proved |
| no other isomorphic set lies below, *all* finite sets admitted | Carlson 2001, introduction (order 1) | `OpenCore` | supremum, n ≥ 1; type: not proved |
| no other covering lies below | ours | `CovCore` | type, n ≥ 1 |

## 2. Definitions and their printed source

H = Hunter, *Well-orderedness of the Bashicu matrix system*, arXiv 2307.04606v3 (opened for this note). W21 = Wilken, *Pure Σ₂-elementarity beyond the core*, 2021. For ≤ₖ, closed sets and the core see N:order-three-plain.

| Notion | Name | Printed |
|---|---|---|
| matrix ("array") | `Matrix`, `RowsLe` | H Def. 1.1 |
| m-parent, m-ancestor | `Parent`, `Anc` | H Def. 1.1 |
| C, m₀, the first column of B₀ | `Root` | H Def. 1.1 |
| ascending entries, the copies Bᵢ | `copy` | H Def. 1.1 |
| A[n] | `Expands` | H Def. 1.1 |
| BMS, the standard matrices | `Standard` | H Def. 1.1 |
| the order | `Below` | H, start of section 2: A′ < A iff A is not empty and A′ = A[n₀]…[nₘ] |
| (0…0)(1…1)…(k…k) | `stairs` | usual; for k = 1 it is H's start matrix |
| Ωₘ, Cⁿₘ(α, β), ϑⁿₘ | `Om`, `Hull`, `IsTheta` | W21 Def. 2.1, with τ = 1 |
| Θⁿ₀(k) | `nest` | W21 Def. 2.12 |
| 1^∞ = θ₀ | `IsOneInf` | W21 Def. 2.17, Convention 2.20 |
| order type, chain | `HasType`, `Chain` | usual; ours |

## 3. Where our definitions and the printed ones differ

All differences listed in N:order-three-plain, section 3, that concern ≤ₖ, closed sets and the core apply here too: Carlson's own relation of 2009 (no claim here; see N:carlson-variant), the weaker "closed" of 2009, zero, all finite sets, first-universe ordinals. In addition:

Settled in Lean:

1. **Standard matrices from the start matrices or from the longer chains.** Both give the same set (`FromStairs`).
2. **Isomorphisms or coverings.** The bound holds for both.
3. **Order type or supremum.** See the table in section 1.
4. **Order types as relations.** `HasType` says "isomorphic to the ordinals below θ". That there is exactly one such θ is `Types`.

Not settled in Lean, by reading:

5. **Rows of zeros.** Hunter's arrays have finitely many rows, and A[n] is taken "with all rows of zeroes at the bottom removed". Here a column has an entry in every row, with zeros from some row on, so that such a row is no row. "At most N rows" is then: only zeros from row N on. The project also has Hunter's version word for word, with removal, and proves that it gives the same ordered set (`Hun`, `hun_rows`, `hlt_strip`, `type_hun`; N:std-hunter). Both are isomorphic to `StdLt N` in Lean; the direct statement "plain = word for word" is not written out.
6. **Order.** Hunter defines ≤ as the least partial order with A[n] ≤ A. `Below` is the strict form he gives himself at the start of section 2. The two were compared by reading.
7. **A[n] as a relation.** `Expands n A A'` instead of a function; `ExpansionUnique` shows that it is one. For a matrix with infinitely many rows that are not zero there might be no greatest row with a parent; such matrices are not standard.
8. **ϑⁿₘ on all ordinals.** Wilken defines ϑⁿₘ(α) for α < Ωₘ₊₂ only. `IsTheta` asks for the equation for all α. The values below Ωₘ₊₂ do not depend on the others: the hull for α uses ϑₘ below α only, and ϑₖ, k > m, below Ωₖ₊₂. The functions exist and are unique for m < n (first part of `IsOneInf`; `IsTheta.eq`).
9. **1^∞ and Buchholz's ψ₀(Ω_ω)**, by which Hunter names the size of the matrices with two rows: that they are equal is taken from the literature, not proved in this form.

**Not contained:** the size of the matrices with three or more rows in terms of theories (outside theorem, `../additive-text/TEXT.md`, section 7), any upper bound for the core by a theory (for n = 2 there is one, sections 4 to 6 there: in Lean but for the count of the strength, which is by hand), and the size of the core of R₁⁺ from above.
