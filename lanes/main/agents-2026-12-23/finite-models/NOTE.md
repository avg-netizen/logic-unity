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


## 2. What is missing or weak

* **This is not yet a derivation in RCA₀.** Proved is: in every model of RCA₀ (`Model` with `RCA0`), KT(Σ) implies that the canonical codes are a well-order. For `rca_prv` the theorem must be one sentence of the language; the functions here are picked by `Classical.choose`, with clauses that fix them. The sentence is with `finite-linear`.
* KT(Σ) is a hypothesis everywhere. Nothing is proved about its strength, and no arrow is reversed.
* Second reader: the definitions up to `RoadWeakBaseFinCanon`, those of the tapes and the statement of `no_descent_codes` have one (`audit-finite-1`, no error; a session of the same model). `RoadWeakBaseFinTidy`, `RoadWeakBaseFinLin`, `RoadWeakBaseFinLinStd` were written or finished after it. The new definitions there (`HP`, `HS`, `Rd`, `Rs`) do not occur in the statements of `cod_lin` and `kt_wo`.
* That the codes are the intended ones rests on the definitions and on the agreement on ℕ. Not proved in the models: print(p) is a canonical code; the finite form at the end of section 10; good pairs of tapes under the covering (the last two are with `finite-rest`).
* **No step of PROOF.md needed more than RCA₀.** Inductions are for bounded or Π⁰₁ formulas, recursions come from `rec_size`.

## 3. Results [Lean]

All in namespace `LogicUnity.CrossRepo.WeakBase`, for every model 𝔐 of RCA₀, nonstandard numbers included. "Section" is a section of PROOF.md.

| Section | Statement | Name, module |
|---|---|---|
| 3 | recursion on size, with changing arguments and bounded fuel | `rec_size`, `rec_fuel` (`FinRec`, `FinBound`) |
| 2, 3 | trees, ⊴, KT(Σ); comparator; notations; scripts; sources, p⟨n⟩, sh; canon: functions and relations of the model | `Tr`, `Emb`, `KT` (`FinTree`); `cE`, `cC`, `cN` (`FinCmp`); `FinNota`, `FinScript`, `FinSource`, `FinCanon` |
| 4 | laws of notations, without N5 (N5 for words: `Skl.cps_spec`, by `finite-scripts`) | `NT` (`FinNota`) |
| 5 | L1: the comparator is a total preorder | `cE_T3`, `cC_T3` (`FinOrd`) |
| 6 | sums: (5a) to (5g), (6) | `FinSum` |
| 7 | Emb (sh p) (sh q) ⇒ not q ≺ p | `cover_mono`, `cover_clash` (`FinCover`) |
| 8 | (8a): tidy(e) ≡ e | `tidy_eq`, `tid_eq` (`FinTidy`) |
| 8 | (8b): the source made from e has the value e | `rea_eq` (`FinLin`), with `Skl.sm_digs` |
| 8 | (8): canon(p)⟨0⟩ ≡ p⟨0⟩ for legal p; so the order of the codes is that of their sources | `can_eq`, `cLt_iff` (`FinLin`) |
| 8 | L2: Cov(U,V) ⇒ not V ≺ U | `cov_clash` (`FinLin`) |
| 9 | tidy expressions are reduced; reduced and ≡ ⇒ equal | `rd_tidy`, `rd_unique`, `tid_unique` (`FinTidy`) |
| 9 | the canonical codes with ≺ are a linear order of the model, no hypothesis | **`cod_lin`** (`FinLin`), with `cod_eq` of `finite-tapes` |
| 10 | KT(Σ) ⇒ no sequence of canonical codes descends | `no_descent_codes` (`FinChain`) |
| 9, 10 | KT(Σ) ⇒ the canonical codes with ≺ are a well-order of the model | **`kt_wo`** (`FinLin`) |

**On ℕ:** `kt_std`, `emb_std`, `cE_std`, `cp_std`, `sh_std`, `can_std`, `sLt_std`; for tapes `cod_std`, `clt_std`, `cov_std` (`finite-tapes`). `Std.no_descent_nat`: `kt_wo` in the model ℕ gives the statement of the chain for `QiCode` and `before`, from `WellQuasiOrdered Four.Emb`; its proof does not call the earlier Lean proof of the chain. As a statement this is not new. `Std.code_ex`: the set of canonical codes of ℕ is not empty.

**Shorter than the paper proof:** the half "no descent" does not need section 8. The order compares canonical sources, so KT is applied to their trees. Section 8 is needed for L2 as stated and for linearity.

## 4. Checks

Official build exit 0 for all 18 modules (the last run: `FinLin`, `FinLinStd`, 5876 jobs). Axioms: `scratch/Ax.lean`, `Ax2.lean`, `Ax3.lean`, 68 + 18 + 17 statements, each with exactly `propext`, `Classical.choice`, `Quot.sound`. Kernel replay exit 0 for each module. No `sorry`, no `native_decide`.
Size: 4789 lines in `RoadWeakBaseFin*`, 865 in `RoadWeakBaseSkl*`; 1745 in `RoadWeakBaseTap*`: together 7399. The plan's estimate for the same parts was 6700.
Commits: 654736b, a20406b, a2ad241, 774fda4, cdf6f66, 039fba4, 9d2cf20, b9fadd5.

## 5. Suggested text

**ROADMAP.md**, row FINITE PROOF.
Old: Open: linearity of the order in the models, and the theorem as one sentence, which would give derivability in RCA₀.
New: Since 24 December also: the order of the canonical codes is linear in every model of RCA₀ (`cod_lin`, no hypothesis), so KT(Σ) makes it a well-order there (`kt_wo`) [Lean, not audited, N:finite-models]. Open: the theorem as one sentence, which would give derivability in RCA₀.

**ROADMAP-DETAILS.md**, "Toward a proof in Lean".
Old: Linearity of the order, and the theorem as a sentence for `rca_prv`, are open.
New: Sections 8 and 9 of the paper proof hold in the models too (`RoadWeakBaseFinTidy`, `RoadWeakBaseFinLin`): for legal p the canonical source has the value of p (`can_eq`), so the order of the codes is the order of their sources (`cLt_iff`) and covering excludes the converse order (`cov_clash`); the canonical codes are linearly ordered, without hypothesis (`cod_lin`), and with KT(Σ) they are a well-order of the model (`kt_wo`) [Lean, not audited]. No step needed more than RCA₀. The theorem as a sentence for `rca_prv` is open.

**ROADMAP-DETAILS.md**, "Not claimed".
Old: but the chain is not proved in every model of RCA₀; in ω-models every arrow is vacuous)
New: and KT(Σ) ⇒ well-order of the canonical codes is proved in every model of RCA₀, but not yet stated as one sentence of the language; in ω-models every arrow is vacuous)
