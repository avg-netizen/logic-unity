# count-lean: the count as a statement on models of Π¹₂-CA₀, and a plan

Lane D, 25 December 2026. T is Π¹₂-CA₀, in the outside project `theory 2`. "Outside project" is proof-theoretic-ordinal-results, folder bms-bounds; its files are named relative to that folder. Rows 33 and 35 to 39 were not touched.

## 0. State

- **The goal is exact, and what follows from it is proved [sandbox]:** `outside/CountGoal.lean`, 80 lines.
- **The first piece is finished [sandbox]:** `outside/ModelChains.lean`, `aca_of_closed`: the columns of a set closed under the six operations of the outside project are a model of ACA₀.
- **The count itself is not proved.** The large part, the construction of the model with k points inside a model of `theory 2`, has not been started.
- Both files: axioms propext, Classical.choice, Quot.sound; no sorry. No kernel replay yet.

## 1. The goal

`Count R`, for a coding R of the orders C_k^∞ (`Codes R`, exists by `CoreTwo.recursive`):

> for each k there are an arithmetical formula φ for "x is before y in C_k^∞" and an arithmetical sentence g, true in ℕ, such that for each model M of `theory 2` with g true in M, and each set P of M, there is a family C of sets of M with P in C, such that in C each non-empty set has a minimal element for φ.

From `Count R` and `Codes R` [sandbox]:

| Theorem | Statement |
|---|---|
| `derivations` | for each k a derivation from `theory 2` that C_k^∞ is well-founded, for an arithmetical formula with the right meaning in ℕ |
| `type_lt` | each C_k^∞ has type < `pto 2` |
| `core_two` | the core of R₂⁺ has type `pto 2` |
| `core_two_matrices` | it has the type of the standard matrices with at most 3 rows |

Three things in this form save work.

1. **k is outside.** Induction on k in Lean is allowed, also for the Σ¹₃ statement "there is a state with k points".
2. **g is free.** Every arithmetical truth may be assumed in M: the laws of all stages of the program, that each step is allowed, that the order is linear, all finite combinatorics on codes. Only statements with a set parameter need a proof in M.
3. **C is free.** The work may be done inside the last model of a chain (section 2). That model need not be correct in M.

## 2. The tools of the outside project

| Lemma | File | Statement | Fits? |
|---|---|---|---|
| `fragmentDerive` | `Lower.lean` | true in all models of `theory n` ⇒ derivation from `theory n` | yes, used |
| `guardedProof`, `guard_read` | `FragmentLower.lean` | a true sentence g may be put into the formula | yes, used |
| `minimum_of_local_domains` | `RealSubmodel.lean` | the minimum principle may be checked for each P in its own family of sets | yes, used |
| `positive_reflection` | `Forest.lean` | for n ≥ 1, `FixedReflection n`: in each M ⊨ `theory n`, for each set X and standard t, a chain A₀ ∈ … ∈ A_t ∈ U of sets, X in A₀, closed under six operations, which agree with U on the tests of levels < n | yes, after the next row |
| `BetaChains M n` | `RelativeChains/Beta.lean` | the same with models of ACA₀ and agreement on **all** Σ¹ₙ formulas with parameters. **This is the form that we need.** It is defined there and used as a hypothesis (`reflection_of_beta`); RELATIVE-MODELS.md says that the main theorem does not assert it. | to be proved: piece P2 |
| `universal` | `RelativeChains/Universal.lean` | the tests name each question of the form ∃V (arithmetical ∧ no listed test of lower level) | the tool for P2 |
| `Program.available`, `Program.sound` | `RelativeChains/Program.lean` | tables for arithmetical formulas inside a closed set | used in `aca_of_closed` |
| `Proj.both, either, num, all, set, every, collect` | `Ramified/Projective.lean` | closure of the Σ¹ₕ and Π¹ₕ formulas; `collect`: the set exists if h ≤ n | yes, for the form of the questions (t1), (t2) |
| `Proj.ind`, `Proj.least` | `Ramified/Comprehension.lean` | induction and least number for such formulas | yes |
| `Hierarchy.comprehension_true` | `Hierarchy.lean` | comprehension from its reading in a model | used |
| `BetaOne`, `aca`, `pi11` | `ChartAbsoluteness.lean`, `BetaComprehension.lean` | coded models correct for Π¹₁ in M | not needed |

**The chain is relative, and that is enough [hand].** We do not get (B₂), a coded model correct in M. We get A₀ ∈ … ∈ A_t ∈ U, each Aᵢ correct for Σ¹₂ formulas *in U*. So the whole count is done in U, for the given P in A₀:

- Step i of the count starts with a state coded in Aᵢ and asks (t1), (t2) for sets of Aᵢ. The answers in U and in Aᵢ agree. The new state is arithmetical in the code of Aᵢ, so it lies in Aᵢ₊₁, a model of ACA₀. With t = k all k steps are done.
- "All models N′" in `Star` now means all N′ in U.
- *Σ¹₁ choice* for the form of the questions: U is only a model of ACA₀. For parameters in Aᵢ it holds in U: each witness can be taken in Aᵢ, and the least index is arithmetical in the code of Aᵢ.
- At the end there is in U a well-ordered model with k points, C_k^∞ maps into the sums over it, and P in U gets its minimal element.

This replaces (B₂), and with it Kondo's theorem and the citations of Simpson in count-two, section 4.

## 3. Is there a shorter way?

**A map into the matrices.** If for each k there is an order-preserving map of C_k^∞ into the standard matrices with at most 3 rows, then the core is ≤ `pto 2` by `pto_matrices` and `typeIsSup`. *The map need not be provable in any theory:* the types are true ordinals, so a proof in Lean is enough. But no such map is known to us. We have the other direction (matrices into the core), and for order 2 with addition the comparison is known only through |T|. This is open question 1 of patterns-text, in the form with addition. A comparison with initial segments of the matrices is the same question. For order 3 it is row 35.

**The method of the outside project for patterns [idea, not worked out].** Its proof for matrices builds no well-ordered model. It takes the coded models in U themselves as points, with a < b for a ∈ b, and a ≺₀ b, a ≺₁ b for agreement on Σ¹₁ and Σ¹₂ tests. It copies finite blocks by reflection and finds a minimal label by a diagonal argument. For the rules of Carlson one would map the stages of the program into these labels, as in `cov_into`. This would replace the whole construction of the model (P6). The obstacle is addition: the relation x <₁ a₁ + … + a_r needs a meaning on labels when the target is a sum, and I have none. **If that is solved, P6 falls away.** So it deserves a bounded trial before P6 is written out in full.

## 4. The pieces

Sizes are estimates of lines of Lean.

| | Piece | Needs | Lines | State |
|---|---|---|---|---|
| P1 | goal and consequences | – | 80 | done |
| P2a | closed sets are models of ACA₀; programs for arithmetical formulas | – | 380 | done |
| P2b | **`Reflection M h → BetaChains M h`**: a normal form for Σ¹ₖ₊₁ formulas (∃V: arithmetical, and no listed test of lower level), by induction on `Prefix`; then agreement by `universal` | P2a | 250 | open |
| P3 | finite objects in models of `theory 0`: lists, finite maps, templates as numbers; recursion on numbers with an arithmetical step; what the guard g gives | – | 600 to 900 | open |
| P4 | sums over a well-order are well-ordered (count-two 3 (a), with the repair in read-count) | P3 | 250 | open |
| P5 | the formula φ_k from `CoreTwo.prog`, the guard, and `cov_into` in a model: the stages map into S (`sq_val`), so C_k^∞ has minimal elements | P3, P4 | 700 | open |
| P6a | the free extension C(Q/N) over a structure N of the model: stages, laws, coverings, reflection (`Tools`, `Laws`, `Move`, `Cover`, `Refl`, `Real`) | P3 | 3500 | open |
| P6b | legal templates, certificates, Lemmas 1 to 3 (`Class`, `Model`, `Univ`) | P4, P6a | 1500 | open |
| P6c | one step: the questions in Σ¹₂ form, the chain in Aᵢ, the limit, the new top (`Chain`, `Start`, `Top`, `Main`) | P2b, P6b | 2000 | open |
| P7 | assembly: k steps in U, then `Count R` | P5, P6c | 150 | open |

**The hardest is P6,** and in it P6a. The 13 modules `RoadFreeExt*` have 5116 lines and use `Finset`, `List`, `Fin n → A` and ordinals. In a model with non-standard numbers all of these must be the finite objects *of the model*, so the modules cannot be applied; their proofs must be written again over P3. The guard helps only for statements without set parameters.

**Independent pieces, for B or C:**

- **P2b** depends only on `outside/ModelChains.lean`. It is useful in itself. Statement: `∀ M, Models M (theory n) → 1 ≤ n → BetaChains M n`.
- **P3** depends on nothing. Its interface decides how P4, P5 and P6 look, so one lane should write it, and the others wait for its statements, not for its proofs.
- **P5** and **P6** are independent of each other after P3. They meet in one statement: "in U there are a well-ordered structure S that satisfies the laws and reflects, and k points in it with xᵢ <₂ xⱼ for i < j".
- **The trial of section 3** (a meaning of x <₁ sum on coded models) is independent of everything.

My proposal: another lane takes P2b; I take P3 and then P6a, with a short trial of section 3 before P6a.

## 5. Files

| File | Contents | Check |
|---|---|---|
| `outside/CountGoal.lean` | section 1 | compiled in the sandbox on the T14, after `RowCores` |
| `outside/ModelChains.lean` | P2a: `term`, `dec` (each arithmetical formula has a program), `encode`, `comp_closed`, `aca_of_closed`, `code` | compiled there |

Both need outside modules and are not part of our library. No outside text or code was copied. No page text changes: the main theorem has the same status as before.
