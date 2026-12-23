# weak-base: the finite proof in all models of RCA₀, a start

23 December 2026 · Claude (Opus 5.6), subagent · Grades: [Lean], [hand], [read] = read in a public source, not built or checked here.
Nothing here is about independence, exact strength or consistency strength.

## 1. Result in short

- A published Lean library, `flgrubm/revmat`, already has almost the whole base: models of RCA₀ with nonstandard numbers, sequences, recursion, well-orders [read]. **It is the best way for the full chain.** It needs Lean 4.36.0 and the
  library Foundation, so it cannot be used inside this project (4.32.0-rc1) without an upgrade. A separate Lean project would leave this one unchanged. That is a question for the user (section 4).
- Without a new dependency there is now a small base of our own and, on it, **the frame of the chain in every model of RCA₀** [Lean, `RoadWeakBaseChain.no_descent`].
- **The concrete part is open**: codes, trees, L1 and L2 inside a model. That is by far the larger part.

## 2. What exists

Clones of 23 December, read only, no build run. "No sorry" is the statement of the authors; a text search in `revmat` found none.

| Library | Has | Lean, mathlib | Licence |
|---|---|---|---|
| `flgrubm/revmat` (16 Dec 2026, 73 000 lines) | Follows Simpson. `Model` (numbers, sets), class `RCA₀` on all models, Σ⁰₁/Π⁰₁ induction, least numbers, bounding, Δ⁰₁ comprehension; `primrec`, `exists_rec_history` (recursion on all earlier values), sequences; `WO`, `WF`, `WQO`; order of ω^X; a tactic `rm_definability` for the side conditions; ω-models and nonstandard models | 4.36.0, v4.36.0; Foundation at a fixed commit | Apache 2.0 |
| `FormalizedFormalLogic/Foundation` (23 Dec 2026) | Models of IΣ₁: exponentiation, finite sets, sequences, vectors, primitive recursion, inductive predicates on codes (`Fixpoint`), a coded syntax of terms and formulas as a large example. Second order: syntax, Z₂ and ACA₀ as theories; no RCA₀ found | 4.37.0, v4.37.0 | Apache 2.0 |
| `cameronfreer/reverse-mathlib` (12 Sep 2026) | Mostly ω-models (Turing ideals); not enough for nonstandard numbers | 4.32.2 | Apache 2.0 |
| `zekunjia/Positive_Trees` (20 Dec 2026) | Own light definition of RCA₀ on models, only mathlib as dependency; coding functions are part of the language and of the axioms | 4.36.0, v4.36.0 | none given: do not copy |

The search was by the code host's repository search and two web searches; it may have missed others.

## 3. What the chain needs, and who has it

| Needed | `revmat` + Foundation | own modules |
|---|---|---|
| Σ⁰₁, Π⁰₁ with parameters | yes, by formulas, with a tactic | yes, by clauses (`Sig0`, `Sig1`, `Pi1`) |
| Models, Σ⁰₁ induction, Δ⁰₁ comprehension | yes | yes (`RCA0`) |
| Π⁰₁ induction, least numbers, bounding | yes | yes |
| Pairs, functions as sets, composition | yes | yes |
| Finite sequences, exponentiation | yes | **no** |
| Primitive recursion with totality, recursion on codes | yes | **no** |
| Trees and terms as codes, induction on codes | the tools and a large example, not our types | **no** |
| Our codes, comparator, parser, L1, L2 | no | no |

Building rows 5 to 7 ourselves would repeat several thousand lines of Foundation (its folders for exponentiation and finite sets alone have about 6 400). I advise against it and stopped before it.

## 4. Question for the user

*May a separate Lean project be created for the weak base, in its own folder, with Lean 4.36.0, mathlib v4.36.0, Foundation and `revmat`?*
- Cost: a new toolchain, a second mathlib and two libraries on the disk, and dependence on a young library at a fixed commit. This project, its lakefile and toolchain stay as they are.
- What it cannot do: import our modules, since the toolchains differ. The chain in a model is new text anyway. Only a proof that the coded functions agree with our definitions on ℕ needs both sides; for that the files with the definitions would be
  copied, or this project upgraded to 4.36.
- If the answer is no: sequences and recursion have to be built here first.

## 5. The own modules [Lean]

All follow Simpson, *Subsystems of Second Order Arithmetic*, I.2 and I.7; the book was not opened, the section numbers agree with those cited in `revmat`.

- `RoadWeakBaseModel`. `Model`: any type N with 0, 1, +, ·, < and a family of subsets. `TermFn`, `Sig0`: the least classes with the clauses for terms and bounded formulas, with parameters. `RCA0`: eight basic axioms, Σ⁰₁ induction,
  Δ⁰₁ comprehension. From these: commutative semiring, discrete linear order. `standard`: ℕ with all sets is a model.
- `RoadWeakBaseOmega.computable_model`: ℕ with the computable sets is a model.
- `RoadWeakBaseInduct`: `pi_induction`, `pi_strong`, `sig_least`, `pi_least`, `bounding`, pairs, `IsFun`, `IsFun.comp`.
- `RoadWeakBaseChain`:
  - `break_of_good`: for one sequence of the model and one good pair i < j, the descent fails at some n in [i, j). Σ⁰₁ induction on the distance. The relation `cov` is arbitrary.
  - `no_descent`: let D be the codes, L their order (a set of the model), T the trees, E the embedding, H the map from codes to trees (a function of the model). If L is transitive on D (**L1**) and E(H x, H y) excludes y <_L x (**L2**), and every
    sequence of the model in T has a good pair, then no sequence of the model in D descends.
  - `noDescent_standard`: in ℕ with all sets the conclusion is the usual one.

Limits. The classes are defined by clauses, not as formulas of a syntax. "Holds in all models" equals provability only by the completeness theorem, not proved here. The only models given are two ω-models; no nonstandard model is constructed, though all theorems hold for them.
`no_descent` is easy; its worth is that it states exactly what is left: `H`, `tr`, `clash`, and that `L` is a set of the model.

## 6. What the whole chain still needs

The present ordinal-free proof (`wo_of_tree_wqo_free` with `before_linear`) uses about 380 theorems and 360 other constants of the project (constructors and generated ones included). None can be reused as it stands: they speak about Lean's inductive types, whose elements are
all standard. Nor can L1 and L2 be moved over because they are true in ℕ: a true Π⁰₁ statement can fail in a nonstandard model.

With `revmat`, by kinds of work:

| Module | Content | Size of the present counterpart |
|---|---|---|
| 1. Codes | rows, tapes, `Four`, `Script`, `Mixed`, notations, `Expr`/`Cnf` as numbers; induction on codes for Π⁰₁ predicates; recursion on codes | none; new |
| 2. Notations | `cmp`, `+`, `·ω^`, normal forms and their laws | `RoadFiniteProofAudNota`, 595 lines |
| 3. Scripts | `process`, `read`, `select`, `cnf`, `shape` | the definitions in `PointerCover*` |
| 4. Comparator | a recursion with fuel by a table; its equations | part of `GeminiFiniteProofL1`, `L2` |
| 5. L1 | scan lemma, transitivity | `GeminiFiniteProofL1`, 1951 lines |
| 6. Parser | the hardest function: a recursion that passes a reader as an argument, by a table over all lists below a bound; soundness | `PointerCoverParse*` |
| 7. (b\*) and (5) to (7) | monotonicity along embeddings | `GeminiFiniteProofL2`, 2096 lines |
| 8. Printing | `tidy`, `realize`, `powerWord` (exponential length), (8b) | `GeminiFiniteProofS2`, 1153 lines |
| 9. Assembly | L, H as sets of the model; `no_descent`; linear order | `RoadWeakBaseChain`, `RoadFiniteProofAudOrder` |
| 10. Agreement on ℕ | the coded functions are our functions | none; new; optional for the theorem, needed to know that it speaks about our codes |

The proofs of 2, 5, 7, 8 can follow the present ones step by step; new in each step is that the formula of the induction must be shown to be Π⁰₁. My guess is two to three times the present length for these; modules 1 and 6 are the uncertain ones. Modules 1 to 8 are
first-order: they need only Σ₁ induction, so Foundation alone would do for them. Good first test: modules 1 (notations only) and 2. They are small, need no parser, and show the real cost per theorem.

## Checks

`tools/build.sh` on the four modules: `Build completed successfully (2983 jobs)`, EXIT 0. `scratch/Ax.lean`: at most propext, Classical.choice, Quot.sound. No sorry, no native_decide.

## Proposed text for ROADMAP.md

> FINITE PROOF, weak base (`agents-2026-12-23/weak-base/NOTE.md`): in every model of RCA₀, nonstandard ones included, the frame of the chain is proved in Lean (`RoadWeakBaseChain.no_descent`): a map from codes to trees, L1 and L2 as hypotheses, one Δ⁰₁ comprehension, Σ⁰₁ induction.
> Open: the codes, L1 and L2 inside a model. The published library `revmat` has the base for this; question for the user: a separate Lean project with it (Lean 4.36.0)?
