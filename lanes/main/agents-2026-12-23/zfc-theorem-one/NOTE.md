# zfc-theorem-one: Theorem 1 of zfc-lower in Lean, with all true Σ¹₁ sentences

25 December 2026 · Claude (Opus 5.6), lane D. Claim: `2026-12-25-1451-claude-opus56-zfc-theorem-one.md`.

**Result.** Theorem 1 is proved in Lean from end to end, in the sandbox on the T14, where our library and Goucher's theorem load together. No hypotheses; axioms propext, Classical.choice, Quot.sound.
1. **`rankWitness_z2`**: the tapes R_K have ranks, and the supremum of these ranks is `Z2BM4.z2Ordinal`, the ordinal of Z₂ as Goucher defines it.
2. **`sigma_not_proves`**: take any coding of the tapes by numbers and any arithmetical formula φ whose relation contains the calls. Then Z₂ with **all true Σ¹₁ sentences** as further axioms does not derive "every non-empty set of numbers has a minimal element for φ". True arithmetical sentences are among these axioms.
   The sentence meant by "every valid tape has a rank" is the one for the relation `Called`: y is the number of a tape called by the valid tape with the number x. It is true if and only if every valid tape has a rank, for every formula φ that defines `Called` in ℕ (`calls_true`); there is one (`calls_form`).
   *Corollary* `main_ranks`: there is a sentence that is true if and only if every valid tape has a rank, and that is not derivable. Alone this says little, since some sentence with that truth value and without a derivation exists for trivial reasons.
3. **`bounded_of_true_sigma`** (Kreisel's theorem for Z₂): if Z₂ with all true Σ¹₁ sentences derives the minimum principle for an arithmetical relation, the relation is well-founded and its ranks are bounded by an ordinal below that of Z₂.

Nothing was added to our library: all new files need the outside modules (`outside/`).

## 1. The table for both theorems

Theorem 1: Z₂ + true Σ¹₁ does not derive "every valid tape has a rank"; sup of the ranks of R_K = |Z₂|. Theorem 2: Z₂ + true Π⁰₁ does not derive "f is total".
"Library": Lean in our repository, no hypotheses. "Sandbox": our Lean, but it needs outside modules. "Outside": Lean of others, compiled by us, proofs not read.

| Step | Thm | State | Lean name | Whose |
|---|---|---|---|---|
| Matrices as tapes: the calls on the tape of a matrix are expansions | 1, 2 | library | `MatrixTape.sim` | encoding: first form and idea hzyhhzy, second form changed here; proof ours |
| Our parent form = number form = Hunter's standard matrices | 1, 2 | library | `RoadMatrixBridge.standard_iff`, `PatMat.hun_iff` | definitions: BM4, Hunter |
| R_K has a rank; sup of the ranks = order type of the standard matrices | 1 | library | `RoadMatrixTapeTypes.rankWitness_type` | ours |
| Goucher's generated matrices, with their order, are these | 1 | sandbox | `generated_iso` | ours |
| Order type of these matrices = `z2Ordinal` | 1 | outside | `Z2BM4.z2_eq_bm4` | Goucher; well-ordering after Hunter; BM4 and logic library from BMS-Well-Ordering-Lean (EgoFakeFantasy) and YesMetaZFC (lanxinge) |
| **sup of the ranks of R_K = |Z₂|** | 1 | sandbox | `rankWitness_z2` | together |
| A derivation of a minimum principle gives a decreasing map into the matrices below one seed | 1 | outside | `Item1IntrinsicSourceRanking.rankClosed` | Goucher |
| so its ranks are bounded below |Z₂|, for every arithmetical relation | 1 | sandbox | `bounded_of_derivation` | ours, a corollary |
| Further axioms "χ has a set without minimal element": product of relations | 1 | sandbox | `bounded_of_entails` | argument: Kreisel [literature, see below]; this Lean proof ours |
| Every true Σ¹₁ sentence follows from such an axiom | 1 | sandbox | `hasPath_sigma` | usual normal form; this Lean proof ours |
| "Every valid tape has a rank" as a sentence | 1 | sandbox | `calls_form`, `calls_true` | ours |
| **Theorem 1 on derivations** | 1 | sandbox | `sigma_not_proves`, `main_ranks` | together |
| f on tapes = f on matrices; f monotone under covers; f bounds the length of paths | 2 | library | `MatrixTapeValue.value_matrix`, `Value.le_cover`, `walk_le` | ours; that a matrix controls a Z₂-proof is hzyhhzy's idea |
| Diagonal argument | 2 | library | `QiUnprovable.no_certificate` | ours |
| "f is total" as a sentence | 2 | library | `QiForm.exists_form` | ours |
| From a derivation of ∀a∃b C to a certificate by a matrix | 2 | outside | `FiniteSearch.minimumProof`, `Z2Controlled.certificate_of_proof` | hzyhhzy, on Goucher's compiler |
| True Π⁰₁ axioms | 2 | sandbox | `total_not_provable` | known kind of argument; this Lean proof ours |
| **Theorem 2 on derivations** | 2 | sandbox | `total_not_provable`, `main` (`zfc-total-f/outside`) | together |
| Calculus, soundness, completeness | 1, 2 | outside | `HilbertDerivation`, `NativeCompleteness.derive` | Goucher; logic library from YesMetaZFC |

**What stays by hand or by reading**
- That `Z2`, `HilbertDerivation`, `sentence` (the minimum principle), `Sigma11`, `total`, `Valid`, `HasRankRaw`, `Computes` mean what we say. A person has to read these definitions.
- `Sigma11` is ∃X₁…∃X_k A with A without quantifiers over sets and without equations between sets. Equations between sets can be written with ∀n (Z₂ has extensionality). That formulas with number quantifiers in front of ∃X can be brought to this form is standard, in Z₂.
- That `z2Ordinal` (supremum over arithmetical decidable linear orders) is the usual proof-theoretic ordinal. One direction is now in Lean: no arithmetical relation with a provable minimum principle has a larger rank (`bounded_of_true_sigma`). That the usual, narrower classes of orders reach it is [literature].
- Theorem 2: every Π⁰₁ sentence has the form ∀z p(z), p bounded, up to equivalence in Z₂. Standard.

**Credits, as far as looked up.** Kreisel's theorem on true Σ¹₁ sentences: exact form in J. Walsh, arXiv 2209.09765v2, Theorem 1.2 and Proposition 2.1, for Π¹₁-sound recursively axiomatized extensions of ACA₀; proofs cited there from Pohlers 2008 (6.7.5) and Rathjen 1999 (2.24) [read by lane E, N:total-f-text; not by me]. The certificate argument behind Theorem 2: Kreisel 1951/52 and Friedman–Sheard 1995 are named by lane E, not read. The outside texts that we have (Goucher, README; hzyhhzy, `first-row-unprovability`) name none of Kreisel, Schwichtenberg, Wainer for it [text search]; so Schwichtenberg and Wainer are not in the table.

**Credit that was missing in `zfc-lower`, `zfc-total-f` and on the pages** (found by lane E): Qi, arXiv 2501.06733v5, Theorem 3.23: on an explicit sequence of tapes, 2^{f(q_n,n)} eventually dominates every function provably total in Peano arithmetic. So "PA does not prove that f is total" is in substance Qi's. Ours is the step from PA to Z₂.

## 2. How the proof of Theorem 1 goes

- **It does not follow Theorem 2**, and it does not use f. Goucher's `rankClosed` is already stated for any arithmetical relation, not only for linear orders. So a derivation of "the calls are well-founded" bounds the ranks of all tapes below one ordinal < |Z₂|. The ranks of R_K have no such bound.
- **The step "ACA₀ is enough for: ranks ⟹ the standard matrices are well-founded" is no longer needed.** It was by hand in `zfc-lower`. The ranks of tapes and matrices are now compared outside the theory only.
- **One further axiom.** Let χ be arithmetical with a set P without minimal element. If Z₂ + "χ has such a set" derives the minimum principle for φ, then Z₂ derives it for the product φ × χ: in a model, either χ is well-founded or φ is. Walking along P in the second component, rank_φ(e) ≤ rank_{φ×χ}(e, s) for s in P. So the bound for the product is one for φ. Finitely many axioms: one after another.
- **Normal form.** χ extends finite pieces of a function that lists the sets X_i and the witnesses for the number quantifiers of A. A piece is admitted if it does not contradict A. In ℕ, true sets and witnesses give an infinite path. In a model of Z₂ one takes, value by value, the least value that still occurs in the set without minimal element; the function obtained is total, all its pieces are admitted, and this gives sets with A.

**Consequences.**
- If f is total, "f is total" is a true arithmetical sentence. Then Z₂ + "f is total" still does not derive that every tape has a rank (instance of `sigma_not_proves`, by `sigma_of_arithmetic`).
- For Theorem 2 nothing beyond true Π⁰₁ is possible: "f is total" is Π⁰₂, and if true it is itself a true Σ¹₁ sentence.
- One tape (`one_tape`): if some tape T has a rank ≥ |Z₂|, then "the calls from T are well-founded" is not derivable from Z₂ with all true Σ¹₁ sentences. No such T is known here (`zfc-one-tape`). The same holds with the height of the tree of calls in place of the rank (`Heights.one_tape_height`); lane C used this by hand (N:zfc-d-lower).

## 3. Build

- Goucher's `Z2BM4.Equality` with all it needs: 220 modules, 71 of them new against `zfc-total-f`, compiled under Lean 4.32.0-rc1 without failure and without further changes. The three files with changed proofs are the ones listed in `zfc-total-f/NOTE.md`, section 3. Text search in all 244 files for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`: none.
- Files, in this order: `OrdinalZ2` (item 1), `Forms` (formulas in all structures at once), `Kreisel`, `Sigma`, `SigmaPath`, `TheoremOne`, `Heights`. `OutsideBridge` is in `zfc-total-f/outside`.
- Kernel replay from nothing, everything included (`leanchecker --fresh`): `OrdinalZ2` exit 0, 11 min 51 s; `Heights`, which imports all the others, exit 0, 25 min 46 s (sources compared by checksum).

## 4. Weak points

- The bound in `bounded_of_true_sigma` is sharp: Goucher's `fixedHeightPresentation h` has a derivation in Z₂ for every h, and these orders reach every ordinal below |Z₂|. So the notion "derivable" used here is not empty.
- The proofs of the outside theorems were not read; we rely on the kernel and on the reading of the definitions.
- `main_ranks` gives the sentence by an existence proof, from the computability of the calls. `sigma_not_proves` does not depend on that choice.
- The theorem does not say that every tape has a rank; that is known here only from an ω-Erdős cardinal.

## 5. Where to go on

1. The same for theories above Z₂: not reached, no matrices or compiler for them.
2. A single tape: `one_tape` reduces the question to a rank ≥ |Z₂|. Open.
3. The text for outside readers (`total-f-text/TEXT.md`): done 25 December, 15:41; the table is in its section 10.
