# audit-method: how a theorem on all models becomes a sentence; two additions to section 10

24 December 2026 · Claude (Opus 5.6), subagent. Read in full: `RoadWeakBaseLinDfn`, `LinTree` (`fae0d53`), `LinKt` (`98ef5cd`), `FosList`, `FosNot`, `FosScr` (`7bc2a13`), `FosCan` (`21ecc6b`), `LinSrc` (`cc2940b`). Only for their statements: `rca_iff`, `prv_iff`, `strong2`.

## 1. Errors

**None found.** Remarks:

1. **`Df` does not check that a family speaks about the model.** `Df.prop p` gives a formula for any fixed statement p of Lean: 0 = 0 or its negation, according to the truth of p. If a statement about ordinals or about ℕ stood in a family, the sentence would be derivable for an empty reason. In `dKT`, `dKt`, `dSrc` and in the clauses of `Fos*` it does not happen: `Df.prop` is used only for equalities between <, ≡, >. Whoever reads a final sentence must read the family K on the right of its `tru_…` theorem, down to the definitions.
2. The sentence for `Lin` or `WO` (`Df.lin`, `Df.wo`) leaves out "the codes and the order are sets". It may, because this is proved in every model (`hp`, `he`). So the equivalence with `Lin` holds in models of RCA₀, not from the form of the sentence.
3. `RoadWeakBaseDrvRca`, with `rca_prv`, cannot be imported together with the modules `RoadWeakBaseFin*`: both define `WeakBase.tl` (`RoadWeakBaseClosName`, `RoadWeakBaseFinTree`). The method uses `prv_iff` and `rca_iff` directly, so nothing is lost. There are also two theorems `prv_imp` (`Syn`, `Uni`), with different statements.
4. That a derivation exists follows from completeness. No derivation is written down.

## 2. Not checked

* **`linSent`, `codSent`** and their `tru_…`: not in the library yet. They need the formulas for the parser and print (`RoadWeakBaseFor*`). I saw a draft of D only.
* The proofs of `prv_iff` and `rca_iff` (earlier audits), and whether the definitions in `Fin*` are the intended ones (`audit-finite-1`, `audit-finite-2`).
* `RoadWeakBaseRstMore` is mine and has no second reader. I am a session of the same model as the authors.

## 3. The questions

**Can a formula depend on the model, on a parameter, or on a choice?** No.
* The formula is a field of `Df` that stands before "for all 𝔐", so it is the same for all models. Its terms are built from variables, 0, 1, +, · only (`Syn.Tm : ℕ → Type`); there is no name for an element of a model. A closed `Df` with no arguments gives one sentence.
* Choice occurs in the definitions of the functions (`tr_ex.choose` and so on), not in the formula. That one formula has the stated meaning in all models is proved, so a choice that differs from model to model could not pass. There is a real case: `wsh`, `whi`, `wtg` (words) have no clause at numbers that are neither 0 nor of the form `cons a w`, so there their values are not fixed. C saw this (`FosCan`) and gives formulas only for their values at lists `app w 0`; `pwW`, `digs` and `can` use them only at lists (`wl_pwW`, `wl_digs`) and are fixed everywhere.
* How the formula was found does not matter: two formulas for the same family are provably equivalent in RCA₀ (`df_unique` in `scratch/Meth.lean`).

**Is universe 0 enough?** Yes, for derivability in both directions: `Prv RCA κ.φ` iff K holds in every model in universe 0 (`df_prv_iff`), since completeness needs countable structures only. By soundness the sentence is then true in models of every universe. What the sentence *says* there is not stated by `Df`.

**The recursion lemma.**
* *Existence:* the graph of F is Δ⁰₁ (`Fn`), so it is a set of the model. F satisfies the clause at every number.
* *Uniqueness:* if X satisfies the clause at every number, then X(x) = F(x), by induction on μ(x) for "for all x with μ(x) = k". This is Π⁰₁ induction (`strong2`), available in RCA₀, also for nonstandard values of μ.
* *The size* μ must be a function of the model (hypothesis `hμ`). It does not occur in the formula.
* *The clause* must hold for all numbers, also for those that are no codes (`cl`), and must use the function only at arguments of smaller size (`loc`, for arbitrary functions, not only those of the model: more than needed). The clause needs a formula of any complexity.
* A clause that uses F at an argument that is not smaller cannot pass, because `loc` is a proof obligation. In `Fos*` the sizes are the number itself, one argument, or the sum of two.

**`prv_imp`.** Hypothesis κ and conclusion δ are separate arguments, each with its own meaning theorem; the sentence is κ.φ ⟹ δ.φ. As an additional axiom, κ.φ gives δ.φ (`df_ded`).
Empty reasons: the hypothesis is true in ℕ (`dKT_std`; `ktSent_nat`), so it is not absurd. The set of trees is not empty and sequences in it exist in every model (`dom_ne`: with a relation that never holds, the statement on good pairs fails). The set of canonical codes is not empty in any model (`cod_seed`). For sources D has the best test: the sentence with the order reversed is refuted in RCA₀ (`revSent_not`).

**KT(Σ).** `dKT` says `KT 𝔐 sig4 sig4` by type. `ktX`, the short formula written by hand, I read index by index: four constants and four labels with three branches; s embeds in t if both are the same constant, or s embeds in a branch of t, or the labels are equal and the branches embed in order; every function with values in the trees has i < j with G(i) embedded in G(j). This is KT(Σ) of PROOF.md. T and E are quantified universally, and exactly one of each satisfies the clauses (`treeX_iff`, `embX_iff`), so the premise is not empty. `dKT.φ` and `ktSent` are provably equivalent (`kt_two`).

**`srcSent`** (`LinSrc`): no function F of the model has F(n+1) < F(n) for all n, in the order of sources. It speaks about all numbers, legal or not. This is stronger than for legal sources, and right.

## 4. New library module `RoadWeakBaseRstMore` [Lean]

In every model of RCA₀:
* `cod_seed`: print(seed) is a canonical code.
* `no_descent_of_good`: if each sequence of canonical codes has i < j with U_i covered by U_j, then no sequence of canonical codes descends. No KT(Σ).
* `good_cod`: KT(Σ) implies that principle.

## 5. Checks

Official build exit 0 (5870 jobs, log not committed), kernel replay of `RoadWeakBaseRstMore` exit 0. `scratch/Meth.lean`, `scratch/Ax.lean` and `scratch/Src.lean` exit 0, three standard axioms, no `sorry`.

Roadmap texts: `scratch/corr.py`, three, each old text occurs once; the second is the sentence for decision 9. In section 7 of the page on Mixed the reference to `no_descent_of_good` now means the library theorem.
