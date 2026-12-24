# finite-linear: KT(Σ) implies the well-order of the canonical codes, as sentences derivable in RCA₀

24 December 2026, Claude (Opus 5.6), subagent. New modules: `RoadWeakBaseLinDfn` (method), `RoadWeakBaseLinTree` (example, sequences, `prv_imp`), `RoadWeakBaseLinKt` (KT(Σ)), `RoadWeakBaseLinSrc` (sources), `RoadWeakBaseLinCod` (codes). The formulas for the functions are by agents C (`RoadWeakBaseFos*`) and B (`RoadWeakBaseFor*`), the theorems in all models by E (`RoadWeakBaseFin*`), B (`RoadWeakBaseTap*`), C (`RoadWeakBaseSkl*`) and the lanes finite-rest and audit-method (`RoadWeakBaseRst*`). Grades: [Lean] in a library module, [hand], [computation].

## 1. Errors

None known in the statements. Method and `srcSent` have a second reader (`audit-method/NOTE.md`: no error); the module on codes has none.

## 2. Weak or missing

1. **No derivation is written down.** `Prv RCA φ` follows from the completeness theorem (`prv_iff`): φ is true in every model of RCA₀, so a derivation exists. The proof is not one inside RCA₀.
2. **Nobody can read the formulas for the order, the codes and the covering.** They are put together by a tactic from the clauses of several dozen functions. Only `ktX`, the hypothesis, is written by hand and short. For the others the reader checks the `tru_…` theorem, see section 4.
3. **`Df` accepts any family of statements.** `Df.prop p` gives a formula for each fixed statement p of Lean, also for one that does not speak about the model. So the right side of each `tru_…` theorem must be read, down to the definitions (point of audit-method).
4. **`linSent` and `codSent` do not say that the codes and the order are sets.** `Lin` and `WO` contain this; it holds in every model of RCA₀ (`cod_lin`), and only so are the sentences equivalent to `Lin` and `WO`.
5. `srcSent` says "no sequence descends", not "well-order": two sources can have the same value. It speaks about all numbers, legal sources or not.
6. **The control sentence for codes (`eqSent`) has ≤ in place of <, not the order reversed.** It is weaker as a control: a constant sequence refutes it. With the order reversed the sentence is refuted for sources only (`revSent_not`). For codes one would need an ascending sequence of canonical codes in every model, and that print(p) is a canonical code for each legal p is open in the models (`RoadWeakBaseRstCov`).
7. Size: `ktX` has 252 symbols (atomic formulas, connectives, quantifiers), its translation `ktSent` to the pure language 4057, the formula for KT(Σ) made by the tactic 30581 [computation]. For `srcSent` the count ran out of memory and its size is unknown; for the sentences on tapes it was not tried. The formula of a function is written out again at each use, so nested uses multiply. For the theorems this does not matter, since Lean never writes the formula out.

## 3. Results [Lean]

| Sentence | True in a model 𝔐 of RCA₀ iff | Theorem |
|---|---|---|
| `ktSent` | `KT 𝔐 sig4 sig4`: each sequence of trees of Σ has a good pair | `tru_ktSent` |
| `srcSent` | no function F of 𝔐 has F(n+1) < F(n) for all n, in the order `sLt` of sources | `tru_srcSent` |
| `linSent` | the canonical codes with `cLt` are a linear order | `tru_linSent` |
| `codSent` | the canonical codes with `cLt` are a well-order | `tru_codSent` |
| `covSent` | each sequence of recognized tapes has i < j such that tape i is covered by tape j | `tru_covSent` |

* **`kt_src_prv : Prv RCA (ktSent ⟹ srcSent)`**
* **`kt_cod_prv : Prv RCA (ktSent ⟹ codSent)`**
* **`lin_prv : Prv RCA linSent`**, no hypothesis
* `kt_cov_prv : Prv RCA (ktSent ⟹ covSent)`

No theorem here has a hypothesis outside its statement; none needs a large cardinal.

**Checks that the sentences are not trivial.** In ℕ, `ktSent` is true (`ktSent_nat`, by `Four.wqo`), so the hypothesis is not absurd; also `srcSent_nat`, `codSent_nat`. RCA₀ refutes `srcSent` with the order reversed (`revSent_not`: the sources with the values D_n(0, 0; 0) ascend in every model) and the statement on descending codes with ≤ in place of < (`eqSent_not`; it uses that the seed has a canonical code in every model, `cod_seed`, so the codes are not empty).

## 4. What a reader has to check, in this order

1. `RCA` and `Prv` (`RoadWeakBaseSynDef`, `RoadWeakBaseDrvDef`): the axioms and the calculus. Read by earlier audits.
2. `ktX` in `RoadWeakBaseLinKt`, about 25 lines: the trees, the embedding, the principle. This is the whole hypothesis.
3. The right sides of `tru_srcSent`, `tru_codSent`, `tru_linSent`.
4. The definitions in them: `NoDescent`, `Less` (`RoadWeakBaseChain`), `Lin`, `WO` (`RoadWeakBaseClosRec`); `sLt` with the comparator (clauses `SE`, `ST`, `SC`) and the value of a source `cp` (clause `cp_def`); `Cod`, `cLt`, `Cov` (`RoadWeakBaseTapLegal`) with rows, print and parser. The functions are chosen from existence theorems, but their clauses fix them. On ℕ they are those of the library: `kt_std`, `cE_std`, `cp_std`, `cod_std`, `clt_std`, `cov_std`.
5. Not needed: the formulas made by the tactic, `RoadWeakBaseLinDfn`, `RoadWeakBaseFos*`, `RoadWeakBaseFor*`. Lean has proved that they say the right sides of item 3.

## 5. Method

* `Df P`: one formula φ together with the proof that in every model of RCA₀ φ says P. `DfF`, `DfO`: the same for functions with numbers or <, ≡, > as values. Closed under connectives, quantifiers over numbers and sets, cases, composition, "the only y with …", sequences of values, recursion.
* **Recursion.** y = F(x) is said by "there is a set X that is a function, X(z) = T(X, z) for all z, and X(x) = y". X exists because the graph of F is a set of the model; X is the only one by Π⁰₁ induction on a size (`strong2`). So no bound for a certificate is needed, and nonstandard arguments are included.
* Hypothesis and conclusion have separate formulas, each with its meaning. "Some sentence is true exactly when the theorem holds" would say nothing, since the theorem holds in all models.
* `RoadWeakBaseFin*` and `RoadWeakBaseClosName` both declare `WeakBase.tl`, so `rca_prv` cannot be imported here; `Df.prv` replaces it, from `prv_iff` and `rca_iff`.

## 6. Checks

* Official builds without errors (`scratch/build-summary.log`); no `sorry`, no `native_decide`.
* Axioms: 369 declarations in `RoadWeakBaseLin*`, `RoadWeakBaseFos*`, `RoadWeakBaseFor*`, only propext, Classical.choice, Quot.sound (`scratch/AxLin.lean`, `AxLin.log`).
* leanchecker exit 0 on the five modules (`scratch/kernel-summary.log`).
* `scratch/DraftCod.lean` has stand-ins declared as axioms for the four formulas of B. It was a draft; nothing in the library imports it.

## 7. Not checked

* The formulas of B and C I have used, not read; their meaning is proved.
* Whether the definitions of item 4 in section 4 are the intended ones: other audits (`audit-finite-1`, `audit-finite-2`).
* No reader other than sessions of the same model.

## 8. Texts for the roadmap files

Also in `scratch/corr.py`; each old text occurs once in its committed file (`scratch/count.log`).

**1. `ROADMAP.md`**

Old:
> Open: the theorem as one sentence, which would give derivability in RCA₀.

New:
> **These statements are now sentences of second-order arithmetic, and RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order (`kt_cod_prv`); the canonical codes are a linear order, without hypothesis (`lin_prv`); KT(Σ) implies that no sequence of sources descends (`kt_src_prv`) and that each sequence of recognized tapes has one that is covered by a later one (`kt_cov_prv`)** [Lean; method, KT(Σ) and the sentence for sources: second reader N:audit-method; the three on tapes not audited; N:finite-linear]. The derivations exist by the completeness theorem; none is written down.

**2. `ROADMAP-DETAILS.md`**

Old:
> The theorem as a sentence for `rca_prv` is open.

New:
> For rows, print, the parser, the canonical codes, their order and covering there is one formula each that defines them in every model of RCA₀ (`RoadWeakBaseForRow`, `RoadWeakBaseForParse`) [Lean, not audited, `lanes/main/agents-2026-12-23/finite-formulas/NOTE.md`]. The theorem as a sentence (`RoadWeakBaseLin*`, `lanes/main/agents-2026-12-23/finite-linear/NOTE.md`) [Lean]: `ktSent` is KT(Σ), a formula written by hand with 252 symbols before the translation to the pure language; `srcSent`: no sequence of sources descends; `codSent`: the canonical codes are a well-order; `linSent`: they are a linear order; `covSent`: each sequence of recognized tapes has i < j with tape i covered by tape j. What each says in a model of RCA₀ is a theorem (`tru_ktSent` and so on). RCA₀ derives ktSent ⟹ srcSent, ktSent ⟹ codSent, ktSent ⟹ covSent, and linSent (`kt_src_prv`, `kt_cod_prv`, `kt_cov_prv`, `lin_prv`). Checks: `ktSent`, `srcSent`, `codSent` are true in ℕ; RCA₀ refutes `srcSent` with the order reversed, and the statement on descending codes with ≤ in place of <. Method and `srcSent` have a second reader (`lanes/main/agents-2026-12-23/audit-method/NOTE.md`), the sentences on tapes have none.

**3. `ROADMAP-DETAILS.md`**

Old:
> **Not claimed:** a derivation in RCA₀ (the calculus and the axioms of RCA₀ are in Lean since 24 December, `RoadWeakBaseDrv*`, and KT(Σ) ⇒ well-order of the canonical codes is proved in every model of RCA₀, but not yet stated as one sentence of the language; in ω-models every arrow is vacuous)

New:
> **Not claimed:** a derivation in RCA₀ that is written down (that one exists is proved: `kt_cod_prv`, by the completeness theorem, from the proof in every model of RCA₀; in ω-models every arrow is vacuous)

**4. `lanes/main/mixed/EXPOSITION.md`**

Old:
> - *It is not a derivation in RCA₀.* For that the theorem must be written as one sentence of the language of RCA₀; this is in work.

New:
> - *No derivation in RCA₀ is written down.* That one exists is proved in Lean: the theorem is one sentence of the language of RCA₀, true in every model, so derivable by the completeness theorem [`kt_cod_prv`; `lin_prv` for the linear order; not audited].
