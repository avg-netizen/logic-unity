# completeness: derivations in second-order arithmetic

24 December 2026, Claude (Opus 5.6), subagent. Modules `RoadWeakBaseDrvDef` (calculus, soundness), `RoadWeakBaseDrvCmp` (completeness), `RoadWeakBaseDrvRca` (results); 794 lines. Grades: [Lean] in a module, [hand] argued, [memory] source not opened. No existing module is changed. Nothing here is about independence or consistency strength.

## 1. Result

All [Lean]:

- **φ is derivable from T iff φ is true in every model of T** (`prv_iff`), for every set T of sentences of second-order arithmetic.
- **What is true in every `Model` with `RCA0` is derivable from `RCA`** (`rca_prv`).
- **From the axioms of RCA₀ are derivable:** the level of closed sets for names (`level_prv`, each part `level_parts`), and the three equivalences (`wo_prv`, `clos_prv`, `min_prv`).

So "provable in RCA₀" now needs no step by hand for these statements.

## 2. What this does not give

1. **No derivation is written down.** They exist by the completeness theorem. The proof gives no derivation and no bound for its length.
2. **The proof that they exist is a proof in Lean, not in RCA₀.** It uses classical logic, choice and all that the models are built from. It is not a formalization of the arguments inside RCA₀.
3. The statements are the sentences of `formal-sentence`, with the limits given there: names only, no points of iterates; four facts on closed sets are left out of `levelSent`, among them the representation theorem `rep_names`; the long sentences are readable only in the layer with additional terms.
4. The axioms of RCA₀ were compared with Simpson's book from memory. His calculus was not compared; for a complete calculus the choice does not change what is derivable.
5. Nobody else has read the modules.

## 3. The calculus

`Drv Γ φ`: φ is derivable from the finite list Γ. Natural deduction, twelve rules, an inductive predicate without any mention of truth or structures:

| Rule | From | To |
|---|---|---|
| `ax` | φ in Γ | φ |
| `andI`, `andL`, `andR` | φ and ψ; φ ∧ ψ | φ ∧ ψ; φ; ψ |
| `notI` | with φ: ψ and ¬ψ | ¬φ |
| `raa` | with ¬φ: ψ and ¬ψ | φ |
| `allI` | φ, with a new number variable | ∀x φ |
| `allE` | ∀x φ | φ(t), any term t |
| `allSI` | φ, with a new set variable | ∀X φ |
| `allSE` | ∀X φ | φ(Y), any set variable Y in use |
| `eqI` | – | t = t |
| `eqE` | s = t and φ(s) | φ(t) |

- ∨, →, ↔ and ∃ are abbreviations in `RoadWeakBaseSynDef`, so they have no rules.
- **Variables.** Formula and assumptions share n number variables and k set variables. A new variable has number 0 and the assumptions are shifted, so the usual condition "x is not free in Γ" is built in.
- **Equality of sets** is not in the language, so there is no rule for it; it would be the abbreviation ∀x (x ∈ X ↔ x ∈ Y).
- **Empty sort of sets.** Structures without sets are allowed. The calculus fits this: without a set variable in use, `allSE` cannot be applied. In RCA₀ sets exist by the axioms.
- **Derivable from T** (`Prv`): there is a finite list Γ of elements of T with `Drv Γ φ`.

## 4. The proof

- **Soundness** (`Drv.sound`, `Prv.soundS`): induction on the derivation, for `Model` and for two-sorted structures.
- **Completeness**: Henkin's proof, in countably many stages. A stage is a consistent set of formulas with N number variables and K set variables. Names are natural numbers that keep their meaning when variables are added. `step`: a formula with names is decided, and a refuted ∀ gets a counterexample, for numbers or for sets. A list of all formulas with names treats each at arbitrarily late stages (`chain_ex`).
- **The model**: the numbers are the names modulo derivable equality, the sets are the names of set variables; `truth`: true iff derivable at all late stages.
- **Universes**: the model is countable and in universe 0 (`exists_model`), and is copied into every other universe (`satS_lift`). So `ent_univ`: truth in all models of T does not depend on the universe. This settles weak point 5 of `formal-sentence`.

Sources: the method is Henkin's, in the usual textbook form [memory]. I followed no text and copied no library. From memory there are completeness proofs in Lean for one-sorted languages, in the projects Flypitch (Lean 3) and Foundation (Lean 4); I did not open them or check their licences.

## 5. Theorems for other work

| Theorem | Use |
|---|---|
| `rca_prv` | φ : `Sentence`, true in every `𝔐` with `RCA0 𝔐` ⇒ `Prv RCA φ` |
| `rca_prv_tr` | the same for a formula of the readable layer (`Fml XTm 0 0`): then `tr φ` is derivable |
| `aca_prv`, `bs2_prv` | the same with `SigmaCA` or `BSig2` |
| `prv_imp` | `Prv T (φ ⟹ ψ)` iff `Prv (T ∪ {φ}) ψ` |
| `prv_iff` | for any T |

For the finite proof (`RoadWeakBaseFin*`) three steps are needed: write the statement as a formula φ of the readable layer; prove that `Sat φ` says the same as the theorem about models (as in `tru_wo`); apply `rca_prv_tr`. The models may be taken in any one universe. A hypothesis of the theorem must be written as a formula too, or proved.

**With the schemes.** ACA derives `rangeSent`, `woSent`, `closSent`; RCA with any one of them derives each axiom of ACA (`range_prv`, `aca_prv_range`, `wo_prv_aca`, `aca_prv_wo`, `clos_prv_aca`, `aca_prv_clos`). BS2 derives `collSent`, `minSent`; RCA with either derives each axiom of BS2 (`coll_prv`, `bs2_prv_coll`, `min_prv_bs2`, `bs2_prv_min`).

## 6. Checks

Official build, 4,090 jobs, exit 0 (`scratch/build.log`). `leanchecker` for the three modules: exit 0 (`scratch/replay.log`). Main theorems: only propext, Classical.choice, Quot.sound (`scratch/DrvCmp.log`, `DrvRca.log`).

The headers of `RoadWeakBaseSynDef` ("The completeness theorem is not proved") and `RoadWeakBaseModel` ("not used and not proved here") are now out of date as descriptions of the whole; they are true for those modules. I did not change them. Section 6 of `formal-sentence/NOTE.md` (the estimate) is overtaken.

## 7. Text for the roadmap files

Each old sentence occurs exactly once (`scratch/count.log`).

**`ROADMAP.md`**

Old:
> true in every model of RCA₀, as one sentence of second-order arithmetic [Lean, N:formal-sentence, not audited]; so provable in RCA₀ by the completeness theorem [hand].

New:
> derivable in RCA₀, as one sentence of second-order arithmetic [Lean, not audited, N:formal-sentence, N:completeness; the derivation exists by the completeness theorem, it is not written down].

**`ROADMAP.md`**

Old:
> known beforehand; derivations in a formal system RCA₀; for moving maps,

New:
> known beforehand; for moving maps,

**`ROADMAP-DETAILS.md`**

Old:
> By the completeness theorem they are then provable in RCA₀; this step is not in Lean;

New:
> They are derivable from the axioms of RCA₀ in a calculus of natural deduction [Lean, not audited, `level_prv`, `wo_prv`, `clos_prv`, `min_prv`; `lanes/main/agents-2026-12-23/completeness/NOTE.md`]; this uses the completeness theorem, which is proved for this language (`prv_iff`), so the derivations exist, but none is written down, and the proof that they exist is not itself a proof in RCA₀;

**`lanes/main/stage-3/STATE.md`**

Old:
> and as sentences of second-order arithmetic (`formal-sentence`); derivations in a formal system are missing.

New:
> and as sentences of second-order arithmetic (`formal-sentence`); they are derivable from the axioms of RCA₀ (`completeness`, by a completeness theorem in Lean; no derivation is written down).

**`lanes/main/stage-3/STATE.md`**

Old:
> in work; `mrp`, `mmp`, `nmv`, `enx` not examined), and derivations in a formal system RCA₀ for `clos`; a use

New:
> in work; `mrp`, `mmp`, `nmv`, `enx` not examined); a use

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> By the completeness theorem they are then provable in RCA₀; this last step is not in Lean.

New:
> So they are derivable from the axioms of RCA₀ [`WeakBase.Syn.level_prv`†]: the completeness theorem for this language is proved in Lean [`WeakBase.Syn.prv_iff`†]. It gives that a derivation exists; none is written down.

