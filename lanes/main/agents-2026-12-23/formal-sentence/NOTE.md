# formal-sentence: the strength theorems as sentences of second-order arithmetic

24 December 2026, Claude (Opus 5.6), subagent. Modules `RoadWeakBaseSyn{Par,Def,Ext,Wo,Clos,Main,Level}`, `RoadWeakBaseCltMore` (1,658 lines). Grades: [Lean] in a module, [hand] argued, [memory] book not opened. No existing module is changed. Nothing here is about independence or consistency strength.

## 1. Result

RCA₀, ACA₀ and RCA₀ + BΣ⁰₂ are explicit sets of sentences, and the statements are explicit sentences. `T ⊢* φ` means: φ is true in every model of T. All of this is [Lean]:

| Statement | Theorem |
|---|---|
| RCA ⊢* (ACA₀ ↔ N(X) is a well-order for every well-order X) | `wo_sentence` |
| RCA ⊢* (ACA₀ ↔ along every well-order one function gives all least copies) | `clos_sentence` |
| RCA ⊢* (BΣ⁰₂ ↔ every nonempty set of copies of a datum has a minimal element) | `min_sentence` |
| RCA ⊢* the level of closed sets for names: seven parts, one sentence | `level_sentence` |

In the first three rows the left side is one sentence, `rangeSent` or `collSent`. That it can stand for the scheme is proved: ACA and RCA + `rangeSent` have the same models (`aca_range`), and so have BS2 and RCA + `collSent` (`bs2_coll`). The scheme itself is treated too: ACA ⊢* φ, and RCA + φ ⊢* each axiom of ACA (`wo_of_aca`, `aca_of_wo`; `clos_of_aca`, `aca_of_clos`; `min_of_bs2`, `bs2_of_min`).

## 2. Weak or missing

1. **No derivations.** "Provable in RCA₀" still needs the completeness theorem [hand]. See section 6.
2. **The long sentences cannot be read in the pure language.** They are written in a layer with additional terms and translated by the function `tr`. A reader checks the definitions `woX`, `closX`, `minX`, `levelX`, the functions `tr` (7 cases) and `gr` (8 cases), or relies on the theorems `tru_…`, which compare each sentence with the notions of the older modules in every model of RCA₀.
3. The translation is proved correct in models of RCA₀ only. Outside them the sentences have a meaning, but not the intended one. All results are over RCA₀.
4. `Bdd` is narrow as a syntax: only ¬, ∧ and ∀x<t. A formula with ∃x<t is `∼∀x<t ∼`; with ≤ one writes < t+1. The literal `bex` is not `Bdd`, only equivalent to such a formula. For the axioms this makes no difference, by `rca_iff`.
5. `⊢*` speaks about models with numbers in one universe; the theorems hold for each universe. That the universe does not matter (Löwenheim, Skolem) is not proved.
6. `levelSent` leaves out: a tuple of names is closed iff it is a copy of a datum (`rep_names`, the representation theorem; `repX` says only that every finite sequence lies in a copy); the closed set around a finite one has no new seeds; the shift is unique; good orders. These stay [Lean] as statements about models. Points of iterates do not occur, only names.
7. The axioms were compared with Simpson's book from memory; the second reader compared them with the text of chapter I (`audit-sentences`).

## 3. The language, and why my own

- **Terms** `Tm n`: variables, 0, 1, +, ·. **Formulas** `Fml Tm n k` with n number variables and k set variables: =, <, ∈, ¬, ∧, ∀ over numbers, ∀ over sets. Truth `Sat` in a `Model`: 7 lines.
- mathlib's `FirstOrder.Language` has one sort. Two sorts would need two predicates, a relativized quantifier each time, and axioms that the sorts are disjoint and cover everything; truth in a `Model` would then need a structure on the sum of numbers and sets. It would bring the compactness theorem, which is not needed here, and no derivations. My own syntax is about 100 lines and reads like the book.
- **Sets as objects.** In a `Model` the sets are sets of numbers. `ent_iff_str`: truth in all these structures is the same as truth in all two-sorted structures with any objects as sets and any relation for ∈. This step was [hand] in `audit-models`.

## 4. The axioms

- `basic`: the eight sentences. `indAx φ`: the closure of φ(0) ∧ ∀a (φ(a) → φ(a+1)) → ∀a φ(a), with real substitution. `dcompAx φ ψ`: the closure of ∀a (φ ↔ ψ) → ∃X ∀a (a ∈ X ↔ φ).
- `RCA` = basic, `indAx (∃x θ)`, `dcompAx (∃x θ) (∀x ψ)`, for all bounded θ, ψ with any finite number of number and set parameters. **`rca_iff`: 𝔐 is a model of `RCA` iff `RCA0 𝔐`.**
- `ACA` = RCA and comprehension for all formulas without set quantifiers. `aca_iff`: its models are those with `RCA0` and `SigmaCA`.
- `BS2` = RCA and collection for all ∃z ∀w θ. `bs2_iff`: its models are those with `RCA0` and `BSig2`.

The work in `rca_iff` is that each relation in `Sig0` is given by a formula and values for its parameters (`isF`), and that two formulas get one common list of parameters.

## 5. The sentences

The layer `XTm` has in addition the parts of a pair and the remainder; so "entry i of s" is a term. `gr t` says "y is the value of t" in the pure language; `tr` replaces each atomic formula with such terms. `sat_tr`: a formula and its translation say the same in every model of RCA₀.

`woX`, as an example: for all D, L: if L is a well-order on D, then for all D′, L′: if D′ is the set of the names over (D, L) and L′ the set of the pairs in their order, then L′ is a well-order on D′. "Well-order" is written out with a quantifier over functions, "name" with bounded quantifiers.

For each notion there is a pair of a formula and a theorem: `fSeq`, `fNmD`, `fNmL`, `fWO`, `fAddR`, `fTimesR`, `fAxm` (31 conditions in the order of `Axm`), `fFm`, `fAxD`, `fCopD`, `fLeaD`, `fSdN`, `fShf`, `fInc`, `fKeeps`; `sat_axm`, `sat_copD`, and so on. So no Lean predicate is hidden in a sentence: `Sentence` is an inductive type without parameters.

Size in the pure language, in symbols (`scratch/Size.log`): `rangeSent` 605, `collSent` 480, `woSent` 45,553, `minSent` 517,227, `closSent` 890,623, `levelSent` 8,231,741. The size comes from the nested entries, whose graphs are written out each time.

`levelX` = `repX` (every finite sequence of names lies in a copy of a datum), `uniqX`, `occX`, `leastX`, `cmpX` (one set compares the points of least copies along all orders), `agreeX`, `recX`.

## 6. Derivations: an estimate only

- **mathlib at our version** has truth, theories and compactness for one-sorted languages (`ModelTheory/Satisfiability`), no calculus of derivations and no completeness theorem. I searched the folder `Mathlib/ModelTheory` for both.
- **From memory:** a separate Lean 4 project on formal logic ("Foundation") has a completeness theorem for one-sorted languages. It would be a new library, and the two sorts would have to be coded.
- **An own proof** for this syntax: a calculus (about 60 lines), composition of substitutions (100 to 150), soundness (100), a countable Henkin construction with witnesses for both sorts (400 to 600), the model of terms modulo provable equality (200 to 300). Together 900 to 1,200 lines. For me that is well under an hour of writing, with repairs. It would turn "true in every model" into "derivable" for all four rows at once. It adds nothing to the mathematics of the level.

I would do it only if the word "provable" is to stand without a condition.

## 7. Checks

Two official builds, exit 0 (`scratch/build.log`, `build2.log`: 4,089 jobs). `leanchecker` for the eight modules: exit 0 (`scratch/replay.log`). Main theorems: only propext, Classical.choice, Quot.sound (`scratch/Size.log`).

## 8. Text for the roadmap files

**`ROADMAP.md`**, row "3. One measure: calculi"

Old:
> true in every model of RCA₀ [Lean, second reader N:audit-models]; so provable in RCA₀ by the completeness theorem [hand].

New:
> true in every model of RCA₀, as one sentence of second-order arithmetic [Lean, N:formal-sentence, not audited]; so provable in RCA₀ by the completeness theorem [hand].

**`ROADMAP-DETAILS.md`**

Old:
> The axioms are the usual ones: `Sig0` is exactly the class of bounded formulas with parameters, and in `ca_iff_clos` patterns may also be given as data (both second reader, Lean in scratch only). By the completeness theorem the statements are then provable in RCA₀; this step, and the statements as formulas, are not in Lean;

New:
> The statements are also sentences of second-order arithmetic [Lean, not audited, `RoadWeakBaseSyn*`; `lanes/main/agents-2026-12-23/formal-sentence/NOTE.md`]: RCA₀, ACA₀ and RCA₀ + BΣ⁰₂ are sets of sentences (`rca_iff`, `aca_iff`, `bs2_iff`), the level is one sentence true in every model of RCA₀ (`level_sentence`), and the three equivalences are single sentences true there (`wo_sentence`, `clos_sentence`, `min_sentence`), with patterns given as data. By the completeness theorem they are then provable in RCA₀; this step is not in Lean;

**`lanes/main/stage-3/STATE.md`**

Old:
> second reader `audit-models`); derivations in a formal system are missing.

New:
> second reader `audit-models`), and as sentences of second-order arithmetic (`formal-sentence`); derivations in a formal system are missing.
