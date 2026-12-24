# clos-models-2: the calculus of closed sets in every model of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent · Grades: [Lean] = in a library module, [hand] = argued only, [source] = cited.
Reverse mathematics only; nothing here is about independence or consistency strength. Not audited, no search for prior work.

## 1. Result

In every model of RCA₀ in the sense of `RoadWeakBaseModel`, numbers possibly nonstandard [Lean]:

- **All parts of the level hold**: data with the list `Ax`, hulls, representation, uniqueness, occurrence, recovery of the shifts, least copies, comparison, agreement.
- **The three strong statements have the strength claimed by hand**: minimal elements of sets of copies ⇔ BΣ⁰₂ (`min_iff`); N(X) is a well-order for every well-order X ⇔ ACA₀ (`wo_iff`); one function to all least copies ⇔ ACA₀ (`ca_iff_clos`, from `clos-models`).
- On ℕ the coded notions are the known ones (section 5).

**No step of a hand proof turned out to use more than claimed.**

## 2. Weak or missing

1. **No derivation in a formal system RCA₀.** Lean proves the statements for all structures that satisfy `RCA0`. "Provable in RCA₀" then follows by the completeness theorem for two-sorted logic, which is not proved here, and by reading `RCA0 𝔐` as the axioms and each statement as a formula. The bounded formulas are given by clauses on relations (`Sig0`), not by a syntax.
2. **Only names are in the models.** The points of the iterates, θ and the filter are not. That points and names correspond is [Lean] in the full universe (`copy_names`, `it`), not in a model.
3. The three equivalences quantify over all orders (all D, L) of the model. Nothing is said about one fixed order, except along ω.
4. Still [hand]: for one fixed pattern (standard number of places) RCA₀ is enough for minimal elements; if the first elements of X are given as a sequence, RCA₀ is enough for one function (formal for X = ω with its usual order, `can_fun`). The examples ℤ and ω + ω* are [Lean] for the full universe only.
5. Agreement on ℕ is proved for orders X with an injective code X → ℕ and for the notions one by one. `MinCop`, `BSig2` and `SigmaCA` have no restatement in the old terms; they are put together from notions that have one. In other models the definitions can only be read.
6. "One program" for the comparison is inside a model one set `CmpS`, given by names of places; it does not depend on the order. That it is primitive recursive is not stated there; on ℕ it is the program `cmpT` (`cmp_true`).
7. `wo_iff` is a known theorem (Girard; Hirst) in the form for names. The proof here is direct and does not follow a source; I did not compare it with the published ones.
8. No nonstandard model is constructed as an example, and I am the author of both the hand proofs' formal versions and the definitions. A reader should check first: `Axm`, `AxD`, `MinCop`, `BSig2`, `KeepsD`.

## 3. Definitions (exact)

Namespace `LogicUnity.CrossRepo.WeakBase`, 𝔐 a model with `RCA0 𝔐`. Names, orders, sums, copies as in `clos-models/NOTE.md`, section 4.

- `RS 𝔐`: seven relations on numbers (sum, closed, one, indecomposable, times, mark, next). `Axm R n`: the list `Axs` of `RoadCrossRootMainBenchClaxDef`, all quantifiers bounded by n, with the places 0 and 1 for z and o.
- A datum D is one number: `fst D` places and seven coded tables, read by `datR D`. `Fm D`: the code is in normal form. **`AxD D := Fm D ∧ Axm (datR D) (fst D)`**, a bounded condition (`sig_axD`).
- **`CopD D' L D c`**: c is an increasing tuple of `fst D` names over the order (D', L) with the relations of D.
- `SdN D m`: D has m closed indecomposable places other than 1. `LeaD`: a copy that no copy undercuts at any place.
- `Shf D₁ σ x y`: y arises from x by applying σ to the seeds. `Inc`: σ is an increasing function of the model. `KeepsD g`: g maps every copy of every D with `AxD D` to a copy of D.
- `Can D c`: c is the copy along ω whose seeds are 0, 1, … without gap and whose marks leave out at most one number at a time. `CmpS`: the pairs ((D,i),(E,j)) with name i of D ≤ name j of E.
- `GoodO D L`: for each m, if there is an increasing m-tuple, there is a least one.
- `MinCop`: for every `WO D' L`, every D with `AxD D` and every nonempty set C of the model whose members are copies of D, some c ∈ C is such that each c' ∈ C with c' ≤ c at all places equals c.
- `BSig2`: for every bounded R and every a, if ∀x<a ∃y ∃z ∀w R(x,y,z,w), then one b bounds a suitable y for all x < a.
- `SigmaCA`: {x : P x} is a set of the model for every Σ⁰₁ P with parameters.

## 4. Theorems in all models

| Module | Lines | Content |
|---|---|---|
| `RoadWeakBaseCltLaw` | 403 | laws of order, sum and product of names; no induction |
| `RoadWeakBaseCltAx` | 331 | a closed tuple satisfies the list (`axm_of_closed`) |
| `RoadWeakBaseCltReal` | 599 | every structure with the list is realized along every linear order with any increasing seeds (`real`) |
| `RoadWeakBaseCltDat` | 326 | data: `ax_of_closed` (exactly one datum), `closed_of_ax`, `axD_iff`, `copD_closed` |
| `RoadWeakBaseCltHull` | 278 | every finite set of names lies in a closed one, without new seeds (`hull`) |
| `RoadWeakBaseCltOcc` | 126 | `rep_names`, `uniq_names`, `iso_names`, `sdN_ex`, `occ_names` |
| `RoadWeakBaseCltRec` | 211 | `rec_names`, `shift_uniq` |
| `RoadWeakBaseCltCmp` | 400 | `leaD_ex`, `can_fun`, `cmpS_mem`, `cmp_names`, `cmp_wo`, `agree_names` |
| `RoadWeakBaseCltMin` | 369 | `min_iff` |
| `RoadWeakBaseCltOrd` | 507 | `wo_iff` |
| `RoadWeakBaseCltGood` | 192 | `good_iff_least`, `no_least_all`; on ℕ `wo_true`, `good_true`, `keeps_true` |
| `RoadWeakBaseCltTrue` | 233 | agreement on ℕ |

What the proofs use: bounded and Σ⁰₁ induction, comprehension for sets that are both Σ⁰₁ and Π⁰₁. Recovery needs one Σ⁰₁ induction (marks are fixed). Comparison and agreement hold along every linear order for those patterns that have least copies there.

*BΣ⁰₂ from minimal elements.* Not by pigeonhole as in `closed-strength`: for x < a the least y that has not failed up to stage s is a tuple that only grows; coded as a descending sequence of flat copies along one well-order, a minimal one gives the common bound. So Hirst's theorem on pigeonhole is no longer needed.

*ACA₀ from well-orders.* For an injective f put a later stage t below s as long as no value smaller than f(s) has appeared after s. A descending sequence consists of true stages and computes the range of f. If there is none, the order is a well-order, and the names built from the stages that look true at t, with the next values as marks, descend.

## 5. Agreement on ℕ

`Dp D P`: the datum D and the old pattern P have the same places and relations.

| Coded | Old | Theorem |
|---|---|---|
| `AxD D` | `Ax P`, one to one | `ax_dp`, `dp_ax` |
| `CopD`, `LeaD` | `CopN`, `LeaN` | `copD_true`, `leaD_true` |
| `SdN D m` | m = `sdN P` | `sdN_true` |
| `Shf` | `Nor.map σ` | `shf_true` |
| `KeepsD g` | the left side of `rec_nor` | `keeps_true` |
| `CmpS` | `cmpT` | `cmp_true` |
| `WO`, `GoodO` | `WellFoundedLT`, `Good` | `wo_true`, `good_true` |
| `BSig2` | true | `bsig2_std` |

## 6. Table: the statements of `closed-strength`

"All models" = [Lean] in every model of RCA₀.

| Statement | Strength over RCA₀ | Grade now | Theorem |
|---|---|---|---|
| Finite closed sets = copies of the patterns, every linear order | provable | all models | `rep_names` |
| Every finite set of names lies in a finite closed one | provable | all models | `hull` |
| One pattern for each closed set; same pattern iff isomorphic | provable | all models | `uniq_names`, `iso_names` |
| D has a copy iff X has `sdN D` elements | provable | all models | `occ_names` |
| Maps that keep copies are the shifts | provable | all models | `rec_names`, `shift_uniq` |
| Along a well-order each pattern with a copy has a least copy | provable | all models | `leaD_ex` |
| Least copies of all patterns with a copy: exactly the good orders | provable | all models | `good_iff_least` |
| Comparison of least copies by one set, agreement of two orders | provable | all models | `cmp_names`, `agree_names` |
| Nonempty sets of copies have minimal elements | BΣ⁰₂ | all models | `min_iff` |
| The same for one fixed pattern | provable | [hand] | — |
| One function to all least copies | ACA₀ | all models | `ca_iff_clos` |
| The same along ω | provable | all models | `can_fun` |
| N(X) is a well-order for every well-order X | ACA₀ | all models | `wo_iff` |
| Nonempty sets of copies have a least element | false, along ω | all models | `no_least_all` |

**What is missing for "the calculus of closed sets is formalized in RCA₀".** Correct now: "its theorems on names are proved in Lean for every model of RCA₀". For the full sentence one needs (a) a syntax for second-order arithmetic with derivations, and either the completeness theorem or the proofs themselves as derivations; (b) the statements as formulas of that syntax, with a proof that `Sig0` is the class of bounded formulas; (c) a decision that the calculus means names, since iterates cannot be spoken about in RCA₀.

## 7. Checks

Official build of the twelve modules: exit 0, no warning in them (`scratch/build-summary.log`). All 548 declarations use only propext, Classical.choice, Quot.sound (`scratch/Ax.log`, with the statements and definitions printed). Kernel replay: `scratch/kernel.log`. 3 975 lines; with `clos-models` 7 040.

## 8. Suggested text

**ROADMAP.md, row "3. One measure: calculi".** Old:

> all of it provable in RCA₀ [hand, N:closed-strength; least copies in every model of RCA₀ in Lean, not audited, N:clos-models]

New:

> all of it, for names, true in every model of RCA₀ [Lean, not audited, N:clos-models-2]; provability by the completeness theorem, not formal

Same row, last column. Old: "formal proofs in RCA₀; for moving maps" New: "derivations in a formal system RCA₀; for moving maps"

**ROADMAP-DETAILS.md, "Strength of the level of closed sets".** Old: "All parts of the level are provable in RCA₀ [hand; arithmetical cores in Lean]." New:

> All parts of the level hold in every model of RCA₀ [Lean, not audited, see below].

Old: "Beyond the level, for all countable well-orders X given by their order relation alone: one function" … up to "not proved here." in the same paragraph. New:

> Beyond the level, for all countable well-orders X given by their order relation alone: one function to the least copies of all patterns is equivalent to ACA₀ (if the first ω elements of X are given as a sequence, RCA₀ is enough [hand]), minimal elements of all sets of copies, for all patterns, to BΣ⁰₂ (for one fixed pattern RCA₀ is enough [hand]), WO(N(X)) to ACA₀. So the theorems of the level have no strength above RCA₀; weaker theories were not examined. **Proved in every model of RCA₀, numbers possibly nonstandard** [Lean, modules `RoadWeakBaseClos*` and `RoadWeakBaseClt*`, not audited; `lanes/main/agents-2026-12-23/clos-models-2/NOTE.md`]: data with the list `Ax` are realized by closed tuples of names and back (`closed_of_ax`, `ax_of_closed`); hulls (`hull`); representation, uniqueness, occurrence, recovery along every linear order (`rep_names`, `uniq_names`, `occ_names`, `rec_names`); least copies for all patterns exactly along good orders (`good_iff_least`); comparison by one set and agreement (`cmp_names`, `agree_names`); and the three equivalences (`ca_iff_clos`, `min_iff`, `wo_iff`). On ℕ the coded notions are the usual ones (`ax_dp`, `copD_true`, `cmp_true` and others). "In every model" is provability by the completeness theorem, not proved here; points of iterates do not occur in the models, only names.

**ROADMAP-DETAILS.md, paragraph on the maps `down`, `up`.** Old: "that the maps keep the order is proved in Lean, not written out in RCA₀." New:

> that the maps keep the order is proved in Lean, not written out in RCA₀. The equivalence itself is proved directly for names in every model of RCA₀ [Lean, not audited, `RoadWeakBaseCltOrd.wo_iff`].

**lanes/main/stage-3/STATE.md.** Old: "The strength over RCA₀ is by hand (`closed-strength`, second reading in `stage3-page-2`), except least copies and "one function ⇔ ACA₀", which are proved in every model of RCA₀ (`clos-models`)." New:

> The level and the three equivalences (ACA₀ twice, BΣ⁰₂) are proved in every model of RCA₀ (`clos-models`, `clos-models-2`); derivations in a formal system are missing.

Old: "and formal proofs in RCA₀ for `clos`;" New: "and derivations in a formal system RCA₀ for `clos`;"

**lanes/main/stage-3/EXPOSITION.md** says "by hand" in two places (the paragraph "How long is the order of the names?" and point 1 "Strength"). Both can now say "proved in Lean for every model of RCA₀". I give no wording, since the text has its own marks for grades.
