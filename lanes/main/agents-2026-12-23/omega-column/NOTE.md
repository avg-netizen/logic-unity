# omega-column: the level with ξ ↦ ω·ξ over ω + Y, in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Modules `lean/LogicUnity/CrossRepo/RoadWeakBaseOmc{Dat,Nam,Bel,Min,Rec,Sen}.lean`, namespace `LogicUnity.CrossRepo.WeakBase.Omc`. No existing module was changed. Models may have nonstandard numbers; k is a standard number.

**Result [Lean].** The column ω·ξ of `../named-strength/NOTE.md`, rows 2, 4, 5, 6, 8, holds in every model of RCA₀, and each row is a sentence that RCA₀ proves. Rows 2, 4, 5, 6: RCA₀ is enough. Row 8, minimal elements: equivalent to IΣ⁰₂. Row 4, recovery, is also proved for β + ξ.

## 1. Errors, weak points, missing

1. **One old paragraph is wrong and still stands.** `named-strength/NOTE.md`, section 4, "**Row 8.** As for `clos`: … BΣ⁰₂ gives a common stage", contradicts the corrected table above it. This is the argument that `hand-remarks` found wrong. New text in section 7.
2. **The notions for ω·ξ are compared with the ordinals only in part.** `ClosedM`, `FctS`, `DatM` are the arithmetical definitions of `restriction-models`. That the map on names is ω·ξ on ℕ is a theorem (`mul_true`); that `ClosedM` and `CopM` on ℕ are "closed" and "copy" of `rep S` is not. For β + ξ this exists (`closedB_true`, `copB_true`).
3. **Occurrence below a name is proved for one name at a time** (`occ_below`): for each a there is a set. One set for all names a together was not examined. The hand argument in `named-strength`, row 6, distinguishes two cases for a given a and does not say this. Occurrence in the whole world, for all data at once, has one set (`occ_mul`).
4. **Recovery is about functions of the model** between the names of two worlds, and "keeps all patterns" is said with data: each closed tuple goes to an increasing tuple of names with the same datum. A map that is only definable is not covered. That `KeepM`, `KeepB` on ℕ is the hypothesis of `rep_recover` is not a theorem.
5. For ω·ξ the image of a closed tuple is again closed (`two_closed`), so it does not matter that `KeepM` does not ask for it. For β + ξ I did not prove the same.
6. Row 7 for ω·ξ, "one function to all least copies ⇔ ACA₀", stays [hand]; it was not part of this target. Row 3 has no theorem of its own; `cop_iff` and `copM_closed` contain its substance.
7. All worlds are ω + Y. Y may be empty or finite. A linear order X without this form is not covered; there the map need not exist (`ca_iff_mul`).
8. "k members" is a scheme, one sentence for each standard k (`minMN_prv`).
9. No second reader. Definitions, statements and proofs have the same author. The derivations exist by the completeness theorem; none is written down.

## 2. On paper first

**Closed tuples.** A name over ω + Y has finite exponents and exponents (1, u), u in Y. ω·ξ raises the finite ones by 1 and leaves the others. Let P be a datum of a closed tuple y with n members.
- There is one *canonical* tuple κ over ω + ω with this datum, using the first r elements of the second ω (`form_ex`, `canP_uniq`), and y is the image of κ under one increasing r-tuple of Y; the finite exponents stay. Conversely each image of κ under an increasing r-tuple is closed and has the datum P (`cop_iff`).
- The finite exponents are below n, because preimages belong to the tuple (`fin_lt`), and r ≤ n. So κ is bounded by a number computed from P, and P ↦ (r, κ) is a function of the model, on a set O of the model. **Y does not occur in this** (`can_fn`).

**Least copies, comparison, occurrence.** The least copy is the image of κ under the first r elements of Y. They exist in RCA₀, also for nonstandard r (`first_tuple`).
- *Comparison.* The members of two least copies are ordered as in the canonical tuples: the first r and the first r′ elements of Y agree where both are defined. So one set, computed over ω + ω, compares all least copies of all data, for **all** well-orders Y at once (`cmp_all`). This is more than was asked.
- *Occurrence.* P occurs over ω + Y iff P is in O and Y has r elements in increasing order. One set O and one function r serve all linear orders Y (`occ_all`). For one well-order Y the lengths of increasing tuples form a set, all numbers or an initial part (`siz_ex`), so occurrence is decided by a set (`occ_mul`).
- *Below a name a*: if the part of Y below the first exponent of a has increasing tuples of every length, every datum in O occurs below a. If not, the elements of Y not above it form a finite list, and one tries the finitely many tuples.
No table of gaps is needed, which cost IΣ⁰₂ for β + ξ, and no collection.

**Minimal elements.** *Upper bound.* ω + Y is a well-order (`sum_wo`), and a set of copies for ω·ξ is a set of copies without a map over it; now use `minB_of_isig`. For a standard number of members the same with `minB_fix`. *Lower bound.* Write (1, u) for each exponent u of a name over Y. On such names ω·ξ is the identity, so closed tuples without a map become closed tuples for ω·ξ, copies become copies and the order stays (`lft_closed`, `lft_cop`). So the statement for ω·ξ gives the one for β = 0, which gives IΣ⁰₂ (`isig_of_min0`). If no exponent of y is in Y, y is its only copy (`rigid`).

**Recovery, what the statement is in a model.** Two linear orders Y, Y′; g is a function of the model. g keeps all patterns if each closed tuple y over ω + Y goes, member by member, to an increasing tuple of names over ω + Y′ with the same datum. The theorem: this is so iff there is an increasing function σ of the model from Y to Y′ such that g(x) is x with (1, σ u) in place of (1, u), finite exponents unchanged. σ is determined by g (`sig_uniqM`), and each σ has a g (`ext_mul`).
- *Proof.* For names x, x′ take a closed tuple with both (`sup_ex`). Its image has the same datum, so both are images of one canonical tuple; so one relation that respects the orders takes x to g(x) and x′ to g(x′) (`two_mul`). With x′ = ω^(1,u), one reads σ u from g(x′).
- *β + ξ*: the proof is the same, with ξ ↦ β + ξ in the first world and ξ ↦ β′ + ξ in the second. A closed tuple for β is closed for 0, so `two_zero` serves in place of `two_mul`. In addition σ takes β to β′, since the datum of a closed tuple with 0 and β says S 0 = β. β = β′ = 0 is the level without a map. β′ need not be assumed to be a name.

## 3. Definitions

| Name | Place | Meaning |
|---|---|---|
| `ValM`, `CopM` | `Dat` 25, 27 | x is a value of ω·ξ; c is a copy of y: a copy without a map over ω + Y, with the same facts y_q = ω·y_p and "y_q is a value" |
| `CanP` | `Dat` 96 | κ over ω + ω is the canonical tuple of the datum P and uses r elements of the second ω |
| `LeastM`, `LeaPM` | `Nam` 28, 32 | c is the least copy of y; c is the least closed tuple with the datum P; least means: at no place above another one |
| `OccM` | `Nam` 30 | some closed tuple has the datum P |
| `LeaAtM`, `CmpAtM`, `OccAtM`, `CmpPAtM` | `Nam` 34, 36, 39, 41 | for one Y: least copies; one set comparing least copies of closed tuples; one set for occurrence; one set comparing least copies of data |
| `OccLt` | `Bel` 22 | some closed tuple with the datum P has all members less than a |
| `MinAtM`, `MinM` | `Min` 28, 32 | for each closed y and each nonempty set C of the model of copies of y there is c in C such that each c′ in C which is at no place above c is c; for one Y; for all well-orders Y |
| `KeepM`, `KeepB` | `Rec` 29, 32 | g keeps all patterns, for ω·ξ; for ξ ↦ β + ξ and ξ ↦ β′ + ξ |
| `Ap` | `Rec` 35 | v = σ u for u in Y; `SeqR (Ap D σ)` applies σ to each exponent, `RM (Ap D σ)` to those in Y only |

## 4. Theorems

In every model of RCA₀.

| Theorem | Place | Content |
|---|---|---|
| `cop_iff`, `can_fn` | `Dat` 123, 219 | closed tuples with datum P = images of the canonical tuple; P ↦ (r, κ) is a function of the model without Y |
| `fin_lt` | `Dat` 144 | finite exponents are less than the number of members |
| `sup_ex` | `Nam` 47 | Y linear: each finite list of names has a least closed superset |
| `lea_mul`, `cmp_mul`, `occ_mul`, `cmpP_mul`, `all_mul` | `Nam` 96, 140, 182, 187, 207 | Y a well-order: the four statements; all together |
| `cmp_all` | `Nam` 127 | one set compares the least copies of all data for all well-orders Y |
| `occ_all` | `Nam` 157 | one set and one function decide occurrence for all linear orders Y |
| `occ_below` | `Bel` 69 | Y a well-order, a a name: one set decides which data occur below a |
| `sum_wo` | `Min` 35 | Y a well-order ⇒ ω + Y a well-order |
| `minM_iff` | `Min` 170 | **`MinM` ⇔ IΣ⁰₂** |
| `minM_fix` | `Min` 66 | for closed tuples with k members minimal elements exist |
| `rigid` | `Min` 173 | no exponent in Y ⇒ y is its only copy |
| `rec_mul`, `rec_add` | `Rec` 180, 278 | **recovery** for ω·ξ and for β + ξ, Y and Y′ linear, β a name |
| `ext_mul`, `ext_add` | `Rec` 234, 327 | each function σ of the model gives a function g of the model on the names |
| `sig_uniq`, `sig_uniqM` | `Rec` 347, 352 | g determines σ |
| `two_closed` | `Rec` 94 | for ω·ξ an increasing tuple with the datum of a closed tuple is closed, also in another world |

## 5. Sentences (`Sen`)

| Derivable in RCA₀ | Line | Content |
|---|---|---|
| `supM_prv` | `Sen` 247 | least closed supersets, Y linear |
| `leaM_prv`, `cmpM_prv`, `occM_prv`, `cmpPM_prv` | `Sen` 249, 251, 253, 255 | the four statements, for all well-orders Y |
| `cmpAll_prv`, `occAll_prv` | `Sen` 259, 261 | the forms with one set for all Y |
| `belM_prv` | `Sen` 257 | occurrence below each name |
| `minM_prv` | `Sen` 266 | IΣ⁰₂ ⇔ minimal elements |
| `minMN_prv` | `Sen` 268 | for each k: minimal elements for closed tuples with k members |
| `recM_prv`, `recB_prv` | `Sen` 270, 272 | recovery for ω·ξ and for β + ξ |

For each there is a theorem `tru_…` in the same module: the sentence is true in a model of RCA₀ iff the statement about sets of the model holds.

## 6. Checks

* Official build of the six modules: completed, 4164 jobs, no warnings in them (`scratch/build2.log`, not committed).
* Axioms: `propext`, `Classical.choice`, `Quot.sound` for all 344 declarations (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`.
* Kernel replay with leanchecker: six modules, all accepted (`scratch/kernel-final.log`).
* No statement is empty by its hypotheses: `rec_mul` and `rec_add` are equivalences, `ext_mul` and `ext_add` give functions g for each σ; `minM_iff` has a principle on the other side.
* A second reader has to look at `CopM`, `LeaPM`, `MinAtM`, `KeepM`, `KeepB`, `OccLt`, and at the statements of the `tru_…` theorems.

## 7. Suggested text

Each old text occurs exactly once in its file (`scratch/quotes.py`).

**ROADMAP.md**, row `rep S`. Old:

> ω·ξ adds none if the worlds are given so that the map exists on the names [hand]; that it exists on the names over every infinite well-order is equivalent to ACA₀;

New:

> ω·ξ adds none if the worlds are given as ω + Y, so that the map exists on the names: finite closed supersets, least copies, one comparing set, one set for occurrence and recovery are derivable in RCA₀ (`Omc.supM_prv`, `leaM_prv`, `cmpPM_prv`, `occM_prv`, `recM_prv`) [Lean, no second reader, N:omega-column]; that it exists on the names over every infinite well-order is equivalent to ACA₀;

**ROADMAP-DETAILS.md**, "Strength of the level with one named map (`rep S`)", three places. Old:

> Then finite closed supersets, representation, isomorphism and recovery are provable in RCA₀ for both maps, for linear orders X. For ω·ξ, as without S, so are least copies for each pattern, comparison and occurrence by one function.

New:

> Then finite closed supersets, representation, isomorphism and recovery are provable in RCA₀ for both maps, for linear orders X. For ω·ξ, as without S, so are least copies for each pattern, comparison and occurrence by one function. In Lean, in every model of RCA₀ and as derivable sentences, for ω·ξ over ω + Y: least closed supersets (`Omc.sup_ex`), least copies, comparison and occurrence (`Omc.all_mul`), with one comparing set for all well-orders Y (`Omc.cmp_all`), occurrence from the number of elements of Y (`Omc.occ_all`), and occurrence below each single name (`Omc.occ_below`). Recovery, for both maps: a function of the model between the names of two worlds sends closed tuples to increasing tuples with the same datum iff it comes from an increasing function of the orders, which for β + ξ takes β to β′ (`Omc.rec_mul`, `Omc.rec_add`) [no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]. Representation and isomorphism have no theorem of their own in the models.

Old:

> for ω·ξ, IΣ⁰₂ for minimal elements is [hand].

New:

> for ω·ξ over ω + Y minimal elements are equivalent to IΣ⁰₂, too, and for a standard number of members RCA₀ is enough (`Omc.minM_iff`, `Omc.minM_fix`) [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]; that one function to all least copies is equivalent to ACA₀ is [hand] for ω·ξ.

**ROADMAP-DETAILS.md**, "Use in a proof". Old:

> those of `rep S` for ω·ξ are provable in RCA₀ [hand]

New:

> those of `rep S` for ω·ξ over ω + Y, least copies, comparison, occurrence and recovery, are derivable in RCA₀ [Lean, no second reader, `lanes/main/agents-2026-12-23/omega-column/NOTE.md`]

**lanes/main/weak-base/EXPOSITION.md**, section 4, two places. Old:

> | For every well-order X, ω^X is a well-order | equivalent to ACA₀ | `Hnd.pw_iff` | yes, `Hnd.pw_prv` | `audit-combined-10` |

New:

> | For every well-order X, ω^X is a well-order | equivalent to ACA₀ | `Hnd.pw_iff` | yes, `Hnd.pw_prv` | `audit-combined-10` |
> | For ω·ξ over every order ω + Y, Y linear: each finite list of names lies in a least closed set | RCA₀ | `Omc.sup_ex`† | yes, `Omc.supM_prv`† | nobody |
> | For ω·ξ over every well-order ω + Y: least copies; one set compares them; one set decides which abstract tables occur | RCA₀ | `Omc.all_mul`† | yes, `Omc.leaM_prv`†, `Omc.cmpPM_prv`†, `Omc.occM_prv`† | nobody |
> | For ω·ξ over every well-order ω + Y: each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Omc.minM_iff`† | yes, `Omc.minM_prv`† | nobody |
> | A function between the names of two worlds keeps all patterns iff it comes from an increasing function of the orders; for ω·ξ and for β + ξ | RCA₀ | `Omc.rec_mul`†, `Omc.rec_add`† | yes, `Omc.recM_prv`†, `Omc.recB_prv`† | nobody |

Old:

> ω·ξ adds nothing if the worlds are given so that the map exists on the names *(hand, `named-strength`)*.

New:

> ω·ξ adds nothing to the level without a map if the worlds are given as ω + Y, so that the map exists on the names. The reason: the finite exponents of a closed set are fixed by its pattern, and the others are moved as if there were no map. So one set compares all least copies for all Y at once [`Omc.cmp_all`†]. That one function to all least copies needs ACA₀ also for ω·ξ is argued by hand only *(`named-strength`)*.

**lanes/main/stage-3/EXPOSITION.md**, section 3, "Strength". Old:

> ω·ξ adds nothing if the worlds are given so that the map exists on the names *(hand)*;

New:

> ω·ξ adds nothing if the worlds are given as ω + Y, so that the map exists on the names: RCA₀ is enough for least copies, comparison and occurrence [`WeakBase.Omc.all_mul`†] and for recovery [`WeakBase.Omc.rec_mul`†];

**lanes/main/agents-2026-12-23/named-strength/NOTE.md**, two places (a note of an earlier target; the first is an error). Old:

> **Row 8.** As for `clos`: along a descending sequence of copies each exponent is constant from some stage on; BΣ⁰₂ gives a common stage.

New:

> **Row 8.** *For `clos` only*: along a descending sequence of copies each exponent is constant from some stage on; BΣ⁰₂ gives a common stage. In ω^X this is wrong, since a later exponent may go up when an earlier one goes down; there one needs an induction along the exponents for a Σ⁰₂ statement, IΣ⁰₂ (corrected 24 December: `../hand-remarks/NOTE.md`, section 2.3).

Old:

> (corrected 24 December: `../hand-remarks/NOTE.md`; BΣ⁰₂ was wrong in the first three columns) | ⇔ IΣ⁰₂ [Lean] | ⇔ IΣ⁰₂ [hand] |

New:

> (corrected 24 December: `../hand-remarks/NOTE.md`; BΣ⁰₂ was wrong in the first three columns) | ⇔ IΣ⁰₂ [Lean] | ⇔ IΣ⁰₂ [Lean, `../omega-column/NOTE.md`, also rows 2, 4, 5, 6] |
