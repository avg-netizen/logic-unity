# Texts for lanes/main/weak-base/EXPOSITION.md

### 1. Error: four rows, not three

**Old:**

Everything here is for the simplest base, ε, except the last three rows of the table below.)

**New:**

Everything here is for the simplest base, ε, except the last four rows of the table below.) Sources are always *legal* here: the numbers that are no terms of the language are left out.

### 2. Error: "at present there is none" (there are daggers now); the list of files, incomplete and hard to read, replaced by one file

**Old:**

A dagger † marks a theorem whose statement has had no second reader; at present there is none. All authors and all readers were sessions of one language model, Claude Opus 5.6; no outside reader has gone through any of this. The files `PageA.lean` (sections 0 to 2) and `PageB.lean` (sections 3 and 4, and the three names on the principles in section 1) in `lanes/main/agents-2026-12-23/page-read/scratch/` print the statement and the axioms of every theorem named on this page, except the names of the last two parts of section 2, on PAT (statements and axioms in `gentzen-page/scratch/PageG.lean`) and on the finite form of covering (in `finite-form/scratch/PageF.lean`), the names `ar_pat`, `pat_ar_prv`, `Hil.*`, `nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`, `cov_nt_prv`, `covc_gf_prv` and `covc_between` (statements and axioms in `reader-1/scratch/PageR.lean`), the names `Rcm.*`, `Cvb.*` and the four `Uni.*` in the same row as `Cvb.*` in section 1 and `Lst.*`, `Lsn.*`, `Ret.*`, `Nty.*`, `Onl.*`, `Cln.*`, `MainBench.Cln.*` and `Syn.ret*` in section 4 (axioms in `rows-cover-models/scratch/AxRcm.lean`, `audit-combined-27/scratch/Ctl.lean`, `least-std/scratch/Ax.lean`, `audit-combined-21/scratch/AxLsn.lean`, `restriction-table/scratch/AxAll.lean`, `names-type/scratch/AxNty.lean`, `one-list/scratch/Ax.lean` and `clos-list/scratch/AxCln.lean` in the same folder `lanes/main/agents-2026-12-23`, statements in the modules `RoadWeakBaseRcm*`, `RoadWeakBaseCvb*`, `RoadWeakBaseLst*`, `RoadWeakBaseLsn*`, `RoadWeakBaseRet*`, `RoadWeakBaseNty*`, `RoadWeakBaseOnl*` and `RoadWeakBaseCln*`); they are two, because until 24 December the modules of the two groups used some names twice; now all can be imported together.

**New:**

A dagger † marks a theorem whose statement has had no second reader. All authors and all readers were sessions of one language model, Claude Opus 5.6; no outside reader has gone through any of this. The statement and the axioms of every theorem named on this page, printed by Lean, are in `lanes/main/agents-2026-12-23/weak-base-page/scratch/Names.log` (without the two in section 4 for which another file is named).

### 3. Overtaken: "not in RCA₀" and a needed bound on the codes; the definition of ACA₀ a second time; an older proof

**Old:**

On the usual numbers the finite form holds, with no hypothesis left [`flm_true` in `RoadWeakBaseKpiNat.lean`, by soundness: Π¹₁-CA₀ derives the sentence, and the usual numbers with all sets are a model; read by `kruskal-above-read`. An older proof is `flmArSent_nat`; for tapes as finite tables, without codes, `flm_tapes`].

**New:**

On the usual numbers the finite form holds, with no hypothesis left [`flm_true` in `RoadWeakBaseKpiNat.lean`]. Π¹₁-CA₀ derives it [`pi1_flm`], and already ACA₀ derives that the covering principle implies it [`cov_flm_aca`; all three in `RoadWeakBaseKpi*`, read by `kruskal-above-read`].

### 3b. (the end of the same paragraph)

**Old:**

 The argument can be carried out in ACA₀, that is RCA₀ with comprehension for formulas without set quantifiers: ACA₀ derives that the covering principle implies the finite form [`cov_flm_aca` in `RoadWeakBaseKpiFfm.lean`; read by `kruskal-above-read`]. There a bound for the codes of the tapes with at most N rows is needed [`rcg_cap`]. It comes from this: leave out the first three rows of a tape and count the others from 0; then each row has at most six entries, and in row number n they are at most n + 5 [`sb_RR`].

**New:**

(nothing)

### 3c. (the point in "What is not claimed")

**Old:**

- That the finite form is true is proved on the usual numbers, in Lean, not in RCA₀. Nothing is said here about whether RCA₀ derives it, nor about its strength.

**New:**

- Whether RCA₀ derives the finite form is not said, and nothing about its strength.

### 4. Error: "one implication" (there are three); "codes" for "tapes"; Π¹₁-CA₀ now stands in sections 1 and 2

**Old:**

- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀, that is RCA₀ with the axioms "the set of all a with ∀X θ(a, X) exists" for θ without set quantifiers, where θ may contain further numbers and sets as parameters, derives KT(Σ), and so the well-order of the canonical tapes and the covering principle [`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. It is not claimed that so much is needed. About the conclusion, the well-order of the canonical codes, one implication is proved: RCA₀ derives that, if no sequence of canonical codes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`]; and the same for notations with the Veblen function below Γ₀ and below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]. From the forms below ε₀ it goes on to a system of arithmetic: see “From the well-order to a system of arithmetic” in section 2. In a model with nonstandard numbers the forms and notations include nonstandard ones.

**New:**

- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀ derives it (section 2). It is not claimed that so much is needed. From below there are only implications that start from the conclusion: RCA₀ derives that, if no sequence of canonical tapes descends, then no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`], nor of notations with the Veblen function below Γ₀ or below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]; what follows for systems of arithmetic is in section 2. In a model with nonstandard numbers the forms and notations include nonstandard ones.

### 5. A reader was missing

**Old:**

[`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`]

**New:**

[`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; read by `reader-1`]

### 6. Not explained: Θ

**Old:**

and there is one list for both for *two* points and each Θ, these agree

**New:**

and for *two* points and each set of types there is one list for both, these agree

### 7. Not explained: WO

**Old:**

RCA₀ derives this from BΣ⁰₂ and WO(ω^(ω²))

**New:**

RCA₀ derives this from BΣ⁰₂ and "ω^(ω²) is a well-order"

### 8. Not explained: `ResC m`

**Old:**

and `ResC m` is the same statement [

**New:**

and the statement of the table, read in the usual numbers, is the same [

### 9. Not explained: mark

**Old:**

because they fix every mark, while a type does not tell the mark number 1 from the mark number 2 [

**New:**

because they fix every name in which no point of X occurs, while a type does not always tell two such names apart [

### 10. Said twice: legal sources

**Old:**

 A source here is a legal one: the numbers that are no terms of the language are left out. In KT_ℓ(3)

**New:**

 In KT_ℓ(3)

### 11. Overtaken by the rows for every base: an older, weaker version

**Old:**

 Under one more condition, no row (0,·,·,3,…), the same was proved before in `RoadWeakBaseBas*` *(read by `audit-combined-16`)*.

**New:**

(nothing)

### 12. New: Π¹₁-CA₀ in the list of principles

**Old:**

- **ACA₀**: every set defined by quantifiers over numbers exists. It implies both *(standard)*.

**New:**

- **ACA₀**: every set defined by quantifiers over numbers exists. It implies both *(standard)*.
- **Π¹₁-CA₀**: for each formula θ(a, X) without quantifiers over sets, in which further numbers and sets may be named, the set of all a with "for all sets X, θ(a, X)" exists. It implies ACA₀ [`Kpi.pi1_aca`]. No equivalence below is about it; it is only a system in which something is derived.

### 12b. (the next sentence spoke of "the other two")

**Old:**

also proves ACA₀; the same for the other two.

**New:**

also proves ACA₀; the same for BΣ⁰₂ and IΣ⁰₂.

### 13. New: the hypothesis KT(Σ) derived in Π¹₁-CA₀; before "**On paper.**"

**Old:**

**On paper.** The same argument

**New:**

**Where the hypothesis can be derived.** Π¹₁-CA₀ derives KT(Σ), and with it, now without a hypothesis, that the canonical tapes are a well-order, and the *covering principle*: in each sequence of recognized tapes a later one covers an earlier one [`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. The proof is the usual one for Kruskal's theorem: if there is a sequence without such a pair, take a least one, place by place, and get a smaller one from its branches. Comprehension with "for all sets" is used once, to find the least sequence; the rest uses ACA₀ only. It is not shown that so much is needed.

**On paper.** The same argument

### 14. New: what is known about the condition on a base

**Old:**

and the first row begins with 3. Tapes over a base

**New:**

and the first row begins with 3. Whether the second condition is needed is open. A search over all bases with a constant number m ≤ 20 of rows T(j), without this condition, found no tape that can be read in two ways, among the tapes with at most 46 + 2m rows after the three with which every tape begins *(computation, `base-three-search`)*. Tapes over a base

### 15. New: two rows in the table on arithmetic, one replaced

**Old:**

| If no sequence of Cantor normal forms below ε₀ descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv` | `reader-1` |

**New:**

| If no sequence of Cantor normal forms below ε₀ descends, or if no sequence of canonical tapes descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv`, `Hil.nd_pa_prv` | `reader-1` |
| **If no sequence of canonical tapes descends, the usual system with variables for sets, and comprehension for formulas without quantifiers over sets, does not derive ⊥** | | yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |

### 15b. (names)

**Old:**

`nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`.)

**New:**

`nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`. Names that begin with `Gts` are in `RoadWeakBaseGts*.lean`.)

### 16. New: the system with variables for sets; before "### A finite form of covering"

**Old:**

### A finite form of covering

**New:**

**With variables for sets.** The last row of the table is about a larger system: RCA₀ derives that, if no sequence of canonical tapes descends, it does not derive ⊥ [`Gts.Hil.nd_u2_prv`]. Its formulas also have variables X for sets of numbers, with t ∈ X and ∀X. The axioms and rules of the usual arithmetic hold for all these formulas; so induction is allowed also with ∀X. New are: if s = t and s ∈ Y, then t ∈ Y; ∀X F(X) implies F(Y); generalization for X; and *comprehension*: for each formula A(x) in which no ∀X occurs there is a set whose members are exactly the x with A(x). Such an A may contain further variables for numbers and for sets [`Gts.Hil.HDer`].

The proof has two steps as before. First, what this system derives is derived in a system S, which has terms {x : A} for sets, A without ∀X, and rules like those of PAT; comprehension is not an axiom there, but has a derivation [`Gts.Hil.hder_der`]. Second, if no sequence of canonical tapes descends, S has no derivation of the empty sequent [`Gts.nd_s_prv`]. Again trees with falling notations are computed. One thing is new: when a tree gets its notation, it is not yet known which set will be put for X, nor how large its formula is. So the axiom s ≠ t, s ∉ X, t ∈ X has the notation ω and not 1. The operation R first removes the cuts on formulas with ∀X; then one more operation takes the notation α to an ε-number above α, and below it there is room for all cuts that remain. So the notations go beyond ε₀; that they do not descend also follows from the hypothesis on the tapes [`nd_gam_prv`].

*What is shown beside this:* on the usual numbers all that the larger system derives is true, with X for any set of numbers [`Gts.Std.hder_true`]; and if in S the rule for ∀X loses its condition on the variable, the same construction gives a sentence that RCA₀ refutes [`Gts.looseSSent_not`]. *What is not shown:* the system is given on codes only; there is no comparison with a system written down apart from them, as `Hil.pa_iff` is for the arithmetic without sets. Nothing is proved for comprehension with ∀X in A. There is no converse, and nothing is said without the hypothesis. [All names with `Gts` read by `read-gentzen-sets`; the proof on paper by `gentzen-sets-read`.]

### A finite form of covering

### 17. The form of the sentences: out of "What is not claimed", since it is a result; with the two sentences on arithmetic

**Old:**

- In this sentence the parser and covering are written out by formulas with further quantifiers over numbers. RCA₀ derives that it is equivalent to a sentence "for all k there is w" over a part with bounded quantifiers only; w bounds n together with a witness [`flm_pi2_prv`, `flmPi2_shape` in `RoadWeakBasePitCov.lean`; no second reader yet]. Whether a simpler form exists is not said.

**New:**

(nothing)

### 17b. (its new place, before "**It is true.**")

**Old:**

**It is true.** On the usual numbers

**New:**

**The form of the sentences.** The parser and covering are written out here with further quantifiers over numbers. RCA₀ derives that the finite form is equivalent to a sentence "for every k there is w with θ(k, w)" in which θ has bounded quantifiers only [`Pit.flm_pi2_prv`†, `Pit.flmPi2_shape`†]; the same with the bound 2^(k^(i+1)) [`Pit.ffm_pi2_prv`†]. Here w is not n: it bounds n together with a witness for the computations. In the same way "PAT has no derivation of the empty sequent" and "the usual Peano arithmetic, on codes, does not derive ⊥" are equivalent to sentences "for every x, θ(x)" with θ of this kind [`Pit.pat_pi1_prv`†, `Pit.pa_pi1_prv`†; that θ is bounded: `Pit.ffmPi2_shape`†, `Pit.patPi1_shape`†, `Pit.paPi1_shape`†]. Whether simpler forms exist is not said.

**It is true.** On the usual numbers

### 18. Section 0: the hypothesis named

**Old:**

- Whether the hypothesis on trees in the answer for Mixed is needed, and how strong it is.

**New:**

- Whether the answer for Mixed needs its hypothesis KT(Σ), a statement about trees.

### 19. Section 0: the results on arithmetic were missing

**Old:**

The same holds when the tapes are written over any other base (section 2).

**New:**

The same holds when the tapes are written over any other base with two simple properties (section 2).

**Two consequences.** RCA₀ proves: if no sequence of canonical tapes descends, the usual Peano arithmetic derives no contradiction; nor does its extension by variables for sets, with comprehension for formulas without quantifiers over sets. And there is a finite form of the covering of tapes, a true statement about numbers only; RCA₀ proves that it, too, implies that Peano arithmetic derives no contradiction (section 2).

### 20. Section 7: where to start for these results

**Old:**

A note named `x` is the folder

**New:**

7. *Arithmetic and the finite form:* `RoadWeakBaseGtzDrv.lean` (PAT), `RoadWeakBaseGtzHilDrv.lean` and `RoadWeakBaseGtsHilDrv.lean` (the usual systems), `RoadWeakBaseGtsHilSen.lean`, `RoadWeakBaseFnlSen.lean`; Π¹₁-CA₀: `RoadWeakBaseKpiAx.lean`, `RoadWeakBaseKpiMain.lean`; notes `gentzen-page`, `gentzen-coded`, `gentzen-sets`, `finite-form`, `finite-form-pi2`, `kruskal-above`.

A note named `x` is the folder
