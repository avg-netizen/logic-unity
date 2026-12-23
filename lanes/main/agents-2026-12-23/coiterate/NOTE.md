# Stage 3: a comparison of iterates for one normal measure

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-coiterate`. No existing module and not ROADMAP.md was changed.

**Status.** There is now a comparison of two iterates in which the size condition does work, and it is false without that condition. It covers agreement on the common sets and the equal height θ. That one iterate is an initial part of the other is proved only from a hypothesis, which the structures of the library do not give.

Modules: `RoadCrossRootMainCoitIterate` (one structure), `RoadCrossRootMainCoitCompare` (two structures, examples, initial parts). Build `scratch/build-summary.log`, audit `scratch/AxC.lean`: 72 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, empty or missing, first

- **"Agreement at every limit stage" is an effect of the old definition.** `StageAgreed` compares two sets by the seeds in them. If the sets are compared as sets of ordinals of the two iterates, agreement fails at every countable stage, limit or not, for two countable structures over the same measure (`countable_stage_fails`). **Remark (audit 18):** this has content at limit stages only. At the stage 0 and at every successor stage already one structure disagrees with itself (`self_zero`, `self_last` in `audit-18/scratch/VacCoit.lean`): no seed lies above the support, and a large set can have the same (empty) trace as a small one. At the stage 0 the two frames of the proof are the same frame. At limit stages no frame disagrees with itself (`self_limit`), so there the two frames are really different.
- **"Fewer than θ" cannot be replaced by "at most θ"** (`size_needed`, at θ = ℵ₁, again with one measure for both structures).
- **Not proved: the initial part.** `initial_part` has a hypothesis: the sets of each iterate form a level of one hierarchy over its own image measure. For models of the form J_α[U] this is part of the theory; here it is assumed. Section 4 says what is missing. **Remark (audit 18):** the Lean hypothesis is weaker than "form a level": the level only has to be contained in the named sets, and the conclusion is about the two levels, not about all named sets. If the families are the levels, the conclusion for the families follows (`families` in `VacCoit.lean`). With a step G that adds nothing the hypothesis holds for any two frames and the conclusion is about empty levels (`always`), so everything depends on the choice of G.
- **All measures here are total**: they decide every subset of Ω. The sources use measures that decide only the sets of the model, and assume iterability. So the theorems say nothing about small models in a universe without a normal measure.

## 2. The statement in the literature

Read by me: U. Ya'ar, *Models for short sequences of measures in the cofinality-ω constructible model*, arXiv 2109.04523, Definition 2, Lemma 9 and the proof of Theorem 11. Lemma 9 is quoted there from Koepke's thesis of 1983 (lemma 5.17; not read): let M be an iterable premouse over D and S an increasing sequence of regular cardinals greater than |M|, of the order type of the measurables of M. Then iterating M according to S gives a model J_α[D, CU↾S], where (κ,z) ∈ CU iff κ is a limit ordinal and z ⊆ κ contains a closed unbounded subset of κ. The proof of Theorem 11 uses it for the comparison: the iterates of several mice are initial segments of one model J_α*[D, CU↾S].

For one measure S = {θ}. The lemma then has three parts: the measurable is moved to θ; the image measure is the club filter of θ on the sets of the iterate; and the iterate is a level of the hierarchy over that filter. The third part gives "one is an initial part of the other".

Not read: Kunen 1970, Jech chapter 19 and Steel's notes (the files could not be opened), Koepke.

## 3. What is proved [Lean]

A `Frame Ω` is a set of functions Ωⁿ → Ω with the identity: the functions of a structure into its ordinals. It is not asked to be closed under anything. The iterate along I (`iter`) consists of their values at seeds, inside the iterated ultrapower `MixedIter.Ult` of the library. A set is named by any function S : Ωⁿ → P(Ω) and an increasing tuple of seeds. `shadow` is the set of the places of its members among the ordinals of the iterate (the transitive collapse). `Large` is the image measure: S(x) ∈ U for almost all x.

| Theorem | Statement | Hypotheses |
|---|---|---|
| `type_iter` | the iterate along θ has order type θ | U normal; ℵ₀ < θ; fewer than θ functions |
| `crit_club` | the critical points above any b form a club in θ | the same |
| `large_iff_club` | a named set is large iff its shadow contains a club of θ | the same, θ regular |
| `large_iff_tail` | the same with tails of the critical points | ℵ₀ < θ, no size condition |
| **`compare`** | both iterates have height θ; a set of ordinals with a name in both is large in both or in neither | two well-orders, a normal measure on each; θ regular, uncountable; fewer than θ functions in each frame |
| `compare_sub` | the same for one set inside another | the same |
| `iter_full`, `type_full` | all functions as frame: the whole ultrapower; its order type along θ is θ | θ larger than the number of functions Ωⁿ → Ω |
| `size_needed` | at θ = ℵ₁ a frame with one function and a frame with at most ℵ₁ functions disagree | U normal |
| `countable_stage_fails` | at each stage α < ω₁ two countable frames disagree | U normal |
| `countable_frames_agree` | at ℵ₁ no two countable frames disagree | U normal |
| `initial_part` | the lower family is a part of the higher one, with the same measure | as `compare`, and the families are levels of one hierarchy over their image measures |
| `initial_part_witness` | that hypothesis can hold with two different levels | fewer than θ functions |

The number of names of sets is never bounded; only the functions into the ordinals count.

**Where the size condition is used.** The elements below the seed i are given by a function of the frame and a finite set of indices below i (`card_below_seed`, from the least supports of the library). So there are fewer than θ of them, and the order type cannot pass θ. If the heights differ, the common sets are placed differently.

**The example.** Take the identity alone, and the identity with all constants below c. At a stage of the order type of c, the first iterate consists of the seeds only, and the constants are the first part of the second one, of the same order type. The set of all ordinals of the first iterate is large there. The same set of ordinals is bounded in the second iterate, so it is not large (`disagree`). A point c with ω₁ points below exists because a normal measure does not live on ω₁ (`uncountable_below`, `segment_of_type`).

**Relation to older modules.** `RnKunenMeasureComparison.kunen_measure_agreement` has the club argument for an abstract structure `IteratedMeasure`; its only instance there is a filter of tails, not an iteration. `MeasuredChain.chain_iso` is the analogue of `type_iter` with a measurable length in place of θ. The names of A-R1521 and A-R1588 can be used as S. That their product quantifier `prodMem` is the quantifier of `MixedIter` was not proved here.

## 4. What the library lacks for the classical form

1. Structures with membership: a frame has ordinals and named sets of ordinals, and no Łoś theorem of its own. That theorem needs closure of the functions under definable choice.
2. A measure that decides only the sets of the structure, with the condition that its restriction to a small family is in the structure (amenability), and iterability as a hypothesis in place of countable completeness.
3. A hierarchy such as J_α[N] with a definable step, and the fact that the iteration map sends levels to levels. `lev` has an arbitrary step G. `lev_local` proves the one general fact that is needed: a level depends only on the part of the predicate inside it.

With 1 to 3 the hypothesis of `initial_part` becomes a theorem, and the rest of the argument is already here.

## 5. The column "Lacks" against the library (list only)

| Stage | Entry | Finding |
|---|---|---|
| 0+ | global recognition and comparison | not found; the bound (b+1)·ω^ω stands |
| 2b | weak-base strength result, "in progress" | out of date: the row FINITE PROOF calls itself at its stopping point, with an upper bound [Lean] and order lemmas [hand] |
| 2b | "It also misses ranks …" | not a gap in knowledge: these are theorems, as the entry says |
| 2c | an upper bound for R | **there is one**: under a normal measure all valid ranks are below the countable ordinal `posStageOneI` (`ranks_below_posStageOneI`, `allRankSup_le_posStageOneI_of_normalMeasure`; also `ranks_below_core`). Lacking is a bound without a certificate or measure, or one with a notation; the row on (W) says so |
| 2c | the other entries | already qualified in the text; no further theorem looked for (CROSS-ROOT) |
| 3 | least names | depends on the meaning. Least **supports** exist for every element of an iterate (`MixedIter.least_name`, `supports_inter`). For dependent measure names nothing was found |
| 3 | several coherent measures; two-sided strength | not found, and not worked on. `MitchellLength.mitchell_length` (the ultrapower by the lower measure is shorter) and `MeasuresAgree.measures_agree` are about pairs, not coherent sequences |
| 3 | "Untouched since A-R1610" | out of date with this lane |
| 4 | everything | no module found by name or by the words Woodin, supercompact, strong cardinal |
| 5 | recognition; strength of the critical test; I2 | not found |
| Track A | one construction for all four families | not found |

No entry was found to be refuted. Skipped by the blocked list: stage 2a; in 2b least copies beyond the stem and RECOVER. The search was by names and statements, not by proofs, so "not found" is not "not there".
