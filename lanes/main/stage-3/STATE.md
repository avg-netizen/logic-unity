# Stage 3, one measure: index of the results

State of 23 December 2026, written for people who work on it. In words: `EXPOSITION.md`. Status, audits and grades of each result: ROADMAP.md, row "3. One measure". This index replaces the list moved here from ROADMAP.md at commit be03e77. The longer page on general structures, hierarchies and names of measures is `EXPOSITION.md` at commit 73853f4. Modules are in `lean/LogicUnity/CrossRepo/`, prefix `RoadCrossRootMain`. *Not audited* means: no second reader of the statements.

"V normal at δ" is `NormalAt V κ δ`, in the plain files `NormalFor V κ δ`. "Ample δ" is ω^δ = δ or δ = 0 (`ample_iff`); `LimC δ` is δ = ω^(ω^a), a a limit (`limC_iff`).

## Names of measures (`Meas{Names,Canon,Rank,Count,Two*}`; normal measures on all subsets of Ω)

- Two names give the same measure below U iff they agree on a set in U; Mitchell's order and, for Ω well-ordered, the rank are read off the names (`same_iff`, `below_iff`, `rankIso`); at most 2^#Ω measures lie below U (`card_pred_le`); W is below U iff it belongs to the ultrapower by U (`mitchell_iff_mem`).
- One name of W for all measures above it, if the rank of W is below #Ω⁺ · #Ω⁺ and at most #Ω measures share it (`absolute_of_few_sq`); it can fail if more than 2^#Ω share it (`no_absolute_of_rank`), and under a hypothesis on the segments also between these bounds (`gap_fails`).

## Structures with a measure (`CoitPart*`, `CoitTwo*`, `CoitSig*`; no large cardinal)

- Two iterates along a regular uncountable θ above the numbers of functions, both well-ordered, agree on the common sets (`Measured.compare`); the size condition is needed (`size_needed`). Under the same rule one is an initial part of the other (`Short.initial_part`).
- The iterate is again such a structure if every large set has a member (`iterate`, `sumIso`).

## Levels L_δ[V] (`CoitLev*`, `CoitInn*`, `CoitStep*`, `CoitDir*`, `CoitCond*`, `CoitAgree*`)

- The main theorems from plain definitions: `PlainMeas` (9 statements), `PlainMore` (10), proofs in `PlainMeasProof`, `PlainMoreProof`. The clauses of `IsIteration` determine the iterate for well-orders only; for a dense order without first element they also allow the constant system. For all linear orders use `IsIterateAt` (`PlainIter`): `iterates_exist_all`, `iterates_unique_all`.
- J-levels after Schindler and Zeman, indexed by limit ordinals (definitions in `PlainJ`): `levels_agree` (J_δ[V] = L_δ[V] if ω·δ = δ; not known to be exact), `levels_differ` (at d + ω for V = ∅, ω·d = d > 0), `one_measure_J`, `condensation_J`. Measurable cardinals from mathlib's ultrafilters: `measurable_iff`; at ω `omega_differs` (*not audited*).
- Stages of an iteration are levels (`stage`), the maps between them (`pi_fix`, `pi_kap`, `pred_iff`), iterating a stage (`stage_add`), agreement at a club of stages (`agree_club`), the measure of a stage is in no later stage (`pred_notin`).
- Łoś's theorem for all formulas iff witnesses can be chosen by functions of the level (`los_all_iff`); for a cardinal δ > κ iff no cofinal function κ → δ is definable over the level (`card_unif_iff`); failure for some δ (`exists_bad`).
- At cardinals δ > κ (`CoitCrd*`, second reader for the statements `audit-front`): Łoś fails iff L_{δ+1}[V] has a nondecreasing unbounded function κ → δ (`next_iff`); it fails at ℵ_{α+κ} if L_δ[V] is correct about cardinals (`aleph_fails`, `inner_fails`), holds if no level has such a function (`reg_los`); after the first step the maps are elementary (`one_step`, M_1 well-founded). `sing_los`: it can hold at cofinality cof κ, below a regular limit cardinal.
- Closed δ that are not ample: `not_ample`, `same_sets_iff`, `exists_flip`.
- All δ > κ with ω·δ = δ (`CoitCld*`, namespace `Dir.Cld`, *not audited*; well-founded iterates are a hypothesis): `ultrapower_level`, `ultrapower_theta`, `compare_theta`, `stage_add`, `stage_compare`, `agree`, `agree_club`; closed lengths for closed δ: `level_closed`, `theta_closed`.
- Collapses and two critical points for these δ (`CoitLow*`, *not audited*): `condensation_low`, `condensation_normal`, `same_iff`; `level_two_plus` (κ ≤ κ′ closed, lengths from κ⁺ of L[V], κ′⁺ of L[V′] on); `short_fails`; the images of κ do not depend on the length from κ⁺ of L[V] on (`kp_same`).
- Small levels: `small_level_exists`, `condensation_move`, `ptw_unique`; exact form `small_level_exact`, `no_extension` (V normal at d is a hypothesis), `ptw_kap_unique`; `truth_mem`, `truth_not`. Disagreement: `Dis.levels_disagree_ae`, `Dis.levels_disagree_countable`, `Dis.no_agr`, `Dis.first_differ`; plain statements in `PlainDis`: `disagree_almost_all`, `disagree_somewhere`, `disagree_countable`, `agree_from_plus`; at κ itself `Mix.exists_lim`, `Mix.disagree_measure`, `Mix.disagree_infinite`, `Mix.disagree_list`, `Mix.disagree_succ`, plain statements in `PlainMix`; κ⁺ of L[V] and the number of these levels: `agree_exact`, `disagree_below`, `same_length_below`, `disagree_remaining`, `agree_own_plus` (`CoitBndPlain`), `plus_exists`, `disagree_plus_l`, `disagree_kappa`, `disagree_full`, `relations_enough`, `family_card` (`CoitMnyPlain`), the two definitions of κ⁺ of L[V] agree (`Mny.plus_same`); at length exactly μ = κ⁺ of L[U] (`CoitGap*`, *not audited*): `disagree_at_plus` (μ of cofinality ω), `cut_exact`, `wf_cut`; second readers `audit-disagree`, `audit-bound` (*not audited*: `Dis.no_agr`, `Dis.first_differ`); `Sam.not_initial`, `Sam.levels_two`, `Sam.no_unif_level`.
- Levels from games and ideals: `exists_level_card`, `level_iff`, `answers_iff_measure`, `exists_level_ideal`, `measure_of_dense`.

## Calculi (`MeasCalc*`, `MeasSum*`, `MeasPat*`, `MeasExp*`, `MeasNf*`, `MeasFin*`, `MeasLab*`, `MeasClos*`, `MeasClax*`, `MeasPrd*`, `MeasOt*`, `Bench*`)

- Levels that pass the test: `order_passes`, `decomp_passes`, `fin_passes`, `clos_passes`, `axl_passes`, `prd_passes`, `closedMovers_passes`, `mrp_passes`. `lab` has B and F and no least copies (`lab_all`).
- Which relations are needed: `each_needed`, `sums_needed`, `tim_needed`, `next_needed`, `four_iff`, `prd_need`; which restrictions: `open_next`, `omega_needed`.
- Refinement of patterns: `names_forgotten`, `not_exhausted`, `front_iff`, `minimal_least`.
- Programs without search for decomposed patterns: `direct_iff`, `nform_iff`, `finite_bound` (*not audited*).
- Closed sets with products: `pcl_rep`, `pcl_passes`, `pcl_rigid`, `pcl_free`. With "x = ω" in place of "closed letter" (`Frl*`): `frl_rep`, `frl_passes`, `move_iff`, `frl_shift_fails`, `frl_seedless`, `frl_occurs`, `frl_not_rigid`; without a sign for ω `fro_not_least`, `fro_front` (*not audited*).
- Order of the names: `Nor.iter`, `type_nor`, `principle_iff`, `one_iff`.
- Closed sets over N(X) alone (`MeasStr*`, `BenchStr*`): `every_order`, `good_order`, `well_order`, `good_not_wf`, `int_not_good`, `no_least`; finite cores `core_real`, `core_least`, `core_mono`, `core_ren`, `core_rec`; constructions for the reversals `pig`, `blk_wf`, `rng_read`, `least_first`. The strength over RCA₀ is by hand (`closed-strength`, second reading in `stage3-page-2`), except least copies and "one function ⇔ ACA₀", which are proved in every model of RCA₀ (`clos-models`).
- Moving maps: `one_mover`, `not_along_nat`, `minCopies_iff`, `fill`; all patterns, along every infinite ordinal (`BenchMfr*`, second reader `audit-front`): `movers_front_all`, `movers_uniform`, `movers_occ_all`, `same_front`; a closure from the maps alone and its level (`BenchMrp*`, *not audited*): `exists_hull`, `mrp_rep`, `mrp_passes`, `mrp_few`, `mrp_not_types`, `scales_iff`, `moves_pattern`, `min_parts`; on the older level `closedMovers_few`, `old_all`; with sums, closed patterns only: `gen_least`, `gen_in` (*not audited*).
- Inside M_I: order, sums and points on the image of κ (`sum_low`, `sum_agree`, `sum_agree_self`, `sum_recover`, `sum_named_agree`); order with limits and points (`coloured_points`, *not audited*). All good index orders agree with each other; a bad one does not agree with itself.
- Membership: `undecidable`, `no_compare`, `free_iff`, `no_least`, `one_set`.

## Open

- Strength of the calculi other than `clos`, and formal proofs in RCA₀ for `clos`; use in a proof; several measures.
- Levels below κ⁺ with the same κ can disagree (`Dis.levels_disagree_ae`, from a normal measure alone). Open: whether some W with well-founded iterates, normal at a length d ≥ μ = κ⁺ of L[U], disagrees with the normal measure U on all subsets, when μ < κ⁺ has uncountable cofinality (yes for cofinality ω, `disagree_at_plus`); κ⁺ many small levels in disagreement if κ⁺ of L[U] is less than κ⁺; whether κ determines the levels with definable elements without `Unif` (`Unif` can fail, `Sam.no_unif_level`); a criterion for elementary maps at cardinals δ that are the δ-th cardinal of L_δ[V]; an example not taken from a normal measure on all subsets.
- Collapses, and two critical points, for limits δ with ω·δ ≠ δ; a short first level against a long second one; two short levels on κ < κ′ that are not stages of the same V at some lengths; V and V′ for a collapse with κ′ = κ, κ not a subset of the part, d < κ⁺ of L[V′].
- For `mrp` and `mmp` (maps in the patterns, `mover-maps`, *not audited*): strength bounds, use in a proof, a program for diagrams with forbidden maps; whether a level counts as one with moving maps if the maps carry no information of their own (question to the user).
- Occurrence and minimal copies for patterns with sums and moving maps; one theorem for calculi with functions of L_δ[V] (`lanes/main/BLOCKED-OPUS56.md`, entries 21 and 22; open to others).
- Carlson's closure `Ca`: a list of axioms. Products: axioms for the closed patterns (`pcl`) in terms of the facts alone; so far the class is given by a program that reads names (`closed-products`).
