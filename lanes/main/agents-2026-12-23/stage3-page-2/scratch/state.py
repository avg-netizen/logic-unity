p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/stage-3/STATE.md'
s=open(p).read()
R=[
("For all linear orders use `IsIterateAt` (`PlainIter`): `iterates_exist_all`, `iterates_unique_all`.",
 "For all linear orders use `IsIterateAt` (`PlainIter`): `iterates_exist_all`, `iterates_unique_all`.\n- J-levels after Schindler and Zeman, indexed by limit ordinals (definitions in `PlainJ`): `levels_agree` (J_δ[V] = L_δ[V] if ω·δ = δ; not known to be exact), `levels_differ` (at d + ω for V = ∅, ω·d = d > 0), `one_measure_J`, `condensation_J`. Measurable cardinals from mathlib's ultrafilters: `measurable_iff`; at ω `omega_differs` (*not audited*)."),
("exact form `small_level_exact`, `no_extension`, `ptw_kap_unique` (*not audited*).",
 "exact form `small_level_exact`, `no_extension` (V normal at d is a hypothesis), `ptw_kap_unique`; `truth_mem`, `truth_not`. Disagreement: `Sam.levels_disagree`, `Sam.not_initial`, `Sam.levels_two`, `Sam.no_unif_level`."),
("- Order of the names: `Nor.iter`, `type_nor`, `principle_iff`, `one_iff`.",
 "- Closed sets with products: `pcl_rep`, `pcl_passes`, `pcl_rigid`, `pcl_free`. With \"x = ω\" in place of \"closed letter\" (`Frl*`): `frl_rep`, `frl_passes`, `move_iff`, `frl_shift_fails`, `frl_seedless`, `frl_occurs`, `frl_not_rigid`; without a sign for ω `fro_not_least`, `fro_front` (*not audited*).\n- Order of the names: `Nor.iter`, `type_nor`, `principle_iff`, `one_iff`.\n- Closed sets over N(X) alone (`MeasStr*`, `BenchStr*`): `every_order`, `good_order`, `well_order`, `good_not_wf`, `int_not_good`, `no_least`; finite cores `core_real`, `core_least`, `core_mono`, `core_ren`, `core_rec`; constructions for the reversals `pig`, `blk_wf`, `rng_read`, `least_first`. The strength over RCA₀ is by hand (`closed-strength`, second reading in `stage3-page-2`)."),
("- Two-sided strength, use in a proof, several measures.",
 "- Strength of the calculi other than `clos`, and formal proofs in RCA₀ for `clos`; use in a proof; several measures."),
]
for a,b in R:
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
open(p,'w').write(s)
