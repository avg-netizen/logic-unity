import LogicUnity.CrossRepo.RoadMixedSeedCriterion
import LogicUnity.CrossRepo.RoadMixedLeastSeven
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints
import LogicUnity.CrossRepo.GeminiClosureELimitWalls
import LogicUnity.CrossRepo.RoadClosureETwoPins
import LogicUnity.CrossRepo.RoadRankThreeLeftDouble
/-! The names used in HANDOVER.md, the other targets: full name, module, axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  for s in ["seed_criterion","no_least","no_least_of_smaller","greedy_exists","Greedy","Step","MixedLeast","two_recover_iff_from_six","two_recover_iff_eqBandAtlas","EqBandAtlas","two_invariant_of_no_edge","two_invariant_singleton","not_wall_lOm_le_add_D","wall_l1_mul_succ_add_D","lOm","stageOne_eq_coreLimit_of_cofinal_walls","above_ranked","five_double","above_large","above_ge_chain","chainTape","Reaches","narrowSup","tall_frame","reaches_iff_stableSup_le_allNarrowSup"] do
    let suf := s.toName
    let l := env.constants.fold (init := #[]) fun a n _ => if suf.isSuffixOf n && !n.isInternal then a.push n else a
    for n in l do
      let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      if (toString (m.getD `x)).startsWith "LogicUnity" then
        let ax ← Elab.Command.liftCoreM (collectAxioms n)
        logInfo m!"{s} | {n} | {m} | {ax.filter fun a => !(a ∈ [``propext,``Classical.choice,``Quot.sound])}"
