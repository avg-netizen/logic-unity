import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite
import LogicUnity.CrossRepo.GeminiClosureEWallTower
import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.RoadCrossRootNamesOrdEJump
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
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
  for s in ["epsTab_spec","blocksAbove","BlocksAbove","emitOm_spec","emitK_spec","AtomsOk","gain_six","wall_WT","not_wall_LT_lt_WT","wall_DT_mul_add_iff","not_wall_LOmTower_lt_add_omega","wall_succ","gap_stuck","RoadClosureETwoPins.Wall","OrdC","Entry.OrdJ","OrdW","MixedLeast","nativeStartSup","height","coreBound","Names","NOrdE.ordE_iff"] do
    let suf := s.toName
    let l := env.constants.fold (init := #[]) fun a n _ => if suf.isSuffixOf n && !n.isInternal then a.push n else a
    for n in l do
      let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      if (toString (m.getD `x)).startsWith "LogicUnity" then
        let ax ← Elab.Command.liftCoreM (collectAxioms n)
        logInfo m!"{s} | {n} | {m} | {ax.filter fun a => !(a ∈ [``propext,``Classical.choice,``Quot.sound])}"
