import LogicUnity.CrossRepo.RoadCrossRootCallsOnlyTapes
import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite
import LogicUnity.CrossRepo.RoadCrossRootNamesOrdEJump
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreMain
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreB
import LogicUnity.CrossRepo.RoadCrossRootStandInsList
import LogicUnity.CrossRepo.RoadCrossRootStandInsSquare
import LogicUnity.CrossRepo.RoadCrossRootLimitEntriesCalls
import LogicUnity.CrossRepo.RoadCrossRootOrdETestComp
import LogicUnity.CrossRepo.RoadCrossRootOrdETestOut
/-! The names used in HANDOVER.md, CROSS-ROOT: full name, module, axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  for s in ["mainQuestion_iff_limitStep","LimitStep","entries_form","no_program","phiOmTopTab_spec","namesC_of_phiOmTop_gap","phiOmTop_lt_core","names_tabTrans","namesA_iff_namesC","namesB_iff_namesC","JumpP","NextP","EpsP","ordE_iff","ordJ_iff","ordJ_of_table","next_of_table","next_known","next_table","jump_of_eps","mainQuestion_iff","Finds","Finds.names","OpOk","names_with","Idle.row","Idle.grp","Idle.lap","Mult.row","Mult.grp","Weak.close","same_rank","same_rank_square","insT_spec","insV","last_calls","ordE_test","known_in","outT_spec","MainQuestion","NamesC","NamesA"] do
    let suf := s.toName
    let l := env.constants.fold (init := #[]) fun a n _ => if suf.isSuffixOf n && !n.isInternal then a.push n else a
    for n in l do
      let m := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      if (toString (m.getD `x)).startsWith "LogicUnity" then
        let ax ← Elab.Command.liftCoreM (collectAxioms n)
        logInfo m!"{s} | {n} | {m} | {ax.filter fun a => !(a ∈ [``propext,``Classical.choice,``Quot.sound])}"
