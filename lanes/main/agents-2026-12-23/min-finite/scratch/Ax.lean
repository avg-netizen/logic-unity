import LogicUnity.CrossRepo.RoadWeakBaseMifSen
import LogicUnity.CrossRepo.RoadWeakBaseMifStd
open Lean Elab Command
-- All declarations of the four modules: the axioms that occur, and the number of declarations.
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`LogicUnity.CrossRepo).isPrefixOf env.header.moduleNames[i.toNat]! && (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseMif").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
open LogicUnity.CrossRepo.WeakBase.Mif LogicUnity.CrossRepo.WeakBase.Std
#check @min_list
#check @good_iff_min
#check @idx_fun
#check @om_list
#check @lisF_iff
#check @every_prv
#check @minD_true
#check @fin_true
#check @any_true
#check @succ_type
