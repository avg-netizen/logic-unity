import LogicUnity.CrossRepo.RoadWeakBaseClrSen
open Lean Elab Command
-- All declarations of the ten modules: the axioms that occur, and the number of declarations.
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`LogicUnity.CrossRepo).isPrefixOf env.header.moduleNames[i.toNat]! && (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseClr").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
open LogicUnity.CrossRepo.WeakBase.Clr
#print axioms shrink_num
#print axioms red_ex
#print axioms short_ex
#print axioms hull_few
#print axioms min_ex
#print axioms min_fun
#print axioms any_iff
#print axioms one_iff
#print axioms minFun_iff
#print axioms seed_least
#print axioms ord_zero
#print axioms ord_succ
#print axioms ord_init
#print axioms ord_lim
#print axioms rest_prv
#print axioms whole_prv
#check @min_ex
#check @min_fun
#check @any_iff
#check @one_iff
#check @seed_least
#check @ord_succ
#check @rest_prv
