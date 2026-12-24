import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTru
open Lean Elab Command LogicUnity.CrossRepo.WeakBase.Gtz.Std
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseGtzStd").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#check @ins_tF
#check @tF_subst
#check @tF_relabel
#check @tF_toFormula
#check @ins_op
#check @co_inst
#check @cl_next
#check @ng_ng_tF
#check @idn
#check @pa_dv
#check @pa_pat
#check @pa_bot_pat
#check @der_true
#check @tr_co
#check @co_true
#print axioms pa_pat
#print axioms pa_bot_pat
#print axioms co_true
#print axioms LogicUnity.CrossRepo.UsualPa.PA.sound
