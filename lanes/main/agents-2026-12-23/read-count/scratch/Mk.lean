import LogicUnity.CrossRepo.RoadCoreTwoPlainCount
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut out := ""
  for (n, c) in env.constants.map₁.toList do
    if (`LogicUnity.CrossRepo.RoadFree).isPrefixOf n then
      if let some v := c.value? (allowOpaque := true) then
        let u := v.getUsedConstants
        if u.contains ``LogicUnity.CrossRepo.RoadFree.Mod.mk then out := out ++ s!"Mod.mk in {n}\n"
        if u.contains ``LogicUnity.CrossRepo.RoadFree.ord_wf then out := out ++ s!"ord_wf in {n}\n"
  logInfo out
