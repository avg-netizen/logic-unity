import LogicUnity.CrossRepo.DotEClosureCommonRootRows
import LogicUnity.CrossRepo.DotEClosureTerminalSweepImmediate
open Lean
-- For each Dot module: constants of GeminiEClosureHorizon used directly.
run_cmd do
  let env ← getEnv
  let g := `LogicUnity.CrossRepo.GeminiEClosureHorizon
  let names := env.header.moduleNames
  let mut tot : NameSet := {}
  let mut mods : Nat := 0
  for i in [0:names.size] do
    let m := names[i]!
    unless m.toString.startsWith "LogicUnity.CrossRepo.DotEClosure" || m.toString.startsWith "LogicUnity.CrossRepo.JointPinsClosure" do continue
    let mut u : NameSet := {}
    for c in env.header.moduleData[i]!.constNames do
      if let some ci := env.find? c then
        for d in ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do
          if let some j := env.getModuleIdxFor? d then
            if names[j.toNat]! == g then u := u.insert d; tot := tot.insert d
    if m.toString.startsWith "LogicUnity.CrossRepo.DotEClosure" then mods := mods + 1
    unless u.isEmpty do
      logInfo m!"{m.componentsRev.head!}: {u.toList.map (fun n => n.componentsRev.head!)}"
  logInfo m!"dot modules loaded {mods}; all used {tot.toList.map (fun n => n.componentsRev.head!)}"
/-- Which main theorems rest on which, through all proofs. -/
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := Id.run do
  let mut st := todo; let mut s := seen
  while !st.isEmpty do
    match st with
    | [] => break
    | c :: r =>
      st := r
      if s.contains c then continue
      s := s.insert c
      if let some ci := env.find? c then
        for d in ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do
          if !s.contains d then
            if let some j := env.getModuleIdxFor? d then
              if (`LogicUnity).isPrefixOf env.header.moduleNames[j.toNat]! then st := d :: st
  return s
run_cmd do
  let env ← getEnv
  let C := `LogicUnity.CrossRepo
  for t in [C ++ `DotEClosurePacketFrontier.terminal_forces_real_residual, C ++ `DotEClosurePacketTerminal.gap_forces_terminal_cofinal_pin, C ++ `JointPinsClosureTerminalPin.gap_forces_terminal_cofinal_pin, C ++ `DotEClosureCapDescent.actual_anchor_modes, C ++ `DotEClosureCommonRootRows.RootRow.respond, C ++ `DotEClosurePositiveOriginHeight.normal_measure_infinite_origin_height_stage] do
    unless env.contains t do logInfo m!"missing {t}"; continue
    let s := reach env [t] {}
    let mut ms : NameSet := {}
    let mut gs : List Name := []
    for c in s.toList do
      if let some j := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[j.toNat]!
        ms := ms.insert m
        if m == C ++ `GeminiEClosureHorizon then gs := c.componentsRev.head! :: gs
    let dot := ms.toList.filter fun m => (m.toString.splitOn "DotEClosure").length > 1
    logInfo m!"{t}\n modules {ms.size}; from Gemini horizon: {gs}\n Dot modules: {dot.map (fun n => n.componentsRev.head!)}"
