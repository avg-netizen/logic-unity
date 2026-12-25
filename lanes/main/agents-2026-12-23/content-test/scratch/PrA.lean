import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
open LogicUnity.CrossRepo.RnCategoricity Alexander313.Carlson
#print SoundHierarchy.first
set_option pp.all false
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let some c := (← getEnv).find? ``SoundHierarchy.first | return
  let ns := c.type.getUsedConstants.filter fun n => (n.toString.splitOn "Condition").length > 1
  for n in ns do
    let some d := (← getEnv).find? n | continue
    logInfo m!"{n} : {d.type}\n:= {d.value?.getD default}"
    for m in (d.value?.getD default).getUsedConstants do
      if let some e := (← getEnv).find? m then
        if let some v := e.value? then
          if !(`Finset).isPrefixOf m && (m.toString.splitOn "Alexander").length > 1 || (m.toString.splitOn "Original").length > 1 then logInfo m!"{m} := {v}"
