import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`LogicUnity.CrossRepo.GeminiFiniteProofL2.pureBound_cnfAdd, `LogicUnity.CrossRepo.GeminiFiniteProofL2.cmpCnfExpr_eq_cmpCnf] do
    let some (.thmInfo t) := env.find? n | IO.println s!"{n} ?"
    let u := (t.type.getUsedConstants ++ t.value.getUsedConstants).filter fun c => c == `Ordinal || c == `NONote.repr || c == `ONote.repr || (`Ordinal).isPrefixOf c || (`Cardinal).isPrefixOf c
    IO.println s!"{n}: {u.toList.eraseDups}"
