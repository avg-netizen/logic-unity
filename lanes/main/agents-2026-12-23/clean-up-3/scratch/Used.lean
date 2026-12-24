import LogicUnity.CrossRepo.RoadClosureIHead
/-! Direct uses: theorems and definitions of modules by Dot or Gemini that occur in statements or proofs of `RoadClosureIHead`. -/
open Lean in
run_cmd do
  let env ← getEnv
  let some own := env.getModuleIdx? `LogicUnity.CrossRepo.RoadClosureIHead | throwError "no module"
  let mut out : NameMap (NameSet) := {}
  for (n, i) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some own then
      let v := (i.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
      for e in i.type.getUsedConstants ++ v do
        if let some k := env.getModuleIdxFor? e then
          let m := env.header.moduleNames[k.toNat]!
          let s := m.getString!
          if s.startsWith "Dot" || s.startsWith "Gemini" || s == "RoadClosureICore" then
            out := out.insert e ((out.find? e |>.getD {}).insert n)
  for (e, ns) in out.toList do
    let k := (env.getModuleIdxFor? e).get!
    logInfo m!"{env.header.moduleNames[k.toNat]!.getString!}  {e}  in {ns.toList.map (·.getString!)}"
