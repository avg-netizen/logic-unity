import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof
import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
open Lean Elab Command
/-! Control for `edges.txt`: the same question asked in the loaded environment. -/
def under (n : Name) : CommandElabM (Nat × NameSet) := do
  let env ← getEnv
  let mut seen : NameSet := {}; let mut todo := #[n]; let mut ms : NameSet := {}
  while todo.size > 0 do
    let x := todo.back!; todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some c := env.find? x | continue
    if let some i := env.getModuleIdxFor? x then ms := ms.insert env.header.moduleNames[i.toNat]!
    todo := todo ++ c.getUsedConstantsAsSet.toArray
    match c with
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v => todo := todo ++ v.all.toArray
    | _ => pure ()
  return (seen.size,ms)
run_cmd for n in [`LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain.mainResults,`LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.arithResults,`LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain.mainQuestion_iff] do
  let (k,ms) ← under n
  let f := ms.toList.filter fun m => (m.toString.splitOn "CrossRepo.RoadCrossRoot").length > 1
  logInfo m!"{n}: {(← getEnv).contains n}, {k} constants, {f.length} modules of the family"
  IO.FS.writeFile s!"/tmp/claude-1002/s/862958720427/scratchpad/{n.getString!}" ("\n".intercalate (f.map toString))
