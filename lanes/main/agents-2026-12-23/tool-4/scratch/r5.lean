import LogicUnity.CrossRepo.RoadCrossRootToolMain
open Lean LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
partial def path (env : Environment) (t : Name) (n : Name) (seen : NameMap Name) (todo : List (Name × Name)) : Option (NameMap Name) := none
run_meta do
  let env ← getEnv
  let mut seen : NameMap Name := {}
  let mut q := #[``Tool.Cli.main]
  seen := seen.insert ``Tool.Cli.main .anonymous
  let mut i := 0
  while i < q.size do
    let n := q[i]!; i := i+1
    let v? := match env.find? n with | some (.defnInfo d) => some d.value | some (.opaqueInfo d) => some d.value | _ => none
    if let some v := v? then
      for m in v.getUsedConstants do
        unless seen.contains m do seen := seen.insert m n; q := q.push m
  for t in [``descT,``valP] do
    let mut n := t; let mut l := [t]
    while n != ``Tool.Cli.main && !n.isAnonymous do n := (seen.find? n).getD .anonymous; l := n :: l
    logInfo m!"{l}"
