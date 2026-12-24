import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpGen
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfCst
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfSuc
import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfCmp
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLong
import LogicUnity.CrossRepo.RoadCrossRootMainPlainLalProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
open Lean Elab Command in
/- A search through all constants used (types, values, constructors) with one common set of visited names. It collects every axiom met, for all declarations of the modules together. -/
run_cmd do
  let env ← getEnv
  let pres := ["BenchNrpGen", "BenchElf", "PlainLong", "PlainLal", "PlainCla", "CoitLal", "CoitCla"]
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut missing : Array Name := #[]
  for pre in pres do
    let mut n : Nat := 0
    let mut stack : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if (("LogicUnity.CrossRepo.RoadCrossRootMain" ++ pre).isPrefixOf (toString env.header.moduleNames[i]!)) then
        for c in env.header.moduleData[i]!.constNames do
          stack := stack.push c
          if !c.isInternal then n := n + 1
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      match env.checked.get.find? c with
      | none => missing := missing.push c
      | some i =>
        if i matches .axiomInfo _ then axs := axs.push c
        stack := stack ++ i.type.getUsedConstants
        if let some v := i.value? (allowOpaque := true) then stack := stack ++ v.getUsedConstants
        if let .inductInfo v := i then stack := stack ++ v.ctors.toArray
    logInfo m!"{pre}: {n} declarations; constants seen so far {seen.size}; axioms of all so far {axs}; not found {missing}"
