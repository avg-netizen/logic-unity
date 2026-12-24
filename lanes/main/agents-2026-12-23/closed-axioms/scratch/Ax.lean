import LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef
import LogicUnity.CrossRepo.RoadCrossRootMainBench
import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabName
import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContExp
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContMov
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContStage
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpLang
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinConst
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchGuard
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMove
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOcc
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccFront
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOrder
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSum
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumLang
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumRec
import LogicUnity.CrossRepo.RoadCrossRootMainBenchZero
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-! No clash of names with the other benchmark modules, and the axioms of the new modules. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := [`LogicUnity.CrossRepo.RoadCrossRootMainMeasClaxDef,`LogicUnity.CrossRepo.RoadCrossRootMainMeasClaxReal,`LogicUnity.CrossRepo.RoadCrossRootMainBenchClaxDef]
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  let mut ax : Array Name := #[]
  for (c,_) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    if mods.contains env.header.moduleNames[i.toNat]! then
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        if !ax.contains a then ax := ax.push a
        if !([`propext,`Classical.choice,`Quot.sound].contains a) then bad := bad.push c
  logInfo m!"{n} declarations, axioms {ax}, others {bad}"

/-! The project's own constants on which the definition `Ax` depends, directly or through others. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : List Name := [`LogicUnity.CrossRepo.MainBench.Ax]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: t =>
      todo := t
      if seen.contains c then continue
      seen := seen.insert c
      if let some i := env.find? c then
        for d in i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[] do
          if (`LogicUnity).isPrefixOf d && !seen.contains d then todo := d :: todo
  logInfo m!"{seen.toList}"

section
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasClax
#check @axs_iff
#check @ax_iff
#check @ax_rep
#check @axl_passes
#check @wkl_occurs
#check @axl_occurs_iff
end
