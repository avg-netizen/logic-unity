import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrVal
import LogicUnity.CrossRepo.RoadCrossRootMainBenchStrTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSheArith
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
  let mods := [`LogicUnity.CrossRepo.RoadCrossRootMainMeasStrCopy,`LogicUnity.CrossRepo.RoadCrossRootMainMeasStrName,`LogicUnity.CrossRepo.RoadCrossRootMainMeasStrSeq,`LogicUnity.CrossRepo.RoadCrossRootMainMeasStrVal,`LogicUnity.CrossRepo.RoadCrossRootMainBenchStrCore,`LogicUnity.CrossRepo.RoadCrossRootMainBenchStrTab]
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

section
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasStr
#check @every_order
#check @good_order
#check @well_order
#check @good_iff
#check @core_cmp
#check @core_cov
#check @core_real
#check @core_least
#check @core_mono
#check @core_seed
#check @core_ren
#check @core_rec
#check @core_programs
#check @tup_pat
#check @blk_wf
#check @pig
#check @rng_read
#check @least_first
end
