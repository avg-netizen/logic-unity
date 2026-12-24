import LogicUnity.CrossRepo.RoadWeakBaseNamRel
import LogicUnity.CrossRepo.RoadWeakBaseNamLow
import LogicUnity.CrossRepo.RoadWeakBaseNamLea
import LogicUnity.CrossRepo.RoadWeakBaseNamMul
import LogicUnity.CrossRepo.RoadWeakBaseNamCmp
import LogicUnity.CrossRepo.RoadWeakBaseNamSbd
import LogicUnity.CrossRepo.RoadWeakBaseNamTab
import LogicUnity.CrossRepo.RoadWeakBaseNamStd
open Lean in
run_meta do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadWeakBaseNamRel, `LogicUnity.CrossRepo.RoadWeakBaseNamLow, `LogicUnity.CrossRepo.RoadWeakBaseNamLea, `LogicUnity.CrossRepo.RoadWeakBaseNamMul, `LogicUnity.CrossRepo.RoadWeakBaseNamCmp, `LogicUnity.CrossRepo.RoadWeakBaseNamSbd, `LogicUnity.CrossRepo.RoadWeakBaseNamTab, `LogicUnity.CrossRepo.RoadWeakBaseNamStd]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in (env.header.moduleData[i.toNat]!).constNames do
      let ax ← Lean.collectAxioms c
      n := n + 1
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do logError m!"{c}: {a}"
  logInfo m!"{n} declarations; an error is shown for any other axiom than propext, Classical.choice, Quot.sound"
set_option pp.funBinderTypes true
open LogicUnity.CrossRepo.WeakBase
#print LeaB
#print CmpB
#print ISig2
#print BSig2
#print MulF
#print ClosedB
#print CopB
#print LeastB
#check @copB_iff
#check @lea_iff
#check @ca_iff_mul
#check @cmp_iff
#print axioms lea_iff
#print axioms ca_iff_mul
#print axioms cmp_iff
#check @Std.closedB_true
#check @Std.copB_true
#check @Std.mul_true
#check @Std.rk_ex
#check @Std.ev_add
#print axioms Std.copB_true
#print axioms Std.mul_true
