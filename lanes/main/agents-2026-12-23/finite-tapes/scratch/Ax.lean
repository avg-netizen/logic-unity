import LogicUnity.CrossRepo.RoadWeakBaseTapRow
import LogicUnity.CrossRepo.RoadWeakBaseTapParse
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
import LogicUnity.CrossRepo.RoadWeakBaseTapText
import LogicUnity.CrossRepo.RoadWeakBaseTapStdRow
import LogicUnity.CrossRepo.RoadWeakBaseTapStdParse
open Lean in
run_meta do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadWeakBaseTapRow, `LogicUnity.CrossRepo.RoadWeakBaseTapParse, `LogicUnity.CrossRepo.RoadWeakBaseTapLegal, `LogicUnity.CrossRepo.RoadWeakBaseTapText, `LogicUnity.CrossRepo.RoadWeakBaseTapStdRow, `LogicUnity.CrossRepo.RoadWeakBaseTapStdParse]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in (env.header.moduleData[i.toNat]!).constNames do
      let ax ← Lean.collectAxioms c
      n := n + 1
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do logError m!"{c}: {a}"
  logInfo m!"{n} declarations; an error is shown for any other axiom than propext, Classical.choice, Quot.sound"
open LogicUnity.CrossRepo.WeakBase
#print evt
#print dst
#print prs
#print Cod
#check @DD_def
#check @fn_prs
#check @prs_leg
#check @cod_eq
#check @Std.prt_std
#check @Std.prs_std
#check @Std.leg_std
#check @Std.cod_std
#check @Std.clt_std
#check @Std.cov_std
#print axioms prs_leg
#print axioms Std.cod_std
#print axioms Std.clt_std
