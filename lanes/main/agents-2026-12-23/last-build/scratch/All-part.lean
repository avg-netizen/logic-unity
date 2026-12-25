import LogicUnity.CrossRepo.RoadRootCrossRoot
import LogicUnity.CrossRepo.RoadRootMixed
import LogicUnity.CrossRepo.RoadRootOneMeasure
import LogicUnity.CrossRepo.RoadRootRest
import LogicUnity.CrossRepo.RoadRootTrackA
import LogicUnity.CrossRepo.RoadWeakBaseBatStd
import LogicUnity.CrossRepo.RoadWeakBaseClnNat
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndSep
import LogicUnity.CrossRepo.RoadWeakBaseCvbSen
import LogicUnity.CrossRepo.RoadWeakBaseExactInd
import LogicUnity.CrossRepo.RoadWeakBaseExprCodType
import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseFinTapPad
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSep
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize
import LogicUnity.CrossRepo.RoadWeakBaseFinTapUp
import LogicUnity.CrossRepo.RoadWeakBaseFnlStd
import LogicUnity.CrossRepo.RoadWeakBaseGtzCtl
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilStd
import LogicUnity.CrossRepo.RoadWeakBaseKrsMain
import LogicUnity.CrossRepo.RoadWeakBaseMTypePhi
import LogicUnity.CrossRepo.RoadWeakBaseMifStd
import LogicUnity.CrossRepo.RoadWeakBaseNtySen
import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
import LogicUnity.CrossRepo.RoadWeakBaseOnlStd
import LogicUnity.CrossRepo.RoadWeakBaseOrdACov
import LogicUnity.CrossRepo.RoadWeakBasePatRef
import LogicUnity.CrossRepo.RoadWeakBaseRetDep
import LogicUnity.CrossRepo.RoadWeakBaseSepFGEnd
import LogicUnity.CrossRepo.RoadWeakBaseSepGOrd
import LogicUnity.CrossRepo.RoadWeakBaseSepGSep
import LogicUnity.CrossRepo.RoadWeakBaseSepHSep
import LogicUnity.CrossRepo.RoadWeakBaseSepMSep
import LogicUnity.CrossRepo.RoadWeakBaseSocKrs
import LogicUnity.CrossRepo.RoadWeakBaseSynPar
import LogicUnity.CrossRepo.RoadWeakBaseTibCAca
import LogicUnity.CrossRepo.RoadWeakBaseTibCGod
import LogicUnity.CrossRepo.RoadWeakBaseTibMain
import LogicUnity.CrossRepo.RoadWeakBaseTibSAll
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetUCon
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiEach
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiEmb
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPaCon
import LogicUnity.CrossRepo.RoadWeakBaseLinKt
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap
/-! All modules of own.txt in one file, through the six root files: that it compiles says that no two of them (and of the modules they import) clash. Then every constant of these modules is followed
through types and values down to the axioms, with one table for all. No use is made of stored lists of axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let own : NameSet := (← IO.FS.lines "own-part.txt").foldl (fun s l => if l == "" then s else s.insert l.toName) {}
  let mut todo : Array Name := #[]
  let mut mods : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if own.contains m then
      mods := mods.succ
      todo := todo ++ d.constNames
  let start := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut thms : Nat := 0
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.checked.get.find? c | throwError "unknown {c}"
    for e in i.type.getUsedConstants do unless seen.contains e do todo := todo.push e
    if let some v := i.value? (allowOpaque := true) then
      for e in v.getUsedConstants do unless seen.contains e do todo := todo.push e
    match i with
    | .axiomInfo _ => axs := axs.push c
    | .thmInfo _ => thms := thms.succ
    | .inductInfo v => for e in v.ctors do unless seen.contains e do todo := todo.push e
    | _ => pure ()
  IO.println (String.intercalate " " ["modules", toString mods, "constants in them", toString start, "reached", toString seen.size, "theorems among these", toString thms, "modules imported", toString env.header.moduleNames.size, "axioms", toString axs.toList])
