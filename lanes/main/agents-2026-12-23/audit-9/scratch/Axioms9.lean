import LogicUnity.CrossRepo.RoadCrossRootUniqMove
import LogicUnity.CrossRepo.RoadCrossRootUniqTall
import LogicUnity.CrossRepo.RoadCrossRootUniqRange
import LogicUnity.CrossRepo.RoadCrossRootOpsCall
import LogicUnity.CrossRepo.RoadCrossRootOpsLate
import LogicUnity.CrossRepo.RoadCrossRootOpsBlockCall
import LogicUnity.CrossRepo.RoadCrossRootOpsNote
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteLaw
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteFast
import LogicUnity.CrossRepo.RoadCrossRootOpsNoteRun
import LogicUnity.CrossRepo.RoadCrossRootMainClass
import LogicUnity.CrossRepo.RoadCrossRootMainMore
/-! Ninth audit: axioms of every declaration in the new and the audited modules. -/
open Lean Elab Command
def mods : List String := ["UniqMove","UniqTall","UniqRange","OpsCall","OpsLate","OpsBlockCall","OpsNote","OpsNoteLaw","OpsNoteFast","OpsNoteRun","MainClass","MainMore"]
run_cmd do
  let env ← getEnv
  for m in mods do
    let some i := env.getModuleIdx? (.mkStr `LogicUnity.CrossRepo ("RoadCrossRoot"++m)) | logInfo m!"{m}: not loaded"
    let ns := env.header.moduleData[i.toNat]!.constNames
    let mut all : NameSet := {}
    let mut bad : Array Name := #[]
    let mut thms : Nat := 0
    for n in ns do
      if let some (.thmInfo _) := env.find? n then thms := thms+1
      let ax ← liftCoreM (collectAxioms n)
      for a in ax do
        all := all.insert a
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do bad := bad.push n
    logInfo m!"{m}: {ns.size} constants, {thms} theorems, axioms {all.toList}, others in {bad.toList}"
