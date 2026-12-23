import LogicUnity.CrossRepo.RoadCrossRootUniqGap
import LogicUnity.CrossRepo.RoadCrossRootPlainWit
import LogicUnity.CrossRepo.RoadCrossRootPlainWitRun
import LogicUnity.CrossRepo.RoadCrossRootPlainWitLimit
import LogicUnity.CrossRepo.RoadCrossRootPlainWitSlow
import LogicUnity.CrossRepo.RoadCrossRootOpsSlow
import LogicUnity.CrossRepo.RoadCrossRootOpsSlowName
import LogicUnity.CrossRepo.RoadCrossRootOpsUpper
import LogicUnity.CrossRepo.RoadCrossRootOpsStretch
import LogicUnity.CrossRepo.RoadCrossRootOpsChainRun
import LogicUnity.CrossRepo.RoadCrossRootOpsSlowEx
/-! Eighth audit: axioms of every declaration in the new and the audited modules. -/
open Lean Elab Command
def mods : List String := ["UniqGap","PlainWit","PlainWitRun","PlainWitLimit","PlainWitSlow","OpsSlow","OpsSlowName","OpsUpper","OpsStretch","OpsChainRun","OpsSlowEx"]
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
