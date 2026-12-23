import LogicUnity.CrossRepo.RoadCrossRootToolMain
import LogicUnity.CrossRepo.RoadCrossRootOpsTab
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootOpsFacts
/-! After the corrections: axioms of every declaration in the audited modules, then of the main theorems one by one. -/
open Lean Elab Command
def mods : List String := ["OpsBlock","OpsClass","OpsClosed","OpsPlace","OpsTab","WqoSxd","WqoEv","WqoTb","WqoMk2","WqoTrb","UniqFar","ToolTerm","Tool","ToolMain","MainClass","MainJoint","MainNames","OpsArith","OpsFacts"]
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
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms rankP_is_least
#print axioms mixP_rank
#print axioms mixP_named
#print axioms Tool.name_halts
#print axioms expP_reads
#print axioms expQ_iff
#print axioms decBlkM
#print axioms OrdZ.toP
#print axioms ordP_ends
#print axioms decOrdP
#print axioms valP_sound
#print axioms OrdP.found
#print axioms ordP_ranks
#print axioms otP_ranks
#print axioms tapeZ_iffP
#print axioms rankP_least
#print axioms cmpP_spec
#print axioms canonP_iff
#print axioms canonP_old
#print axioms readR_iff
#print axioms sumP_spec
#print axioms mulP_spec
#print axioms powrP_spec
#print axioms ordP_ordK
#print axioms joint_not_ordP
#print axioms rankP_height
#print axioms ordZ_lt_ordP
#print axioms expY_eq
#print axioms expY_calls
#print axioms sxD_eq
#print axioms Co.ev_eq
#print axioms levE_eq
#print axioms tbsOf_calls
#print axioms litAll_calls
#print axioms treeB_spec
#print axioms treeB_iff
#print axioms rdB_eq
#print axioms cmpB_eq
#print axioms covB_eq
#print axioms canonB_eq
#print axioms short_not_class
#print axioms half_not_class
#print axioms seed_not_class
#print axioms least_reached
#print axioms Tool.answer_means
#print axioms Tool.canon_spec
#print axioms Tool.Op.spec
#print axioms Tool.write_spec
#print axioms Tool.inP_yes
#print axioms Tool.inP_no
#print axioms Tool.inP_halts
#print axioms Tool.name_sound
#print axioms Tool.okD_iff
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
