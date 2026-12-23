import LogicUnity.CrossRepo.RoadCrossRootOpsNamTape
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
import LogicUnity.CrossRepo.RoadCrossRootWqoWex
import LogicUnity.CrossRepo.RoadCrossRootWqoWdec
import LogicUnity.CrossRepo.RoadCrossRootWqoWnew
import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadCrossRootFastWalk
/-! Sixth audit: axioms of every declaration in the audited modules, then of the theorems cited in the texts. -/
open Lean Elab Command
def mods : List String := ["OpsCone","OpsUnique","OpsNames","OpsMeet","OpsNew","OpsNam","OpsLaw","OpsNamTape","WqoWtm","WqoWar","WqoWix","WqoWsy","WqoWbl","WqoWnew","WqoWatt","WqoWwri","WqoWdec","WqoWrd","WqoWex","Plain","PlainRank","FastShape","FastShift","FastTape","FastMove","FastCone","FastWalk"]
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
#print axioms OrdP.toC
#print axioms OrdK.toC
#print axioms decOrdC
#print axioms blkQ_iff
#print axioms OrdC.low
#print axioms ordC_ranks
#print axioms ordK_ranks
#print axioms ordC_ordK
#print axioms rankP_ordK
#print axioms ordC_closed
#print axioms newT_spec
#print axioms term_name
#print axioms canN_iff
#print axioms canon_all
#print axioms canonK_in
#print axioms canonK_rank
#print axioms canonK_iff
#print axioms canonK_idem
#print axioms nameCl_sound
#print axioms nameCl_halts
#print axioms OrdK.named
#print axioms rule_iff
#print axioms cl_term
#print axioms term_rule
#print axioms cl_seed
#print axioms seeds_named
#print axioms gap_silent
#print axioms canonC_spec
#print axioms canonC_iff
#print axioms cmpC_spec
#print axioms cmpC_iff
#print axioms cmpC_halts
#print axioms CNam.ordIso
#print axioms CNam.cmp_names
#print axioms CNam.ord_add
#print axioms CNam.ord_nsmul
#print axioms CNam.ord_mulW
#print axioms CNam.ord_sub
#print axioms CNam.kindC_spec
#print axioms CNam.ord_predC
#print axioms CNam.predC_of
#print axioms CNam.cmp_add_left
#print axioms CNam.sub_unique
#print axioms CNam.succ_iff
#print axioms CNam.limit_iff
#print axioms CNam.lt_mulW
#print axioms CNam.mulW_add
#print axioms tapeC_canon
#print axioms sumK_spec
#print axioms omegaK_spec
#print axioms subK_spec
#print axioms predK_spec
#print axioms kindK_spec
#print axioms sumK_assoc
#print axioms canonK_inflate
#print axioms canonK_pointer
#print axioms Wide.Bl.reads
#print axioms Wide.row_eps
#print axioms Wide.big_eps
#print axioms Wide.Tm.inj
#print axioms Wide.cmpT_spec
#print axioms Wide.ex_unique
#print axioms Wide.old_ex
#print axioms Wide.old_ranks
#print axioms Wide.not_closed
#print axioms Wide.many_new
#print axioms Wide.newI_mono
#print axioms Wide.letter_new
#print axioms Wide.low_new
#print axioms Wide.image_iff
#print axioms Wide.wide_blocks
#print axioms Wide.wide_ranks
#print axioms Wide.wT_ex
#print axioms Wide.canon_iff
#print axioms Wide.rank_lt
#print axioms Wide.wide_reading
#print axioms Wide.wide_pw
#print axioms Wide.wide_peel
#print axioms Wide.step_same
#print axioms Wide.top_unique
#print axioms Wide.amount_unique
#print axioms Wide.rdX_iff
#print axioms Wide.wideT_iff
#print axioms Wide.canX_iff
#print axioms Wide.canX_spec
#print axioms Wide.cmpX_lt
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms valid_iff
#print axioms copy_eq
#print axioms met_valid
#print axioms complete_eq
#print axioms completeAll_eq
#print axioms rule_eq
#print axioms call_eq
#print axioms plainRank_iff
#print axioms invalid_differs
end LogicUnity.CrossRepo.RoadCrossRoot.Plain
