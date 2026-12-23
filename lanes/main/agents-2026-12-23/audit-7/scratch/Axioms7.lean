import LogicUnity.CrossRepo.RoadCrossRootOpsPart
import LogicUnity.CrossRepo.RoadCrossRootOpsNsum
import LogicUnity.CrossRepo.RoadCrossRootOpsQuot
import LogicUnity.CrossRepo.RoadCrossRootOpsPartTape
import LogicUnity.CrossRepo.RoadCrossRootOpsFund
import LogicUnity.CrossRepo.RoadCrossRootOpsFundSum
import LogicUnity.CrossRepo.RoadCrossRootOpsHardy
import LogicUnity.CrossRepo.RoadCrossRootOpsFundEx
import LogicUnity.CrossRepo.RoadCrossRootOpsSys
import LogicUnity.CrossRepo.RoadCrossRootOpsRun
import LogicUnity.CrossRepo.RoadCrossRootOpsConeRun
import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
import LogicUnity.CrossRepo.RoadCrossRootWqoXar
import LogicUnity.CrossRepo.RoadCrossRootWqoXcls
import LogicUnity.CrossRepo.RoadCrossRootWqoXops
import LogicUnity.CrossRepo.RoadCrossRootWqoXleast
import LogicUnity.CrossRepo.RoadCrossRootWqoXlow
import LogicUnity.CrossRepo.RoadCrossRootWqoXfast
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
import LogicUnity.CrossRepo.RoadCrossRootWqoYprog
import LogicUnity.CrossRepo.RoadCrossRootWqoYwrd
import LogicUnity.CrossRepo.RoadCrossRootWqoYcmp
import LogicUnity.CrossRepo.RoadCrossRootWqoYblk
import LogicUnity.CrossRepo.RoadCrossRootWqoYrun
import LogicUnity.CrossRepo.RoadCrossRootWqoYall
import LogicUnity.CrossRepo.RoadCrossRootUniqBack
import LogicUnity.CrossRepo.RoadCrossRootPlainOps
import LogicUnity.CrossRepo.RoadCrossRootPlainNames
import LogicUnity.CrossRepo.RoadCrossRootPlainLevels
import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks
import LogicUnity.CrossRepo.RoadCrossRootPlainTrees
import LogicUnity.CrossRepo.RoadCrossRootPlainLeaves
import LogicUnity.CrossRepo.RoadCrossRootPlainRead
import LogicUnity.CrossRepo.RoadCrossRootPlainClasses
import LogicUnity.CrossRepo.RoadCrossRootPlainAnswers
import LogicUnity.CrossRepo.RoadCrossRootPlainWritten
/-! Seventh audit: axioms of every declaration in the audited modules, then of the main theorems. -/
open Lean Elab Command
def mods : List String := ["OpsPart","OpsNsum","OpsQuot","OpsPartTape","OpsFund","OpsFundSum","OpsHardy","OpsFundEx","OpsSys","OpsRun","OpsConeRun","OpsRunName","WqoXar","WqoXcls","WqoXops","WqoXleast","WqoXlow","WqoXfast","WqoXout","WqoYprog","WqoYwrd","WqoYcmp","WqoYblk","WqoYrun","WqoYall","UniqBack","PlainOps","PlainNames","PlainLevels","PlainBlocks","PlainTrees","PlainLeaves","PlainRead","PlainClasses","PlainAnswers","PlainWritten"]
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
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
#print axioms indec_iff
#print axioms parts_unique
#print axioms lt_cnt
#print axioms cnt_nsum
#print axioms nsum_le_iff
#print axioms ord_nsum
#print axioms hsum_lt
#print axioms indec_small
#print axioms ord_wmul
#print axioms ord_lmulN
#print axioms ord_divW
#print axioms ord_divN
#print axioms divW_unique
#print axioms divN_unique
#print axioms divN_finite
#print axioms fs_strict
#print axioms fs_lt
#print axioms fs_lub
#print axioms fs_sup
#print axioms fs_any
#print axioms bachmann
#print axioms fs_add
#print axioms fs_add_all
#print axioms fs_mulW
#print axioms fs_mulW_iff
#print axioms fs_add_fails
#print axioms fs_mulW_fails
#print axioms down_all
#print axioms hardy_strict
#print axioms hardy_lt
#print axioms hardy_add
#print axioms hardy_add_all
#print axioms hardy_nsmul
#print axioms hardy_mulW
#print axioms hardy_powW
#print axioms fast_strict
#print axioms fast_lt
#print axioms fast_le_hardy
#print axioms fs_omW
#print axioms coneSeq_fs
#print axioms hardy_hO
#print axioms fast_fO
#print axioms seqT_fs
#print axioms run_name
#print axioms run_name_between
#print axioms steps_name
#print axioms fastT_name
#print axioms run_tapeC
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms partsK_spec
#print axioms partsK_unique
#print axioms nsumK_spec
#print axioms nsumK_comm
#print axioms nsumK_assoc
#print axioms nsumK_cancel
#print axioms divWK_spec
#print axioms divWK_unique
#print axioms divNK_spec
#print axioms divNK_unique
#print axioms cone_total
#print axioms limit_unique
#print axioms tie_ends
#print axioms bach_tape
#print axioms two_seqs
#print axioms hO_strict
#print axioms hO_lt
#print axioms fO_strict
#print axioms fO_lt
#print axioms hO_bounds
#print axioms run_ends
#print axioms run_base
#print axioms run_full
#print axioms run_sum
#print axioms run_pointer
#print axioms small_ranks
#print axioms run_tapWW
#print axioms run_tapW2
#print axioms steps_small
#print axioms cone_system
#print axioms seqT_same
#print axioms run_hardy
#print axioms run_between
#print axioms run_low
#print axioms run_strict
#print axioms run_prefix
#print axioms run_lt
#print axioms fastT_eq
#print axioms fastT_strict
#print axioms fastT_lt
#print axioms full_not_rank
#print axioms run_ww
#print axioms bo_ranks
#print axioms bo_system
#print axioms bo_runs
#print axioms bo_steps
#print axioms copies_joint
#print axioms class_floor
#print axioms digit_joint
#print axioms eps_joint
#print axioms seed_joint
#print axioms joint_gap
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
#print axioms ordP_ordW
#print axioms decOrdW
#print axioms ordW_ends
#print axioms valW_sound
#print axioms OrdW.found
#print axioms termW_spec
#print axioms termW_all
#print axioms att_back
#print axioms ordW_ranks
#print axioms att_iff
#print axioms rankW_block
#print axioms rankW_eps
#print axioms RankW.add
#print axioms RankW.mul
#print axioms RankW.pow
#print axioms cmpW_spec
#print axioms canonW_iff
#print axioms canonW_idem
#print axioms canonW_old
#print axioms readW_iff
#print axioms readW_eq
#print axioms addW_spec
#print axioms timW_spec
#print axioms powW_spec
#print axioms opsW_canon
#print axioms pri_iff
#print axioms rankW_least
#print axioms not_eps_closed
#print axioms rankW_height
#print axioms rankW_ordK
#print axioms leafCF_eq
#print axioms leaf_out
#print axioms stubP_out
#print axioms wideP_out
#print axioms selfT_outW
#print axioms ordW_ordC
#print axioms rank_chain
#print axioms rdF_iff
#print axioms rdF_eq
#print axioms wideT_rdF
#print axioms decWF
#print axioms termWF_eq
#print axioms canonWF_eq
#print axioms cmpWF_eq
#print axioms addWF_eq
#print axioms timWF_eq
#print axioms powWF_eq
#print axioms readWF_eq
#print axioms valW_in
#print axioms runW_sound
#print axioms runW_found
#print axioms runW_iff
#print axioms blkA_iff
#print axioms OrdC.toA
#print axioms OrdW.toA
#print axioms decOrdA
#print axioms ordA_ranks
#print axioms ordA_closed
#print axioms newA_spec
#print axioms cmpJ_spec
#print axioms cmpJ_iff
#print axioms wdB_snd
#print axioms wdB_cmp
#print axioms blB_snd
#print axioms blB_cmp
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms stable_iff
#print axioms stable_self
#print axioms isolated_iff
#print axioms sum_rank
#print axioms pointer_rank
#print axioms T_eq
#print axioms reached_iff
#print axioms names_eq
#print axioms H_lub
#print axioms names_iff
#print axioms sec_levels
#print axioms levels_unique
#print axioms stages_exist
#print axioms stages_eq
#print axioms T_first
#print axioms assembled_iff
#print axioms joint_iff
#print axioms joint_answer
#print axioms joint_right
#print axioms step_ins
#print axioms other_none
#print axioms other_eps
#print axioms other_ins
#print axioms amount_cap
#print axioms amount_inn
#print axioms amount_ptr
#print axioms amount_ovr
#print axioms amount_nst
#print axioms amount_hi
#print axioms amount_mk
#print axioms rows_hi
#print axioms rows_mk
#print axioms row_isSome
#print axioms row_rank
#print axioms class_answer
#print axioms leaf_iff
#print axioms small_iff
#print axioms written_iff
#print axioms computed_iff
#print axioms computed_rank
#print axioms leaves_iff
#print axioms further_iff
#print axioms blocksP_iff
#print axioms blocksC_iff
#print axioms classP_iff
#print axioms classK_iff
#print axioms classC_iff
#print axioms class_order
#print axioms classP_search
#print axioms classK_search
#print axioms classC_search
#print axioms classP_answer
#print axioms classP_right
#print axioms classP_compare
#print axioms classK_answer
#print axioms classK_right
#print axioms classK_compare
#print axioms classC_rank
#print axioms named_spec
#print axioms classC_compare_iff
#print axioms classC_compare
#print axioms adds_iff
#print axioms Adds.unique
#print axioms adds_closed
#print axioms adds_first
#print axioms adds_example
#print axioms written_rank
#print axioms wrank_iff
end LogicUnity.CrossRepo.RoadCrossRoot.Plain
