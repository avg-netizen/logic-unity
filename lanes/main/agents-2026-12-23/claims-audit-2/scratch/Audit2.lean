import LogicUnity.CrossRepo.RoadCrossRootBasesBlock
import LogicUnity.CrossRepo.RoadCrossRootBasesName
import LogicUnity.CrossRepo.RoadCrossRootBasesShift
import LogicUnity.CrossRepo.RoadCrossRootBasesRun
import LogicUnity.CrossRepo.RoadCrossRootWqoSyn
import LogicUnity.CrossRepo.RoadCrossRootWqoMono
import LogicUnity.CrossRepo.RoadCrossRootWqoKruskal
import LogicUnity.CrossRepo.RoadCrossRootWqoOrder
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
import LogicUnity.CrossRepo.RoadCrossRootLeafCount
import LogicUnity.CrossRepo.RoadCrossRootLeafNav
import LogicUnity.CrossRepo.RoadCrossRootLeafDigits
import LogicUnity.CrossRepo.RoadCrossRootLeafPath
import LogicUnity.CrossRepo.RoadCrossRootLeafTree
import LogicUnity.CrossRepo.RoadCrossRootLeafRun
import LogicUnity.CrossRepo.RoadCrossRootLeafEx
import LogicUnity.CrossRepo.RoadCrossRootPureNorm
import LogicUnity.CrossRepo.RoadCrossRootPureTop
import LogicUnity.CrossRepo.RoadCrossRootPureLow
import LogicUnity.CrossRepo.RoadCrossRootPureWord
import LogicUnity.CrossRepo.RoadCrossRootPureTree
import LogicUnity.CrossRepo.RoadCrossRootPureRows
import LogicUnity.CrossRepo.RoadCrossRootPureHole
import LogicUnity.CrossRepo.RoadCrossRootPureNot
import LogicUnity.CrossRepo.RoadCrossRootPureEx
import LogicUnity.CrossRepo.RoadCrossRootUniqCut
import LogicUnity.CrossRepo.RoadCrossRootUniqMixed
import LogicUnity.CrossRepo.RoadCrossRootUniqTree
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootUniqRead
import LogicUnity.CrossRepo.RoadCrossRootUniqOut
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootWqoForce
import LogicUnity.CrossRepo.RoadCrossRootWqoPick
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx
import LogicUnity.CrossRepo.RoadCrossRootLeafAsk
import LogicUnity.CrossRepo.RoadCrossRootLeafHalt
import LogicUnity.CrossRepo.RoadCrossRootLeafChain
import LogicUnity.CrossRepo.RoadCrossRootLeafLong
import LogicUnity.CrossRepo.RoadCrossRootLeafNamed
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootUniqFlat
import LogicUnity.CrossRepo.RoadCrossRootUniqPat
import LogicUnity.CrossRepo.RoadCrossRootUniqLit
import LogicUnity.CrossRepo.RoadCrossRootUniqStay
import LogicUnity.CrossRepo.RoadCrossRootBasesNext
import LogicUnity.CrossRepo.RoadCrossRootBasesStep
import LogicUnity.CrossRepo.RoadCrossRootBasesExt
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
import LogicUnity.CrossRepo.RoadCrossRootPureRed
import LogicUnity.CrossRepo.RoadCrossRootPureTape
import LogicUnity.CrossRepo.RoadCrossRootPureMin
import LogicUnity.CrossRepo.RoadCrossRootPureIff
import LogicUnity.CrossRepo.RoadCrossRootPureFam
import LogicUnity.CrossRepo.RoadCrossRootPureAll
import LogicUnity.CrossRepo.RoadCrossRootWqoMark
import LogicUnity.CrossRepo.RoadCrossRootWqoCore
import LogicUnity.CrossRepo.RoadCrossRootWqoRead
import LogicUnity.CrossRepo.RoadCrossRootWqoForm
import LogicUnity.CrossRepo.RoadCrossRootWqoReadEx
import LogicUnity.CrossRepo.RoadCrossRootWqoCanon
import LogicUnity.CrossRepo.RoadCrossRootBasesTerm
import LogicUnity.CrossRepo.RoadCrossRootBasesArith
import LogicUnity.CrossRepo.RoadCrossRootBasesPower
import LogicUnity.CrossRepo.RoadCrossRootBasesTable
import LogicUnity.CrossRepo.RoadCrossRootBasesTimes
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun
import LogicUnity.CrossRepo.RoadCrossRootLeafIn
import LogicUnity.CrossRepo.RoadCrossRootLeafOut
import LogicUnity.CrossRepo.RoadCrossRootLeafCls
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootWalkRun
import LogicUnity.CrossRepo.RoadCrossRootWalkExec
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkNormal
import LogicUnity.CrossRepo.RoadCrossRootWalkNormalRun
import LogicUnity.CrossRepo.RoadCrossRootWalkLimitRun
import LogicUnity.CrossRepo.RoadCrossRootWalkNameRun
import LogicUnity.CrossRepo.RoadCrossRootWalkParseRun
import LogicUnity.CrossRepo.RoadCrossRootWalkNameQRun
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
import LogicUnity.CrossRepo.RoadCrossRootDigitsRun
import LogicUnity.CrossRepo.RoadCrossRootComposeRRun
open Lean
/-- Visit every constant reachable from the stack once; return the visited axioms. -/
partial def visitAll (env : Environment) (stack : Array Name) : Nat × Array Name := Id.run do
  let mut st := stack
  let mut seen : NameHashSet := {}
  let mut ax : Array Name := #[]
  while st.size > 0 do
    let n := st.back!
    st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.push (`MISSING ++ n)
    | some c =>
      if c matches .axiomInfo _ then ax := ax.push n
      for m in c.getUsedConstantsAsSet do
        unless seen.contains m do st := st.push m
  return (seen.size,ax)
run_cmd do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootBasesBlock,`LogicUnity.CrossRepo.RoadCrossRootBasesName,`LogicUnity.CrossRepo.RoadCrossRootBasesShift,`LogicUnity.CrossRepo.RoadCrossRootBasesRun,`LogicUnity.CrossRepo.RoadCrossRootWqoSyn,`LogicUnity.CrossRepo.RoadCrossRootWqoMono,`LogicUnity.CrossRepo.RoadCrossRootWqoKruskal,`LogicUnity.CrossRepo.RoadCrossRootWqoOrder,`LogicUnity.CrossRepo.RoadCrossRootWqoEx,`LogicUnity.CrossRepo.RoadCrossRootLeafCount,`LogicUnity.CrossRepo.RoadCrossRootLeafNav,`LogicUnity.CrossRepo.RoadCrossRootLeafDigits,`LogicUnity.CrossRepo.RoadCrossRootLeafPath,`LogicUnity.CrossRepo.RoadCrossRootLeafTree,`LogicUnity.CrossRepo.RoadCrossRootLeafRun,`LogicUnity.CrossRepo.RoadCrossRootLeafEx,`LogicUnity.CrossRepo.RoadCrossRootPureNorm,`LogicUnity.CrossRepo.RoadCrossRootPureTop,`LogicUnity.CrossRepo.RoadCrossRootPureLow,`LogicUnity.CrossRepo.RoadCrossRootPureWord,`LogicUnity.CrossRepo.RoadCrossRootPureTree,`LogicUnity.CrossRepo.RoadCrossRootPureRows,`LogicUnity.CrossRepo.RoadCrossRootPureHole,`LogicUnity.CrossRepo.RoadCrossRootPureNot,`LogicUnity.CrossRepo.RoadCrossRootPureEx,`LogicUnity.CrossRepo.RoadCrossRootUniqCut,`LogicUnity.CrossRepo.RoadCrossRootUniqMixed,`LogicUnity.CrossRepo.RoadCrossRootUniqTree,`LogicUnity.CrossRepo.RoadCrossRootUniqImage,`LogicUnity.CrossRepo.RoadCrossRootUniqRead,`LogicUnity.CrossRepo.RoadCrossRootUniqOut,`LogicUnity.CrossRepo.RoadCrossRootWqoTape,`LogicUnity.CrossRepo.RoadCrossRootWqoForce,`LogicUnity.CrossRepo.RoadCrossRootWqoPick,`LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx,`LogicUnity.CrossRepo.RoadCrossRootLeafAsk,`LogicUnity.CrossRepo.RoadCrossRootLeafHalt,`LogicUnity.CrossRepo.RoadCrossRootLeafChain,`LogicUnity.CrossRepo.RoadCrossRootLeafLong,`LogicUnity.CrossRepo.RoadCrossRootLeafNamed,`LogicUnity.CrossRepo.RoadCrossRootUniqTotal,`LogicUnity.CrossRepo.RoadCrossRootUniqFlat,`LogicUnity.CrossRepo.RoadCrossRootUniqPat,`LogicUnity.CrossRepo.RoadCrossRootUniqLit,`LogicUnity.CrossRepo.RoadCrossRootUniqStay,`LogicUnity.CrossRepo.RoadCrossRootBasesNext,`LogicUnity.CrossRepo.RoadCrossRootBasesStep,`LogicUnity.CrossRepo.RoadCrossRootBasesExt,`LogicUnity.CrossRepo.RoadCrossRootBasesZeta,`LogicUnity.CrossRepo.RoadCrossRootLeafSame,`LogicUnity.CrossRepo.RoadCrossRootPureRed,`LogicUnity.CrossRepo.RoadCrossRootPureTape,`LogicUnity.CrossRepo.RoadCrossRootPureMin,`LogicUnity.CrossRepo.RoadCrossRootPureIff,`LogicUnity.CrossRepo.RoadCrossRootPureFam,`LogicUnity.CrossRepo.RoadCrossRootPureAll,`LogicUnity.CrossRepo.RoadCrossRootWqoMark,`LogicUnity.CrossRepo.RoadCrossRootWqoCore,`LogicUnity.CrossRepo.RoadCrossRootWqoRead,`LogicUnity.CrossRepo.RoadCrossRootWqoForm,`LogicUnity.CrossRepo.RoadCrossRootWqoReadEx,`LogicUnity.CrossRepo.RoadCrossRootWqoCanon,`LogicUnity.CrossRepo.RoadCrossRootBasesTerm,`LogicUnity.CrossRepo.RoadCrossRootBasesArith,`LogicUnity.CrossRepo.RoadCrossRootBasesPower,`LogicUnity.CrossRepo.RoadCrossRootBasesTable,`LogicUnity.CrossRepo.RoadCrossRootBasesTimes,`LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun,`LogicUnity.CrossRepo.RoadCrossRootLeafIn,`LogicUnity.CrossRepo.RoadCrossRootLeafOut,`LogicUnity.CrossRepo.RoadCrossRootLeafCls,`LogicUnity.CrossRepo.RoadCrossRootLeafJoin,`LogicUnity.CrossRepo.RoadCrossRootLeafRest,`LogicUnity.CrossRepo.RoadCrossRootWalkRun,`LogicUnity.CrossRepo.RoadCrossRootWalkExec,`LogicUnity.CrossRepo.RoadCrossRootWalkHalt,`LogicUnity.CrossRepo.RoadCrossRootWalkNormal,`LogicUnity.CrossRepo.RoadCrossRootWalkNormalRun,`LogicUnity.CrossRepo.RoadCrossRootWalkLimitRun,`LogicUnity.CrossRepo.RoadCrossRootWalkNameRun,`LogicUnity.CrossRepo.RoadCrossRootWalkParseRun,`LogicUnity.CrossRepo.RoadCrossRootWalkNameQRun,`LogicUnity.CrossRepo.RoadCrossRootWalkAllRun,`LogicUnity.CrossRepo.RoadCrossRootDigitsRun,`LogicUnity.CrossRepo.RoadCrossRootComposeRRun]
  let mut total := 0
  let mut all : Array Name := #[]
  for m in mods do
    match env.getModuleIdx? m with
    | none => logInfo m!"NO MODULE {m}"
    | some i =>
      let cs := env.header.moduleData[i.toNat]!.constNames
      let own := cs.filter fun c => match env.find? c with | some (.axiomInfo _) => true | _ => false
      if own.size > 0 then logInfo m!"AXIOM DECLARED in {m}: {own}"
      total := total+cs.size
      all := all ++ cs
  let (k,ax) := visitAll env all
  logInfo m!"modules {mods.length}, declarations {total}, constants reached {k}, axioms reached {ax}"
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeAt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Blk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Supported
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameB_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.compositeAt_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeAt.mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeAt.ranked
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.denotes_lifted
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameLifted_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameLowered_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.composite_lifted
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.eps_height
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.height_stage
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.height_deriv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.composite_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.deriv_beyond
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sp.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.inS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.inW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tmLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.oLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_refl
#print axioms Tr.le_trans
#print axioms Tr.le_wqo
#print axioms Wd.le_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_refl
#print axioms Wd.le_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_rank
#print axioms Tr.le_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.le_act
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.good_pair
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TapeLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TapeLe.rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.PEmb
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plain_refused
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.not_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.validBound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tapeFuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowsFuel
#print axioms budget
#print axioms treeBase_iff
#print axioms treeD_budget
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decTreeBase
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeT_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpT_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.linear
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.over_child
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.omega_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_cut_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mix_lt_let
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.smallG_enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafG_enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Pure
#print axioms Tr.Fit
#print axioms Wd.Fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Soft
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Soft
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.not_redundant
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hole_last_word
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.redundant_fit
#print axioms redundant_ptr
#print axioms amount_not_fine
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.amount_plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.holeT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.holeT_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.holeT_not_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.inc_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.inc_up
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.soft_amount
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.key_tri
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.word_ref
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.San
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lowA
#print axioms canonG_outside
#print axioms attained_iff
#print axioms class_ranks
#print axioms succ_out
#print axioms empty_out
#print axioms outer_out
#print axioms canonW
#print axioms canonT
#print axioms canonW_sound
#print axioms canonW_settles
#print axioms canonW_iff
#print axioms canonW_idem
#print axioms treeW
#print axioms tapeW
#print axioms Att
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.HeldS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.her
#print axioms outerE
#print axioms emptyE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_trees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_equiv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_antisymm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covT_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowsLe
#print axioms own
#print axioms pickTr
#print axioms pickTr_iff
#print axioms pickTr_spec
#print axioms own_refl_iff
#print axioms own_trans
#print axioms own_wqo
#print axioms own_rank
#print axioms own_tapes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.split_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.only_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sum_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.grow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_not_trees
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_not_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.trees_not_cov
#print axioms le_marks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Ends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_ordL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.toL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decRanked
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decAll
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.treeL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.M_length_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.growL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uch
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uch_length
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uch_ends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.chain_images
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.uniform_moves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdL.chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.t4_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.moves_three
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.moves_four
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.n4_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_canonW
#print axioms tapeD_in
#print axioms Fr
#print axioms canonG_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD_lc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeW_long
#print axioms tapeD_pt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.word_flat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.flat_lo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextOf_window
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nextR_covers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.next_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.fullTab_exists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.TableOk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.firstTab
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_band
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.stdTab_double
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Band
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Band.next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Feeds
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.pair_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.RulesOk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameN_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.step_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.own_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.derived_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.eps_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dBase_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaWalk_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.coreStep_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_absorbs
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_ne
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaStep_miss
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.products_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordL_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expo_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decAssembled
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decRankedZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpZL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpZL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_classZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Built
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Built
#print axioms enough_iff
#print axioms red_tree
#print axioms red_inc
#print axioms hi_not_redundant
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi_each
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi_numbers
#print axioms nst_hi
#print axioms pure_iff_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.fit_of_pure
#print axioms fit_not_necessary
#print axioms holeH_rows
#print axioms holeH
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mkT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ovT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.puT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi1T
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.famT
#print axioms longT
#print axioms cutT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.nf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.tags_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.marks_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.reading
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.step_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.steps_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.wd
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Ext
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tree_reading
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_form
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stub_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.marker_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stub_apart
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_ovov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_inn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_mk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_cls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.twin_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.product_assoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw.canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon_rw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.catN_assoc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.ovN_ovN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.mkN_mkN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.den_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.reading_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.AtomsOk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Cl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_op
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.expR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_only
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.opR_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.expR_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_all_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.atomTab
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.atomTab_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Opens
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.cl_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkP
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeP
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameP_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.products_settle
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.BlkN.cl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zeta_times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_old
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaPow_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.zetaMul_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.mulT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.opowT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.pTape_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te.pTape_place
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_not_ordZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mixed_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.TreeIn.ordZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pure_clear
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.MRow.tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.MixIn.tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.path_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.RowOn.gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.goodBase_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covered_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.lead
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.zr_lt_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.GapT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.toK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpK_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameOf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdK.low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decCls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.wideZ_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.RestK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpR_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_rest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_path
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ChainIn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ReadIn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.WideK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.twin_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.moveSeed_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_forced
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter2_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.executed_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navD_decides
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.raise_not_root_zero
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.mixed_pair
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_cap2
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_cap3
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_sx
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_five
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_six
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_raise
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.across_kinds
