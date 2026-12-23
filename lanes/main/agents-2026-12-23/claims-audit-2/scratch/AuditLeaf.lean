import LogicUnity.CrossRepo.RoadCrossRootLeafCount
import LogicUnity.CrossRepo.RoadCrossRootLeafNav
import LogicUnity.CrossRepo.RoadCrossRootLeafDigits
import LogicUnity.CrossRepo.RoadCrossRootLeafPath
import LogicUnity.CrossRepo.RoadCrossRootLeafTree
import LogicUnity.CrossRepo.RoadCrossRootLeafRun
import LogicUnity.CrossRepo.RoadCrossRootLeafEx
import LogicUnity.CrossRepo.RoadCrossRootLeafAsk
import LogicUnity.CrossRepo.RoadCrossRootLeafHalt
import LogicUnity.CrossRepo.RoadCrossRootLeafChain
import LogicUnity.CrossRepo.RoadCrossRootLeafLong
import LogicUnity.CrossRepo.RoadCrossRootLeafNamed
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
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
      if let .opaqueInfo o := c then
        for m in o.value.getUsedConstantsAsSet do
          unless seen.contains m do st := st.push m
  return (seen.size,ax)
run_cmd do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootLeafCount,`LogicUnity.CrossRepo.RoadCrossRootLeafNav,`LogicUnity.CrossRepo.RoadCrossRootLeafDigits,`LogicUnity.CrossRepo.RoadCrossRootLeafPath,`LogicUnity.CrossRepo.RoadCrossRootLeafTree,`LogicUnity.CrossRepo.RoadCrossRootLeafRun,`LogicUnity.CrossRepo.RoadCrossRootLeafEx,`LogicUnity.CrossRepo.RoadCrossRootLeafAsk,`LogicUnity.CrossRepo.RoadCrossRootLeafHalt,`LogicUnity.CrossRepo.RoadCrossRootLeafChain,`LogicUnity.CrossRepo.RoadCrossRootLeafLong,`LogicUnity.CrossRepo.RoadCrossRootLeafNamed,`LogicUnity.CrossRepo.RoadCrossRootLeafSame,`LogicUnity.CrossRepo.RoadCrossRootLeafIn,`LogicUnity.CrossRepo.RoadCrossRootLeafOut,`LogicUnity.CrossRepo.RoadCrossRootLeafCls,`LogicUnity.CrossRepo.RoadCrossRootLeafJoin,`LogicUnity.CrossRepo.RoadCrossRootLeafRest,`LogicUnity.CrossRepo.RoadCrossRootWalkRun,`LogicUnity.CrossRepo.RoadCrossRootWalkExec,`LogicUnity.CrossRepo.RoadCrossRootWalkHalt,`LogicUnity.CrossRepo.RoadCrossRootWalkNormal,`LogicUnity.CrossRepo.RoadCrossRootWalkNormalRun,`LogicUnity.CrossRepo.RoadCrossRootWalkLimitRun,`LogicUnity.CrossRepo.RoadCrossRootWalkNameRun,`LogicUnity.CrossRepo.RoadCrossRootWalkParseRun,`LogicUnity.CrossRepo.RoadCrossRootWalkNameQRun,`LogicUnity.CrossRepo.RoadCrossRootWalkAllRun,`LogicUnity.CrossRepo.RoadCrossRootDigitsRun,`LogicUnity.CrossRepo.RoadCrossRootComposeRRun]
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.validBound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tapeFuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowsFuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.budget
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeBase_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeD_budget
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
