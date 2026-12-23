import LogicUnity.CrossRepo.RoadCrossRootBasesBlock
import LogicUnity.CrossRepo.RoadCrossRootBasesName
import LogicUnity.CrossRepo.RoadCrossRootBasesShift
import LogicUnity.CrossRepo.RoadCrossRootBasesRun
import LogicUnity.CrossRepo.RoadCrossRootBasesNext
import LogicUnity.CrossRepo.RoadCrossRootBasesStep
import LogicUnity.CrossRepo.RoadCrossRootBasesExt
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta
import LogicUnity.CrossRepo.RoadCrossRootBasesTerm
import LogicUnity.CrossRepo.RoadCrossRootBasesArith
import LogicUnity.CrossRepo.RoadCrossRootBasesPower
import LogicUnity.CrossRepo.RoadCrossRootBasesTable
import LogicUnity.CrossRepo.RoadCrossRootBasesTimes
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun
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
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootBasesBlock,`LogicUnity.CrossRepo.RoadCrossRootBasesName,`LogicUnity.CrossRepo.RoadCrossRootBasesShift,`LogicUnity.CrossRepo.RoadCrossRootBasesRun,`LogicUnity.CrossRepo.RoadCrossRootBasesNext,`LogicUnity.CrossRepo.RoadCrossRootBasesStep,`LogicUnity.CrossRepo.RoadCrossRootBasesExt,`LogicUnity.CrossRepo.RoadCrossRootBasesZeta,`LogicUnity.CrossRepo.RoadCrossRootBasesTerm,`LogicUnity.CrossRepo.RoadCrossRootBasesArith,`LogicUnity.CrossRepo.RoadCrossRootBasesPower,`LogicUnity.CrossRepo.RoadCrossRootBasesTable,`LogicUnity.CrossRepo.RoadCrossRootBasesTimes,`LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun]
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
