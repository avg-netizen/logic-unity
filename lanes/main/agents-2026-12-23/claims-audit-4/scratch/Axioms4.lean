import LogicUnity.CrossRepo.RoadCrossRootUniqNear
import LogicUnity.CrossRepo.RoadCrossRootUniqHalf
import LogicUnity.CrossRepo.RoadCrossRootOpsTerm
import LogicUnity.CrossRepo.RoadCrossRootOpsTape
import LogicUnity.CrossRepo.RoadCrossRootOpsCanon
import LogicUnity.CrossRepo.RoadCrossRootOpsArith
import LogicUnity.CrossRepo.RoadCrossRootOpsEx
import LogicUnity.CrossRepo.RoadCrossRootWqoMkw
import LogicUnity.CrossRepo.RoadCrossRootWqoAsk
import LogicUnity.CrossRepo.RoadCrossRootWqoMkt
import LogicUnity.CrossRepo.RoadCrossRootFastExpo
import LogicUnity.CrossRepo.RoadCrossRootFastLeafs
import LogicUnity.CrossRepo.RoadCrossRootFastAll
import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootToolMain
import LogicUnity.CrossRepo.RoadCrossRootUniqMix
import LogicUnity.CrossRepo.RoadCrossRootFastUse
import LogicUnity.CrossRepo.RoadCrossRootWqoClass
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootUniqForm
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootLeafOut
import LogicUnity.CrossRepo.RoadCrossRootFastRead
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
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootUniqNear,`LogicUnity.CrossRepo.RoadCrossRootUniqHalf,`LogicUnity.CrossRepo.RoadCrossRootOpsTerm,`LogicUnity.CrossRepo.RoadCrossRootOpsTape,`LogicUnity.CrossRepo.RoadCrossRootOpsCanon,`LogicUnity.CrossRepo.RoadCrossRootOpsArith,`LogicUnity.CrossRepo.RoadCrossRootOpsEx,`LogicUnity.CrossRepo.RoadCrossRootWqoMkw,`LogicUnity.CrossRepo.RoadCrossRootWqoAsk,`LogicUnity.CrossRepo.RoadCrossRootWqoMkt,`LogicUnity.CrossRepo.RoadCrossRootFastExpo,`LogicUnity.CrossRepo.RoadCrossRootFastLeafs,`LogicUnity.CrossRepo.RoadCrossRootFastAll,`LogicUnity.CrossRepo.RoadCrossRootMain,`LogicUnity.CrossRepo.RoadCrossRootTool,`LogicUnity.CrossRepo.RoadCrossRootToolMain,`LogicUnity.CrossRepo.RoadCrossRootUniqMix,`LogicUnity.CrossRepo.RoadCrossRootFastUse,`LogicUnity.CrossRepo.RoadCrossRootWqoClass,`LogicUnity.CrossRepo.RoadCrossRootUniqSrc,`LogicUnity.CrossRepo.RoadCrossRootUniqForm,`LogicUnity.CrossRepo.RoadCrossRootWqoTape,`LogicUnity.CrossRepo.RoadCrossRootLeafOut,`LogicUnity.CrossRepo.RoadCrossRootFastRead]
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.place_len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.place_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.place_other
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cone_floor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.family_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.family_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.again_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.half_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.half_nat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_unbounded
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_shorter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.short_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Ix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.vl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nz
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.toTe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.toTe_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Dig
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dig_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.InZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.inz_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordZ_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ot_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.attB_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.inzB_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.termZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonZ_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonE_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeO
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeO_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeO_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeO_inj
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.RankIn
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plusZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plusZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.plusZ_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mulZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mulZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.powZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.powZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ops_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mul_rank_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mul_rank_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mul_rank_fin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pow_rank_big
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pow_rank_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.square_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.four_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.power_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.square_leaves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ownB
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ownB_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ownB_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ownB_tapes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tabOf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.bldW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.amW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl_readD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeR_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeR_isSome
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.asks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.asks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lev_congr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.asks_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.asks_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeOf_cnt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.cnt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sp.cnt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.cnt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lfM0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.smM0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD'
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD'_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.totalE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.totalE_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoT_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoT_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expo_fuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pathF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pathF_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pathF_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dloop_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafE_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.blockE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.blockE_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expoP_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.famF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rootG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.endF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.digF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.runE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_decided
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.shortest_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.shortest_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.shortest_in_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.reader_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.reader_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.cover_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.finer_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.finer_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.words_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.trees_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.trees_share_form
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.markers_forced
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.amount_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.normal_form_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.constructors_needed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_search_ends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_search_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_search_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_in_ordK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordK_search_ends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordK_search_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordK_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordK_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameB_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameB_answers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameN_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameN_answers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameP_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameP_answers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.nameP_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.omega_power_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.composite_has_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Reader
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.fastD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.fastD_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.reader
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.leafR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.leafR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.askR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.askR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.lowR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.lowR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.gapR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.gapR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.leafKR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.leafKR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.gapNR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.gapNR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.clauseT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.clauseT_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Look
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.note_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.base_ge
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.drop_stem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.in_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_invalid
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inK_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inK_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.inK_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.name_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Look.term
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Found
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Found.ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_gt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.same_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.same_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Found.ordK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Named.sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.names_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.names_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.names_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.names_gt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.covD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Request
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Reply
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.answer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Look.Means
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Reply.Means
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.answer_means
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.forced
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.readNat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.parse
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.showTape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.sumS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.par
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.powS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.noteS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.cnfS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.descS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.nameS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.ask
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.Opts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.say
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.Known
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.Known.term?
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.late
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.larger
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.theName
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.covering
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.two
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.usage
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.load
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.batch
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli.main
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ScrLow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpFast
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpFast_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_shortest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_some
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clQ_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD_calls
