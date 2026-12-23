import LogicUnity.CrossRepo.RoadCrossRootWqoCore
import LogicUnity.CrossRepo.RoadCrossRootWqoCanon
import LogicUnity.CrossRepo.RoadCrossRootWqoFac
import LogicUnity.CrossRepo.RoadCrossRootWqoStep
import LogicUnity.CrossRepo.RoadCrossRootWqoParse
import LogicUnity.CrossRepo.RoadCrossRootWqoNormal
import LogicUnity.CrossRepo.RoadCrossRootWqoFine
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootUniqCost
import LogicUnity.CrossRepo.RoadCrossRootUniqLower
import LogicUnity.CrossRepo.RoadCrossRootUniqLow
import LogicUnity.CrossRepo.RoadCrossRootUniqShort
import LogicUnity.CrossRepo.RoadCrossRootUniqForm
import LogicUnity.CrossRepo.RoadCrossRootUniqWay
import LogicUnity.CrossRepo.RoadCrossRootUniqLean
import LogicUnity.CrossRepo.RoadCrossRootUniqExpo
import LogicUnity.CrossRepo.RoadCrossRootUniqMix
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootFastTab
import LogicUnity.CrossRepo.RoadCrossRootFastProg
import LogicUnity.CrossRepo.RoadCrossRootFastStep
import LogicUnity.CrossRepo.RoadCrossRootFastPure
import LogicUnity.CrossRepo.RoadCrossRootFastWord
import LogicUnity.CrossRepo.RoadCrossRootFastRun
import LogicUnity.CrossRepo.RoadCrossRootFastForm
import LogicUnity.CrossRepo.RoadCrossRootFastCut
import LogicUnity.CrossRepo.RoadCrossRootFastWd
import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootFastUse
import LogicUnity.CrossRepo.RoadCrossRootWqoAmt
import LogicUnity.CrossRepo.RoadCrossRootWqoLet
import LogicUnity.CrossRepo.RoadCrossRootWqoSound
import LogicUnity.CrossRepo.RoadCrossRootWqoSnd
import LogicUnity.CrossRepo.RoadCrossRootWqoTop
import LogicUnity.CrossRepo.RoadCrossRootWqoComp
import LogicUnity.CrossRepo.RoadCrossRootWqoFind
import LogicUnity.CrossRepo.RoadCrossRootWqoAns
import LogicUnity.CrossRepo.RoadCrossRootWqoCls
import LogicUnity.CrossRepo.RoadCrossRootWqoClass
import LogicUnity.CrossRepo.RoadCrossRootWqoClassEx
import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootLeafOut
import LogicUnity.CrossRepo.RoadCrossRootLeafAsk
import LogicUnity.CrossRepo.RoadCrossRootTreeOrd
import LogicUnity.CrossRepo.RoadCrossRootTreeJoint
import LogicUnity.CrossRepo.RoadCrossRootWqoTape
import LogicUnity.CrossRepo.RoadCrossRootComposeRCompare
import LogicUnity.CrossRepo.RoadCrossRootGenDesc
import LogicUnity.CrossRepo.RoadCrossRootGenOrd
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
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootWqoCore,`LogicUnity.CrossRepo.RoadCrossRootWqoCanon,`LogicUnity.CrossRepo.RoadCrossRootWqoFac,`LogicUnity.CrossRepo.RoadCrossRootWqoStep,`LogicUnity.CrossRepo.RoadCrossRootWqoParse,`LogicUnity.CrossRepo.RoadCrossRootWqoNormal,`LogicUnity.CrossRepo.RoadCrossRootWqoFine,`LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx,`LogicUnity.CrossRepo.RoadCrossRootUniqCost,`LogicUnity.CrossRepo.RoadCrossRootUniqLower,`LogicUnity.CrossRepo.RoadCrossRootUniqLow,`LogicUnity.CrossRepo.RoadCrossRootUniqShort,`LogicUnity.CrossRepo.RoadCrossRootUniqForm,`LogicUnity.CrossRepo.RoadCrossRootUniqWay,`LogicUnity.CrossRepo.RoadCrossRootUniqLean,`LogicUnity.CrossRepo.RoadCrossRootUniqExpo,`LogicUnity.CrossRepo.RoadCrossRootUniqMix,`LogicUnity.CrossRepo.RoadCrossRootUniqSrc,`LogicUnity.CrossRepo.RoadCrossRootFastTab,`LogicUnity.CrossRepo.RoadCrossRootFastProg,`LogicUnity.CrossRepo.RoadCrossRootFastStep,`LogicUnity.CrossRepo.RoadCrossRootFastPure,`LogicUnity.CrossRepo.RoadCrossRootFastWord,`LogicUnity.CrossRepo.RoadCrossRootFastRun,`LogicUnity.CrossRepo.RoadCrossRootFastForm,`LogicUnity.CrossRepo.RoadCrossRootFastCut,`LogicUnity.CrossRepo.RoadCrossRootFastWd,`LogicUnity.CrossRepo.RoadCrossRootFastRead,`LogicUnity.CrossRepo.RoadCrossRootFastUse,`LogicUnity.CrossRepo.RoadCrossRootWqoAmt,`LogicUnity.CrossRepo.RoadCrossRootWqoLet,`LogicUnity.CrossRepo.RoadCrossRootWqoSound,`LogicUnity.CrossRepo.RoadCrossRootWqoSnd,`LogicUnity.CrossRepo.RoadCrossRootWqoTop,`LogicUnity.CrossRepo.RoadCrossRootWqoComp,`LogicUnity.CrossRepo.RoadCrossRootWqoFind,`LogicUnity.CrossRepo.RoadCrossRootWqoAns,`LogicUnity.CrossRepo.RoadCrossRootWqoCls,`LogicUnity.CrossRepo.RoadCrossRootWqoClass,`LogicUnity.CrossRepo.RoadCrossRootWqoClassEx,`LogicUnity.CrossRepo.RoadCrossRootMain,`LogicUnity.CrossRepo.RoadCrossRootTool,`LogicUnity.CrossRepo.RoadCrossRootLeafSame,`LogicUnity.CrossRepo.RoadCrossRootLeafJoin,`LogicUnity.CrossRepo.RoadCrossRootLeafRest,`LogicUnity.CrossRepo.RoadCrossRootLeafOut,`LogicUnity.CrossRepo.RoadCrossRootLeafAsk,`LogicUnity.CrossRepo.RoadCrossRootTreeOrd,`LogicUnity.CrossRepo.RoadCrossRootTreeJoint,`LogicUnity.CrossRepo.RoadCrossRootWqoTape,`LogicUnity.CrossRepo.RoadCrossRootComposeRCompare,`LogicUnity.CrossRepo.RoadCrossRootGenDesc,`LogicUnity.CrossRepo.RoadCrossRootGenOrd]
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Rw_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.canon_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.reading_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stepOf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stepOf_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Good
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.Ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.Ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.chk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.chk_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.pw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.pw_word
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.pw_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fac
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fac_product
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fac_prod
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Fm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.peelT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.peel_some
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.peel_none
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nfT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.nf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.nf_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.nf_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nf_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nf_inj
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.work
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.work_le
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.kids_tot
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.formLe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.emb_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_refl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_antisymm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covF_strict
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.formLe_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.form_not_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.subL_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.top_three
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.top_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.top_leaf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.work_three
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.peel_app
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nf_over
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.start_not_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stub_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.src_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nN
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LongLits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.lower
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeS_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.short_plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.flat_len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cone_len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pathLeaf_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leanR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leanR_eval
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leanR_wt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.score_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expo_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.read_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cut_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.eps_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mixed_len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.describe_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leaf_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.coef_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.form_mv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sO_form
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.src_len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.longLits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonS_shortest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeS_shortest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Mem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tab
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readM
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fastTreeBase
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpFast
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpFast_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pickR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pickR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.step_at
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.in_steps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.bodyV_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.keys_card
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fam_card
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.liftF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tick
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ExaR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.keyG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.letG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.am
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.amount_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Co.amount_isSome
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.marker_forced
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cap_marker
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.no_amount
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.amount_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.marker_wrong
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lev
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lev_agree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cl_nf
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.smT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lfT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clT_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.class_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.descT_exact
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clT_exact
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clQ_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.finds
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rejects
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.step_no_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_decided
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.canonical_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.class_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.cover_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.words_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.trees_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.normal_form_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.constructors_needed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_decided
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_compared
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordZ_in_ordK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Main.ordK_decided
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.answer_means
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_invalid
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.look_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.wide_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.askR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Found.ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.order_gt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.same_canon
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.leafR_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.in_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.note_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.base_ge
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decRankedZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decOrdK
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordL_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.sum_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.sum_between
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.epsT_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pureD_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.asExpr_some
