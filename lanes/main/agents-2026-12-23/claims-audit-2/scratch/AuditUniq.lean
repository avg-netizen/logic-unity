import LogicUnity.CrossRepo.RoadCrossRootUniqCut
import LogicUnity.CrossRepo.RoadCrossRootUniqMixed
import LogicUnity.CrossRepo.RoadCrossRootUniqTree
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootUniqRead
import LogicUnity.CrossRepo.RoadCrossRootUniqOut
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal
import LogicUnity.CrossRepo.RoadCrossRootUniqFlat
import LogicUnity.CrossRepo.RoadCrossRootUniqPat
import LogicUnity.CrossRepo.RoadCrossRootUniqLit
import LogicUnity.CrossRepo.RoadCrossRootUniqStay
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
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootUniqCut,`LogicUnity.CrossRepo.RoadCrossRootUniqMixed,`LogicUnity.CrossRepo.RoadCrossRootUniqTree,`LogicUnity.CrossRepo.RoadCrossRootUniqImage,`LogicUnity.CrossRepo.RoadCrossRootUniqRead,`LogicUnity.CrossRepo.RoadCrossRootUniqOut,`LogicUnity.CrossRepo.RoadCrossRootUniqTotal,`LogicUnity.CrossRepo.RoadCrossRootUniqFlat,`LogicUnity.CrossRepo.RoadCrossRootUniqPat,`LogicUnity.CrossRepo.RoadCrossRootUniqLit,`LogicUnity.CrossRepo.RoadCrossRootUniqStay]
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonG_outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.attained_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.class_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.succ_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.empty_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.outer_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonW_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonW_settles
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonW_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonW_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Att
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.HeldS
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.her
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.outerE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.emptyE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_idem
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonF_canonW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Fr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonG_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD_lc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_short
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeW_long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeD_pt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.word_flat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.flat_lo
