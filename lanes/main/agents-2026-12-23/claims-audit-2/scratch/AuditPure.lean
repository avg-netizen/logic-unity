import LogicUnity.CrossRepo.RoadCrossRootPureNorm
import LogicUnity.CrossRepo.RoadCrossRootPureTop
import LogicUnity.CrossRepo.RoadCrossRootPureLow
import LogicUnity.CrossRepo.RoadCrossRootPureWord
import LogicUnity.CrossRepo.RoadCrossRootPureTree
import LogicUnity.CrossRepo.RoadCrossRootPureRows
import LogicUnity.CrossRepo.RoadCrossRootPureHole
import LogicUnity.CrossRepo.RoadCrossRootPureNot
import LogicUnity.CrossRepo.RoadCrossRootPureEx
import LogicUnity.CrossRepo.RoadCrossRootPureRed
import LogicUnity.CrossRepo.RoadCrossRootPureTape
import LogicUnity.CrossRepo.RoadCrossRootPureMin
import LogicUnity.CrossRepo.RoadCrossRootPureIff
import LogicUnity.CrossRepo.RoadCrossRootPureFam
import LogicUnity.CrossRepo.RoadCrossRootPureAll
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
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootPureNorm,`LogicUnity.CrossRepo.RoadCrossRootPureTop,`LogicUnity.CrossRepo.RoadCrossRootPureLow,`LogicUnity.CrossRepo.RoadCrossRootPureWord,`LogicUnity.CrossRepo.RoadCrossRootPureTree,`LogicUnity.CrossRepo.RoadCrossRootPureRows,`LogicUnity.CrossRepo.RoadCrossRootPureHole,`LogicUnity.CrossRepo.RoadCrossRootPureNot,`LogicUnity.CrossRepo.RoadCrossRootPureEx,`LogicUnity.CrossRepo.RoadCrossRootPureRed,`LogicUnity.CrossRepo.RoadCrossRootPureTape,`LogicUnity.CrossRepo.RoadCrossRootPureMin,`LogicUnity.CrossRepo.RoadCrossRootPureIff,`LogicUnity.CrossRepo.RoadCrossRootPureFam,`LogicUnity.CrossRepo.RoadCrossRootPureAll]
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Soft
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Soft
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.not_redundant
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hole_last_word
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.redundant_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.redundant_ptr
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.amount_not_fine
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Enough
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.Built
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.Built
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.enough_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.red_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.red_inc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi_not_redundant
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi_each
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi_numbers
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nst_hi
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pure_iff_fit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.fit_of_pure
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fit_not_necessary
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.holeH_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.holeH
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mkT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ovT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.puT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hi1T
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.famT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.longT
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cutT
