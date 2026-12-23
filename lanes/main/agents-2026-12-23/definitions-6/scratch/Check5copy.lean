import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRootProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRunProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRunNamesProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRunJointProof
import LogicUnity.CrossRepo.RoadCrossRootPlainBaseProof
/-! For readers, see `lanes/main/cross-root/START-HERE.md`. First: the eight theorems have the eight statements as types; their axioms. Then: on how many definitions of
this project each statement depends, and which of them are outside the namespace `Plain` (there should be none). -/
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainMain.mainResults : PlainMain.MainResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainMore.moreResults : PlainMore.MoreResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainArith.arithResults : PlainArith.ArithResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainRoot.rootResults : PlainRoot.RootResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainRun.runResults : PlainRun.RunResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainCount.countResults : PlainCount.CountResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainJoint.jointResults : PlainJoint.JointResults)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain in
#check (PlainBase.baseResults : PlainBase.BaseResults)
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain.mainResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.moreResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith.arithResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot.rootResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRun.runResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainCount.countResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint.jointResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainBase.baseResults
open Lean Meta
def isProject (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!
    !((#[`Mathlib,`Init,`Std,`Batteries,`Aesop,`Lean,`Qq,`Plausible,`ProofWidgets,`ImportGraph,`LeanSearchClient].contains m.getRoot))
  | none => false
def modOf (env : Environment) (n : Name) : Name := match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
/-- What a reader has to read for the constant: the type, the value of a definition, the constructors of an inductive type. -/
def parts (env : Environment) (n : Name) : Array Name := match env.find? n with
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.inductInfo v) => v.ctors.foldl (init := v.type.getUsedConstants ++ v.all.toArray) fun a c => a ++ ((env.find? c).map (·.type.getUsedConstants)).getD #[]
  | some (.ctorInfo v) => #[v.induct]
  | some (.recInfo v) => v.all.toArray
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.quotInfo _) => #[]
  | some (.thmInfo _) => #[]
  | none => #[]
def isThm (env : Environment) (n : Name) : Bool := match env.find? n with | some (.thmInfo _) => true | _ => false
partial def close (env : Environment) (todo : List (Name × Nat)) (d : NameMap Nat) : NameMap Nat := Id.run do
  -- breadth first, so the number is the length of the shortest chain
  let mut d := d
  let mut layer := todo
  while !layer.isEmpty do
    let mut next : List (Name × Nat) := []
    for (n,k) in layer do
      if d.contains n || !isProject env n || isThm env n then continue
      d := d.insert n k
      for m in parts env n do
        if !d.contains m then next := (m,k+1)::next
    layer := next
  return d
def auto (env : Environment) (n : Name) : Bool := n.isInternal || isNoConfusion env n || isCasesOnRecursor env n || isRecOnRecursor env n || (match env.find? n with | some (.ctorInfo _) => true | some (.recInfo _) => true | _ => false)
  || Lean.Meta.isMatcherCore env n || (n.toString.splitOn "match_").length > 1 || (n.toString.splitOn "_proof_").length > 1 || (n.toString.splitOn "._").length > 1 || (n.toString.splitOn ".below").length > 1 || (n.toString.splitOn "brecOn").length > 1
  || n.getString! ∈ ["casesOn","recOn","noConfusion","noConfusionType","ctorIdx","ctorElim","ctorElimType","toCtorIdx"]
run_cmd do
  let env ← getEnv
  let P := `LogicUnity.CrossRepo.RoadCrossRoot.Plain
  for t in [`PlainMain.MainQuestion,`PlainMain.MainResults,`PlainMore.MoreResults,`PlainArith.ArithResults,`PlainRoot.RootResults,`PlainRun.RunResults,`PlainCount.CountResults,`PlainJoint.JointResults,`PlainBase.BaseResults] do
    let d := close env [(P ++ t,0)] {}
    let real := d.toList.filter fun (n,_) => !auto env n
    let out := d.toList.filter fun (n,_) => !P.isPrefixOf n && !(`_private).isPrefixOf n
    logInfo s!"{t}: {real.length} definitions, outside Plain: {out.map (·.1)}"
