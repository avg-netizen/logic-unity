import LogicUnity.CrossRepo.RoadCrossRootPlainRootProof
/-! On which definitions do the statements of `PlainRoot` depend? All of them must be in the namespace `Plain` (or from mathlib). -/
open Lean Meta
def mods : List Name := ["Class","Joint","Names","More","Order","Open","Comp","CompWide"].map fun s => `LogicUnity.CrossRepo ++ Name.mkSimple ("RoadCrossRootMain"++s)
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
  let mine := [`none]
  for t in ["Coverage","EarlierProgram","CalmRight","CalmTest","CalmFinite","OneAddress","CommonStart","ChainRoots","NotNeeded","SixFails","FewRows","FiveRows","LeastFail","CarefulProgram","CarefulSound","CarefulAnswers","Examples","RootResults","IfMeasure","IfRanked","SeqOneStrict"].map (P ++ `PlainRoot ++ Name.mkSimple ·) do
    let d := close env [(t,0)] {}
    let isP := fun (n : Name) => isProject env n || mine.contains (modOf env n)
    let real := d.toList.filter fun (n,_) => isP n && !auto env n
    let out := d.toList.filter fun (n,_) => isP n && !P.isPrefixOf n && !(`_private).isPrefixOf n
    logInfo s!"{t.getString!}: {real.length} definitions, depth {real.foldl (fun a p => max a p.2) 0}; outside Plain: {out.map (·.1)}"
    if t.getString! == "RootResults" then
      IO.FS.writeFile s!"plain-{t.getString!}.tsv" ("\n".intercalate ((real.toArray.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)).map fun (n,k) => s!"{k}\t{n}\t{modOf env n}").toList ++ "\n")
