import LogicUnity.CrossRepo.RoadCrossRootMainOrder
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
/-! (After the modules RoadCrossRootPlainMain*.) Which definitions do the statements of the main theorems depend on? A program over the environment: the statements (types) of the theorems of eight modules,
then the definitions they name, then those named in the types and values of these definitions, and so on. Theorems met on the way (inside values) are not followed. -/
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
partial def forallMetaBody : Expr → List Expr
  | .forallE _ _ b _ => forallMetaBody b
  | e => match e.getAppFnArgs with
    | (``Iff,#[a,b]) => [a,b]
    | (``Eq,#[_,a,b]) => [a,b]
    | (``And,#[a,b]) => forallMetaBody a ++ forallMetaBody b
    | _ => []
run_cmd do
  let env ← getEnv
  let mut thms : Array (Name × Name) := #[]
  for (n,i) in env.constants.map₁.toList do
    if let .thmInfo _ := i then
      let m := modOf env n
      if mods.contains m && !n.isInternal && !auto env n then thms := thms.push (m,n)
  let mut all : NameMap Nat := {}
  let report := fun (label : String) (ts : Array Name) => Id.run do
    let start := ts.toList.flatMap fun t => ((env.find? t).get!.type.getUsedConstants.toList.map fun c => (c,1))
    let d := close env start {}
    let real := d.toList.filter fun (n,_) => !auto env n
    (s!"{label}: {ts.size} theorems, {real.length} definitions (with generated ones {d.size}), longest shortest chain {real.foldl (fun a p => max a p.2) 0}",real)
  for m in mods do
    let r := report m.toString (thms.filterMap fun (a,b) => if a == m then some b else none)
    logInfo r.1
  let r := report "all" (thms.map (·.2))
  logInfo r.1
  -- agreement theorems in the namespace Plain
  let P := `LogicUnity.CrossRepo.RoadCrossRoot.Plain
  let mut ag : NameMap (List Name) := {}
  for (n,i) in env.constants.map₁.toList do
    if let .thmInfo v := i then
      if P.isPrefixOf n && !n.isInternal then
        let sides := (forallMetaBody v.type)
        for s in sides do
          if let .const c _ := s.getAppFn then
            if isProject env c && !P.isPrefixOf c then ag := ag.insert c (n :: (ag.getD c []))
  let lines := (r.2.toArray.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)).map fun (n,k) =>
    s!"{k}\t{n}\t{modOf env n}\t{(ag.getD n []).map (·.getString!)}"
  IO.FS.writeFile "deps-all-after.tsv" ("\n".intercalate lines.toList ++ "\n")
  -- open statements and the known cases separately
  let O := `LogicUnity.CrossRepo.RoadCrossRoot
  for t in [`Open.MainQuestion,`Open.NamesC,`Calc.Gen.OrdK,`Calc.Gen.OrdC,`Calc.Gen.Wide.OrdW,`Calc.Gen.Wide.OrdA,`Calc.Gen.TreeBase,`Calc.Gen.Wide.WideT,`Comp.Comparable,`Calc.Gen.NamedC] do
    let d := close env [(O++t,0)] {}
    let real := d.toList.filter fun (n,_) => !auto env n
    logInfo s!"{t}: {real.length} definitions, depth {real.foldl (fun a p => max a p.2) 0}"
    IO.FS.writeFile s!"/tmp/claude-1002/s/862958720427/scratchpad/deps-{t.getString!}.tsv" ("\n".intercalate ((real.toArray.qsort fun a b => a.2 < b.2).map fun (n,k) => s!"{k}\t{n}\t{modOf env n}").toList ++ "\n")

run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut bad : Array Name := #[]
  for (c,i) in env.constants.map₁.toList do
    if ((modOf env c).toString.splitOn "RoadCrossRootPlainMain").length > 1 then
      if let .thmInfo _ := i then
        n := n+1
        for a in ← Lean.Elab.Command.liftCoreM (collectAxioms c) do
          if !([``propext,``Classical.choice,``Quot.sound].contains a) then bad := bad.push c
  logInfo s!"{n} theorems in the new modules; with other axioms: {bad}"
