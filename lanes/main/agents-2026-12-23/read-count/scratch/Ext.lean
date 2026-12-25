import LogicUnity.CrossRepo.RoadCoreTwoPlainCount
open Lean Elab Command
/-- outside constants, by module, that our proofs name directly, for modules on well-orders, ordinals, countability, choice, conditionally complete orders -/
def direct' (c : ConstantInfo) : NameSet :=
  match c.value? (allowOpaque := true) with
  | some v => v.getUsedConstants.foldl (fun s n => s.insert n) c.type.getUsedConstantsAsSet
  | none => c.type.getUsedConstantsAsSet
def md (env : Environment) (n : Name) : Name := match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous
partial def clos' (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: t => if seen.contains n || !(`LogicUnity).isPrefixOf (md env n) then clos' env t seen else
    match env.find? n with
    | none => clos' env t seen
    | some c => clos' env ((direct' c).toList ++ t) (seen.insert n)
def rep (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := clos' env [root] {}
  let mut out := s!"ROOT {root} {s.toList.length}\n"
  let mut ext : Std.HashMap Name (List Name) := {}
  for n in s.toList do
    let some c := env.find? n | continue
    for d in (direct' c).toList do
      let m := md env d
      unless (`LogicUnity).isPrefixOf m do
        let ms := m.toString
        if ["Ordinal","WellFounded","WF","Countable","Cardinal","Zorn","ConditionallyComplete","Choice","SuccPred","Shrink","Small","Denumerable","Encodable","Classical","Finite","Computability","RelIso","Order.Rel"].any (fun k => (ms.splitOn k).length > 1) then
          ext := ext.insert d (n :: ext.getD d [])
  for (d, l) in ext.toList do
    out := out ++ s!"{md env d}\t{d}\t{l.map fun n => n.replacePrefix `LogicUnity .anonymous}\n"
  logInfo out
run_cmd rep ``LogicUnity.CrossRepo.RoadFree.ck_wf
run_cmd rep ``LogicUnity.CoreTwo.cov_into
