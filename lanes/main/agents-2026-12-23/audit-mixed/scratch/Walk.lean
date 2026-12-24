import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
/-! What the statements and the proofs of the rank-free chain rest on. Written anew for this audit.
`full`: closure of a constant through types and values, proofs included. `stmt`: closure of its TYPE through types and through values of definitions only (what must be understood to read the statement). -/
open Lean
namespace W
def kids (full : Bool) (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .thmInfo d => if full then d.value.getUsedConstants else #[]
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v
partial def go (env : Environment) (full : Bool) : List Name → NameMap Name → NameMap Name
  | [], s => s
  | n :: t, s =>
    match env.find? n with
    | none => go env full t s
    | some ci =>
      let (t, s) := (kids full ci).foldl (init := (t, s)) fun (t, s) k => if s.contains k then (t, s) else (k :: t, s.insert k n)
      go env full t s
def closure (env : Environment) (full : Bool) (r : Name) : NameMap Name :=
  if full then go env true [r] (({} : NameMap Name).insert r .anonymous) else
    match env.find? r with
    | none => {}
    | some ci =>
      let u := ci.type.getUsedConstants.toList
      go env false u (u.foldl (fun s k => s.insert k r) {})
partial def path (s : NameMap Name) (n : Name) (k : Nat := 60) : List Name := if k = 0 then [n] else match s.find? n with | some p => if p.isAnonymous then [n] else n :: path s p (k-1) | none => [n]
def bad : List Name := [`LogicUnity.TrackA.Raw.HasRankRaw, `LogicUnity.CrossRepo.BOPath.Above.Product.Jumps, `LogicUnity.CrossRepo.BOPath.Above.Product.Block, `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.rank, `LogicUnity.CrossRepo.PointerCover.Stack.Four.val,
  `LogicUnity.CrossRepo.PointerCover.Stack.Expr.val, `LogicUnity.CrossRepo.PointerCover.Stack.cnfVal, `LogicUnity.CrossRepo.PointerCover.Stack.Script.size, `LogicUnity.CrossRepo.PointerCover.Stack.Script.eval, `Alexander313.Carlson.coreBound, `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.qiWellOrder,
  `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.decode_spec, `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.cmp_spec]
def last (n : Name) : String := (privateToUserName n).toString.replace "LogicUnity.CrossRepo." ""
def rep (r : Name) (full : Bool) : CoreM Unit := do
  let env ← getEnv
  let s := closure env full r
  let l := s.toList.map (·.1)
  let pj := l.filter fun n => (`LogicUnity).isPrefixOf (privateToUserName n)
  let mods := (pj.filterMap fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).eraseDups
  IO.println s!"== {if full then "full" else "stmt"} {last r}: {l.length} constants, {pj.length} of the project, in {mods.length} modules"
  for b in bad do
    if (env.find? b).isNone then IO.println s!"  ?? unknown {b}"
    if s.contains b then IO.println s!"  REACHES {last b}: {(path s b).map last}"
  -- project constants whose type is about ordinals
  let o := pj.filter fun n => match env.find? n with | some ci => (ci.type.getUsedConstants).any fun c => c == `Ordinal || c == `ONote.repr || c == `NONote.repr | none => false
  IO.println s!"  project constants with Ordinal or repr in their TYPE: {o.map last}"
  let v := pj.filter fun n => match env.find? n with | some ci => (kids true ci).any fun c => c == `Ordinal || c == `ONote.repr || c == `NONote.repr || (`Ordinal).isPrefixOf c || (`Cardinal).isPrefixOf c | none => false
  IO.println s!"  ... directly in type or proof: {v.length} {if v.length < 60 then toString (v.map last) else ""}; modules {(v.filterMap fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.getString!).eraseDups}"
  let w := pj.filter fun n => match env.find? n with | some ci => (kids true ci).any fun c => (`WellFounded).isPrefixOf c || (`Acc).isPrefixOf c || (`WellFoundedLT).isPrefixOf c || c == `IsWellFounded || c == `IsWellOrder | none => false
  IO.println s!"  ... that name WellFounded, Acc: {w.map last}"
def P := `LogicUnity.CrossRepo
#eval show CoreM Unit from do
  for r in [`covers_clash_free, `before_trans_free, `before_linear, `wo_of_tree_wqo_free, `break_of_tree_pair] do
    rep (`LogicUnity.CrossRepo.RoadFiniteProof.Aud ++ r) true
    rep (`LogicUnity.CrossRepo.RoadFiniteProof.Aud ++ r) false
  rep `LogicUnity.CrossRepo.PointerCover.Stack.Four.wqo true
  rep `LogicUnity.CrossRepo.PointerCover.Stack.Four.wqo false
  rep `LogicUnity.CrossRepo.GeminiFiniteProofWired.wo_of_tree_wqo_uncond true
end W
