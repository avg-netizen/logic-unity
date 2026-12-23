import AudNota
/-! Which project constants under a root use ordinals or well-foundedness directly, and through which library constants.
The closure follows types and values, theorem proofs included. -/
open Lean
namespace AudWalk

def vals (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .defnInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants | .thmInfo v => v.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray | _ => #[])

def depSet (env : Environment) (root : Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut seen : Std.HashMap Name (Array Name) := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    let u := match env.find? n with | some ci => vals ci | none => #[]
    seen := seen.insert n u
    for d in u do if !seen.contains d then stack := stack.push d
  return seen

/-- the constants of the graph from which a constant with p is reached -/
def back (g : Std.HashMap Name (Array Name)) (p : Name → Bool) : Std.HashSet Name := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  for (n, u) in g.toList do for d in u do rev := rev.insert d ((rev.getD d #[]).push n)
  let mut out : Std.HashSet Name := {}
  let mut stack : Array Name := (g.toList.filter fun x => p x.1).toArray.map (·.1)
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if out.contains n then continue
    out := out.insert n
    for d in rev.getD n #[] do stack := stack.push d
  return out

def ordN (n : Name) : Bool := (`Ordinal).isPrefixOf n || (`Cardinal).isPrefixOf n
def wfN (n : Name) : Bool := (`WellFounded).isPrefixOf n || (`Acc).isPrefixOf n || (`WellFoundedLT).isPrefixOf n || (`WellFoundedRelation).isPrefixOf n || n == `IsWellFounded || n == `IsWellOrder
def mine (n : Name) : Bool := (`LogicUnity).isPrefixOf (privateToUserName n)

def rep (r : Name) (long : Bool := true) : CoreM Unit := do
  let env ← getEnv
  let g := depSet env r
  let l := g.toList.map (·.1)
  let my := l.filter mine
  let md (n : Name) : String := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).getString! | none => "here"
  IO.println s!"== {r}: {l.length} constants, {my.length} of the project; named Ordinal/Cardinal {(l.filter ordN).length}"
  let isRepr (n : Name) := n == `ONote.repr || n == `NONote.repr
  let touch := my.filter fun n => (g.getD n #[]).any fun d => ordN d || isRepr d
  IO.println s!"-- project constants that name Ordinal, Cardinal or repr themselves: {touch.length}"
  if long then for n in touch do IO.println s!"   {(privateToUserName n).getString!} [{md n}]"
  let bk := back g ordN
  let edges := my.flatMap fun n => ((g.getD n #[]).toList.eraseDups.filter fun d => !mine d && !ordN d && !isRepr d && bk.contains d).map fun d => (d, n)
  let ks := (edges.map (·.1)).eraseDups
  IO.println s!"-- library constants resting on ordinals, used directly by the project: {ks.length}"
  if long then for k in ks do
    let us := (edges.filter fun e => e.1 == k).map (·.2)
    IO.println s!"   {k} <- {us.length}: {(us.take 5).map fun n => (privateToUserName n).getString! ++ "[" ++ md n ++ "]"}"
  let bw := my.filter fun n => (g.getD n #[]).any wfN
  IO.println s!"-- project constants that name WellFounded or Acc themselves: {bw.length}"
  if long then for n in bw do IO.println s!"   {(privateToUserName n).getString!} [{md n}]: {(g.getD n #[]).toList.eraseDups.filter wfN}"
end AudWalk

open AudWalk in
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := `LogicUnity.CrossRepo.RoadFiniteProof.Nota
  let all := (env.constants.map₁.toList.map (·.1)).filter fun n => ns.isPrefixOf n && !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | some (.defnInfo _) => true | _ => false)
  let mut good := []
  let mut bad := []
  for n in all do
    let g := depSet env n
    if g.toList.any fun x => ordN x.1 || x.1 == `ONote.repr then bad := n :: bad else good := n :: good
  IO.println s!"{good.length} constants of the module reach no Ordinal, no Cardinal, no repr"
  IO.println s!"{bad.length} do: {bad.map (·.getString!)}"
  let wf := good.filter fun n => (depSet env n).toList.any fun x => (`Acc).isPrefixOf x.1 || x.1 == `WellFounded
  IO.println s!"of the good ones, {wf.length} reach WellFounded or Acc: {(wf.map (·.getString!)).take 12}"
  let l ← good.mapM fun n => do return (n, ← collectAxioms n)
  IO.println s!"axioms: {((l.flatMap fun x => x.2.toList).eraseDups)}"
