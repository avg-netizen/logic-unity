import AudNota
import AudScope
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
/-- shortest path from the root to a constant with p, avoiding `cut` -/
def path (g : Std.HashMap Name (Array Name)) (root : Name) (p cut : Name → Bool) : List Name := Id.run do
  let mut par : Std.HashMap Name Name := {}
  let mut q : Array Name := #[root]
  let mut i := 0
  while i < q.size do
    let n := q[i]!
    i := i + 1
    if p n then
      let mut r := [n]
      let mut m := n
      while m != root do
        m := par.getD m root
        r := m :: r
      return r
    for d in g.getD n #[] do
      if d != root && !par.contains d && !cut d then
        par := par.insert d n
        q := q.push d
  return []
def pr (l : List Name) : String := String.intercalate " > " (l.map fun n => (privateToUserName n).toString.replace "LogicUnity.CrossRepo." "")
end AudWalk

open AudWalk in
#eval show CoreM Unit from do
  let env ← getEnv
  let isWf (n : Name) := n == `WellFounded || (`Acc).isPrefixOf n || (`WellFounded).isPrefixOf n
  for r in [`LogicUnity.CrossRepo.RoadFiniteProof.Nota.zero_le, `LogicUnity.CrossRepo.RoadFiniteProof.Nota.add_assoc', `LogicUnity.CrossRepo.RoadFiniteProof.Aud.wo_of_tree_wqo_free] do
    let g := depSet env r
    IO.println s!"{pr (path g r isWf (fun _ => false))}"
    -- all library constants that apply a recursor for a well-founded relation, reached from project constants
    let users := g.toList.filter fun x => x.2.any fun d => d == `WellFounded.fix || d == `Acc.rec || d == `WellFounded.rec || d == `WellFounded.induction || d == `WellFounded.min || d == `WellFounded.Nat.fix
    IO.println s!"   users of recursion on Acc: {users.length}: {users.map (·.1)}"
  -- relations used with well-founded recursion inside the project part
  let r := `LogicUnity.CrossRepo.RoadFiniteProof.Aud.wo_of_tree_wqo_free
  let g := depSet env r
  let recs := g.toList.filter fun x => mine x.1
  let isRec (n : Name) := match env.find? n with | some (.recInfo _) => true | _ => false
  let all := (recs.flatMap fun x => x.2.toList.filter fun d => isRec d || d == `WellFounded.fix || (match d with | .str _ s => s == "brecOn" || s == "induction" || s == "strongRecOn" || s == "strong_induction_on" | _ => false)).eraseDups
  for k in all do
    let us := recs.filter fun x => x.2.contains k
    IO.println s!"{k}: {us.length} {(us.take 4).map fun x => (privateToUserName x.1).getString!}"
