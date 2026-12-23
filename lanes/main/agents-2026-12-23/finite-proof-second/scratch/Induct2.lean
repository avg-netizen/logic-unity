import LogicUnity.CrossRepo.RoadFiniteProofAudNota
import LogicUnity.CrossRepo.RoadFiniteProofSec
/- Copy of finite-proof-audit/scratch/Induct.lean with two changes: inductions of one lemma are told apart by the formula, not by its length; every induction is printed with its formula. -/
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

open AudWalk Lean Meta in
/-- quantifiers of a formula with polarity: (positive?, exists?, type of the variable) -/
partial def quants (pos : Bool) (e : Lean.Expr) (k : Array (Bool × Bool × String × Bool)) : MetaM (Array (Bool × Bool × String × Bool)) := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .forallE n d b bi =>
    if ← isProp d then
      let k ← quants (!pos) d k
      withLocalDecl n bi d fun x => quants pos (b.instantiate1 x) k
    else
      let s := toString (← ppExpr d)
      let inf ← (do match d with
        | .forallE _ a _ _ => return !(a.getAppFn.isConstOf `Fin) | .sort _ => return true | _ => return d.getAppFn.isConstOf `Set)
      withLocalDecl n bi d fun x => quants pos (b.instantiate1 x) (k.push (pos, false, s, inf))
  | .mdata _ e => quants pos e k
  | _ =>
    let f := e.getAppFn
    let a := e.getAppArgs
    if f.isConstOf `Exists && a.size == 2 then
      let s := toString (← ppExpr a[0]!)
      lambdaTelescope a[1]! fun _ b => quants pos b (k.push (pos, true, s, a[0]!.isForall && !(a[0]!.bindingDomain!.getAppFn.isConstOf `Fin)))
    else if f.isConstOf `And || f.isConstOf `Or then a.foldlM (fun k x => quants pos x k) k
    else if f.isConstOf `Not then quants (!pos) a[0]! k
    else if f.isConstOf `Iff then do let k ← quants pos a[0]! k; let k ← quants (!pos) a[0]! k; let k ← quants pos a[1]! k; quants (!pos) a[1]! k
    else match f.constName? with
      | some c =>
        if mine c then
          match (← getEnv).find? c with
          | some (.defnInfo d) =>
            if d.value.getUsedConstants.any fun x => (match x with | .str _ t => t == "brecOn" || t == "rec" | _ => false) then return k.push (pos, false, "def:" ++ (privateToUserName c).getString!, false)
            match ← unfoldDefinition? e with
              | some e' => quants pos e' k
              | none => return k
          | some (.inductInfo _) => return k.push (pos, false, "ind:" ++ (privateToUserName c).getString!, false)
          | _ => return k
        else return k
      | none => return k

open AudWalk Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let r := `LogicUnity.CrossRepo.RoadFiniteProof.Aud.wo_of_tree_wqo_free
  let g := depSet env r
  let extra := (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Aud.before_linear).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Nota.oadd_eq).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Nota.mul_pw_mono).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Nota.mul_pw_assoc).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Sec.cover_mono).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Sec.process_fold).toList ++ (depSet env `LogicUnity.CrossRepo.RoadFiniteProof.Sec.powerWord_length).toList
  let names := ((g.toList ++ extra).map (·.1)).eraseDups.filter mine
  let elims ← IO.mkRef ({} : Std.HashMap Name (Option Nat))
  let preds ← IO.mkRef ({} : Std.HashSet String)
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let total ← IO.mkRef 0
  let flagged ← IO.mkRef 0
  let kinds ← IO.mkRef ({} : Std.HashMap String Nat)
  for n in names do
    let some (.thmInfo v) := env.find? n | continue
    Meta.forEachExpr v.value fun e => do
      let f := e.getAppFn
      let some c := f.constName? | return
      if let .str _ t := c then if t == "casesOn" || t.startsWith "match_" || t == "recOn" && false then return
      if c == `Eq.rec || c == `False.rec || c == `And.rec || c == `Eq.mpr || c == `Eq.ndrec || c == `False.elim || c == `absurd then return
      let some ci := env.find? c | return
      -- an elimination principle: some argument is a predicate and the conclusion applies it
      let isI : Option Nat ← (do
        if let some r := (← elims.get)[c]? then return r
        let r : Option Nat ← (try forallTelescope ci.type fun xs concl => do
            let h := concl.getAppFn
            let mut r := none
            for i in [0:xs.size] do
              if h == xs[i]! && concl.getAppNumArgs > 0 then
                let rec1 ← xs.anyM fun x => do
                  let t ← inferType x
                  if x == xs[i]! then return false
                  -- an induction hypothesis: the predicate occurs in a premise of a premise
                  forallTelescope t fun ys _ => ys.anyM fun y => do return (← inferType y).find? (· == xs[i]!) |>.isSome
                if rec1 then r := some i
            return r
          catch _ => return none)
        elims.modify fun m => m.insert c r
        return r)
      let some np := isI | return
      let a := e.getAppArgs
      if a.size ≤ np then return
      let mot := a[np]!
      let (q, body) ← lambdaTelescope mot fun _ b => do
        if ← isProp b then return (← quants true b #[], toString (← ppExpr b)) else return (#[], "")
      if body == "" then return
      let id := s!"{n} {c.getPrefix} {body}"
      if (← seen.get).contains id then return
      seen.modify fun m => m.insert id
      total.modify (· + 1)
      IO.println s!"@ {(privateToUserName n).getString!} | {c.getPrefix} | {(body.replace "\n" " ")}"
      let key := toString c
      kinds.modify fun m => m.insert key (m.getD key 0 + 1)
      let bad := q.filter fun (p, ex, t, inf) => !t.startsWith "def:" && !t.startsWith "ind:" && (inf || (p && ex) || (!p && !ex))
      for (_, _, t, _) in q do if t.startsWith "def:" || t.startsWith "ind:" then preds.modify fun m => m.insert t
      if bad.size > 0 then
        flagged.modify (· + 1)
        IO.println <| (fun t : String => ((t.replace "LogicUnity.CrossRepo." "").replace "PointerCover.Stack." "").replace "LogicUnity.TrackA.Raw." "") s!"* {(privateToUserName n).getString!} by {c.getPrefix}: {(bad.map fun (p, ex, s, inf) => (if ex then "∃ " else "∀ ") ++ s ++ (if p then "" else " in a hypothesis") ++ (if inf then " INFINITE OBJECT" else "")).toList}"
  IO.println s!"inductions in theorem proofs: {← total.get}; flagged: {← flagged.get}"
  IO.println s!"{(← kinds.get).toList}"
  IO.println s!"recursive predicates and inductive propositions in the formulas: {(← preds.get).toList}"
