/- Reads .olean files one by one (no common environment) and prints for each constant: kind, name, heads of its hypotheses, heads of its conclusion.
   Usage: lean --run heads.lean <list of olean files> <output> -/
import Lean
open Lean

/-- The project constants that stand at the head of a hypothesis, also under `∀`, `∧`, `∃`; negations are marked with `!`. -/
partial def heads (e : Expr) (neg : Bool := false) : List String :=
  match e.consumeMData with
  | .forallE _ _ b _ => heads b neg
  | .letE _ _ _ b _ => heads b neg
  | .lam _ _ b _ => heads b neg
  | e =>
    let f := e.getAppFn
    let a := e.getAppArgs
    match f with
    | .const n _ =>
      if n == ``And || n == ``Or || n == ``Iff then a.toList.flatMap (heads · neg)
      else if n == ``Exists || n == ``Nonempty || n == ``Subtype || n == ``Sigma || n == ``PSigma then (a.back?.map (heads · neg)).getD []
      else if n == ``Not then a.toList.flatMap (heads · (!neg))
      else if n == ``False then [(if neg then "!" else "") ++ "False"]
      else [(if neg then "!" else "") ++ n.toString]
    | _ => []

/-- What a conclusion gives without further conditions: parts of `∧`, `∃`, `∀`; nothing under `↔`, `∨`, `¬` or behind a project hypothesis. -/
partial def gives (e : Expr) : List String :=
  match e.consumeMData with
  | .forallE _ t b _ => if (heads t).any (fun s => own s) then [] else gives b
  | .letE _ _ _ b _ => gives b
  | .lam _ _ b _ => gives b
  | e =>
    match e.getAppFn with
    | .const n _ =>
      if n == ``And then e.getAppArgs.toList.flatMap gives
      else if n == ``Exists || n == ``Nonempty || n == ``Subtype || n == ``Sigma || n == ``PSigma then (e.getAppArgs.back?.map gives).getD []
      else if n == ``Or || n == ``Iff || n == ``Not then [] else [n.toString]
    | _ => []
where own (s : String) : Bool := ["LogicUnity.", "Proofs.", "OriginalProblems.", "R1Calculator.", "Alexander"].any (fun q => q.isPrefixOf s || ("!" ++ q).isPrefixOf s)

partial def split (e : Expr) (acc : List Expr := []) : List Expr × Expr :=
  match e.consumeMData with
  | .forallE _ t b _ => split b (t :: acc)
  | .letE _ _ _ b _ => split b acc
  | e => (acc.reverse, e)

def main (args : List String) : IO Unit := do
  let files := (← IO.FS.lines args[0]!)
  let out ← IO.FS.Handle.mk args[1]! .write
  for f in files do
    let (d, _) ← readModuleData f
    let m := (System.FilePath.mk f).fileStem.getD ""
    for i in [0:d.constants.size] do
      let c := d.constants[i]!
      let n := c.name
      if n.isInternal || n.hasMacroScopes then continue
      let (hs, r) := split c.type
      let kind := match c with
        | .thmInfo _ => "thm" | .axiomInfo _ => "ax" | .defnInfo _ => if r.isProp then "propdef" else "def"
        | .inductInfo v => (if r.isProp then "indP" else "indT") ++ (if v.ctors.length == 1 then "1" else "") | .ctorInfo _ => "ctor" | _ => ""
      if kind == "" then continue
      let h := String.intercalate "," (hs.flatMap (fun t => heads t)).eraseDups
      let k := String.intercalate "," (gives r).eraseDups
      out.putStrLn s!"{kind}\t{n}\t{m}\t{h}\t{k}"
