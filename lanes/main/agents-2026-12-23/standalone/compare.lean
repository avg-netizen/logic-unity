/- Compares the constants of two sets of compiled files by name: types; values of definitions; constructors of inductive types. Without an environment.
   Usage: lean --run compare.lean <list of the project's .olean files> <list of the library's .olean files> -/
import Lean
open Lean

def constants (f : String) : IO (Array ConstantInfo) := do
  let mut r := #[]
  for x in ← IO.FS.lines f do
    let (d, _) ← readModuleData x
    r := r ++ d.constants
  return r

/-- names that the elaborator makes: they may differ in number and content -/
partial def made : Name → Bool
  | .str p s => s.startsWith "_" && s != "_private" || s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "proof_" || s == "congr_simp" || (!isPriv p && made p)
  | .num p _ => made p
  | .anonymous => false
where isPriv (p : Name) := p.isAnonymous

def main (a : List String) : IO Unit := do
  let new ← constants a[0]!
  let mut old : Std.HashMap Name ConstantInfo := {}
  for c in ← constants a[1]! do old := if old.contains c.name then old else old.insert c.name c
  let mut same := 0; let mut diffT := #[]; let mut diffV := #[]; let mut kind := #[]; let mut none_ := #[]; let mut noneMade := 0; let mut thm := 0; let mut defs := 0; let mut pf := 0
  for c in new do
    match old[c.name]? with
    | none => if made c.name then noneMade := noneMade + 1 else none_ := none_.push c.name
    | some o =>
      let mut ok := true
      if c.levelParams != o.levelParams || c.type != o.type then ok := false; diffT := diffT.push c.name
      match c, o with
      | .thmInfo x, .thmInfo y => thm := thm + 1; if x.value == y.value then pf := pf + 1
      | .defnInfo x, .defnInfo y => defs := defs + 1; if x.value != y.value then ok := false; diffV := diffV.push c.name
      | .inductInfo x, .inductInfo y => if x.ctors != y.ctors then ok := false; kind := kind.push c.name
      | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ | .opaqueInfo _, .opaqueInfo _ | .quotInfo _, .quotInfo _ | .axiomInfo _, .axiomInfo _ => pure ()
      | _, _ => ok := false; kind := kind.push c.name
      if ok then same := same + 1
  IO.println s!"constants of the project {new.size}; same type (and value, for definitions) as in the library {same}; theorems {thm}, of them with the same proof term {pf}; definitions {defs}"
  IO.println s!"different type: {diffT.toList}"
  IO.println s!"different value: {diffV.toList}"
  IO.println s!"different kind or constructors: {kind.toList}"
  IO.println s!"not in the library: {none_.toList}; and {noneMade} made by the elaborator"
  IO.println s!"axioms declared: {(new.filter (· matches .axiomInfo _)).map (·.name) |>.toList}"
