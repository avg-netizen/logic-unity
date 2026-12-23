import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsCount
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound clearName clearName_sound)
open LogicUnity.CrossRepo.DotCrossRootGapTerm (termNameG)
open LogicUnity.CrossRepo.DotCrossRootGapTermParse (expoG)
open Joint (SoundOn low_closed nameJ nameJ_sound)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf unLift)
open Tool
/-! Census of the small valid tapes: driver, not proved. The leaf tests are those of the library (over the reader of the tool); the closure is
computed with a table of answers. `check` compares with `askB` and `askR`, which are proved. -/
abbrev T := LogicUnity.TrackA.Raw.Pat
def subs (n : ℕ) : List (List ℕ) := (List.range n).foldr (fun x L => L.map (x :: ·) ++ L) [[]]
def ext (P : T) : List T := ((subs (P.length+1)).flatMap fun s => [1,2,3,4,5].map fun l => P ++ [(s++[P.length+1,P.length+2],l)]).filter OmegaLinedSeeds.patternSyntax
def two : T := [([0,1,2],1),([0,1,2,3],1)]
def treeB' (P : T) : Bool := decide (P = Product.stem ++ P.drop 3) && (reader.run (P.drop 3)).isSome
def leafs (i : ℕ) (P : T) : Bool := match i with
  | 0 => (leafR reader P).isSome
  | 1 => (leafPR reader P).isSome
  | 2 => leafKR reader P
  | _ => Count.leafCS P
abbrev M := StateM (Std.HashMap (ℕ × T) Bool)
/-- As `askB`, with a table; `none` if the depth or the size is not enough. A yes behind an unfinished search is used. -/
partial def clo (cap : ℕ) (i : ℕ) : ℕ → T → M (Option Bool)
  | 0, _ => pure none
  | n+1, P => do
    if let some b := (← get)[(i,P)]? then return some b
    if P.length > cap then return none
    let put (b : Bool) : M (Option Bool) := do modify (·.insert (i,P) b); return some b
    if !OmegaLinedSeeds.patternSyntax P then return some false
    if leafs i P then return ← put true
    let mut un := false
    let D := P.dropLast.drop 2
    if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
      match ← clo cap i n (base++D) with
      | some true => return ← put true
      | none => un := true
      | _ => pure ()
    for c in List.range P.length do
      let U := P.take c
      let D := unLift (c-2) (P.drop c)
      if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
        match ← clo cap i n U with
        | some true => match ← clo cap i n (base++D) with
          | some true => return ← put true
          | none => un := true
          | _ => pure ()
        | none => un := true
        | _ => pure ()
    match childOf P with
    | none => pure ()
    | some Q => match ← clo cap i n Q with
      | some true => return ← put true
      | none => un := true
      | _ => pure ()
    if un then return none else put false
/-- Follow the unary calls: number of steps, and the end: `z` the tape with two rows, `l` a tape under rule 4, `b` the budget. -/
partial def chain (cap : ℕ) : ℕ → T → ℕ → ℕ × Char × T
  | 0, P, s => (s,'b',P)
  | n+1, P, s => if P.length > cap then (s,'b',P) else match childOf P with
    | some Q => chain cap n Q (s+1)
    | none => (s,(if P.length ≤ 2 then 'z' else 'l'),P)
def ans : Option Bool → String | some true => "1" | some false => "0" | none => "?"
def shR (r : List ℕ × ℕ) : String := "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.1.length % 2 = 0 && r.1.length > 4 then s!"/{r.2}" else "")
def sh (P : T) : String := String.join (P.map shR)
/-- tree, OrdZ, OrdP, OrdK, OrdC; what follows from an inclusion is not computed. -/
def classes (cap n : ℕ) (P : T) : M String := do
  let t := treeB' P
  if t then return "11111"
  let z ← clo cap 0 n P
  if z = some true then return "01111"
  let p ← clo cap 1 n P
  let k ← clo cap 2 n P
  let c ← if p = some true || k = some true then pure (some true) else clo cap 3 n P
  return "0" ++ ans z ++ ans p ++ ans k ++ ans c
def lev : ℕ → List T
  | 0 => [two]
  | n+1 => (lev n).flatMap ext
def line (cap n : ℕ) (P : T) : M String := do
  let r ← classes cap n P
  let (s,e,Q) := chain cap n P 0
  return s!"{r} {s} {e} {sh P} {if r.back == '1' then "-" else if e == 'l' then sh Q else s!"rows {Q.length}"}"
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
def parse (s : String) : T := ((s.splitOn " ").filter (· ≠ "")).map parseRow
def b1 (b : Bool) : String := if b then "1" else "0"
/-- One line of orb: `end steps successors maxrows orbit tape -> end tape`. Answers: tree, OrdZ, OrdP, OrdK, OrdC. -/
def one (cap n : ℕ) (l : String) : M String := do
  match l.splitOn " -> " with
  | a::_ =>
    let w := a.splitOn " "
    let P := parse (" ".intercalate (w.drop 5))
    if !OmegaLinedSeeds.patternSyntax P then return "BAD " ++ l
    let t := treeB' P
    if t then return "11111 " ++ l
    if w.headD "" == "z" then return "01111 " ++ l
    let fin := w.headD "" == "l"
    -- a yes for the end of the chain is a yes for the tape (`Cls.back`)
    let e := l.splitOn " -> " |>.getD 1 ""
    if fin && !e.contains '.' then
      let E := parse e
      if let some true ← clo 1000 0 400 E then return "01111 " ++ l
    let (cap,n) := if fin then (10000,1000000) else (cap,n)
    let z ← clo cap 0 n P
    if z = some true then return "01111 " ++ l
    -- a finished no for OrdC is a no for all
    let c ← clo cap 3 n P
    if c = some false then return "00000 " ++ l
    let p ← clo cap 1 n P
    let k ← clo cap 2 n P
    let c := if p = some true || k = some true then some true else c
    return "0" ++ ans z ++ ans p ++ ans k ++ ans c ++ " " ++ l
  | [] => return "BAD " ++ l
/-- Compare `clo` with `askB`, `askF` on every line (depth d, all sizes): number compared, answers that differ, questions without an answer. -/
def run (_ : List String) : IO Unit := do
  let inp ← IO.getStdin
  let mut n := 0
  let mut bad := 0
  let mut open' := 0
  repeat do
    let l ← inp.getLine
    if l.isEmpty then break
    let P := parse (" ".intercalate ((((l.splitOn " -> ").headD "").splitOn " ").drop 5))
    for i in [0,1,2,3] do
      let d := 25
      let x := ((clo 1000000 i d P).run {}).1
      let y := if i = 0 then (wide d P).map Option.isSome else if i = 1 then (inP d P).map Option.isSome else if i = 2 then inK d P else askB Count.leafCS d P
      n := n+1
      if x.isNone && y.isNone then open' := open'+1 else if x ≠ y then
        bad := bad+1
        IO.println s!"{i} {ans x} {ans y} {l}"
  IO.println s!"compared {n}, different {bad}, both without answer {open'}"
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census
def main := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census.run
