import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
import LogicUnity.CrossRepo.RoadCrossRootToolWide
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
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
def treeB' (P : T) : Bool := decide (P = LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ P.drop 3) && (reader.run (P.drop 3)).isSome
def leafs (i : ℕ) (P : T) : Bool := match i with
  | 0 => (leafR reader P).isSome
  | 1 => (leafPR reader P).isSome
  | 2 => leafKR reader P
  | 3 => Count.leafCS P
  | 4 => Count.leafAS P
  | _ => Wide.leafWBF P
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
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
def sh (P : T) : String := " ".intercalate (P.map fun r => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
/-- T Z P W K C A -/
def classes (cap n : ℕ) (P : T) : M String := do
  if treeB' P then return "1111111"
  let z ← clo cap 0 n P
  if z = some true then return "0111111"
  let p ← clo cap 1 n P
  let k ← clo cap 2 n P
  let w ← if p = some true then pure (some true) else clo cap 5 n P
  let c ← if p = some true || k = some true then pure (some true) else clo cap 3 n P
  let a ← if w = some true || c = some true then pure (some true) else clo cap 4 n P
  return "0" ++ ans z ++ ans p ++ ans w ++ ans k ++ ans c ++ ans a
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census LogicUnity.CrossRepo LogicUnity.TrackA.Raw

open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot
def blk (m : ℕ) : List T := (((List.range m).foldl (fun L _ => L.flatMap ext) [LogicUnity.CrossRepo.BOPath.Above.Product.stem]).filter fun P => leafs 4 P && P.drop 3 ≠ []).map (·.drop 3)
/-- composites of blocks of small size that are leaves for one of the classes but no tree, assembled or clear tape. Arguments: smallest and largest number of rows of the composite block, shard, shards -/
def main (a : List String) : IO Unit := do
  let lo := (a.headD "4").toNat!
  let hi := (a.getD 1 "4").toNat!
  let m := (a.getD 2 "3").toNat!
  let L := (List.range m).map fun i => blk (i+1)
  IO.eprintln s!"blocks {L.map (·.length)}"
  let B := L.flatten
  let mut n := 0
  let put (P : T) : IO Unit := do
    if lo+3 ≤ P.length && P.length ≤ hi+3 && !leafs 0 P then IO.println (sh P)
  for V in B do
    put (LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ Calc.ready V)
    put (LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ LogicUnity.CrossRepo.RoadCrossRoot.Calc.innRows V)
    for W in B do
      if V.length + W.length ≤ hi && lo ≤ V.length + W.length then
        put (LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ product V W)
        put (LogicUnity.CrossRepo.BOPath.Above.Product.stem ++ LogicUnity.CrossRepo.BOPath.Above.Product.layer 1 V W)
