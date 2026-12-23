import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
import LogicUnity.CrossRepo.RoadCrossRootToolWide
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
import LogicUnity.CrossRepo.RoadCrossRootWqoYall
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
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
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Census LogicUnity.CrossRepo LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot
/-- Random search. Pool: tapes by region. Arguments: seconds, seed, cap, depth, most rows. A tape is changed by dropping one to three last rows and adding one to three. -/
def _root_.main (a : List String) : IO Unit := do
  let secs := (a.headD "60").toNat!
  IO.setRandSeed (a.getD 1 "1").toNat!
  let cap := (a.getD 2 "24").toNat!
  let dep := (a.getD 3 "7").toNat!
  let mx := (a.getD 4 "12").toNat!
  let t0 ← IO.monoMsNow
  let mut pool : Std.HashMap String (Array T) := {}
  let mut best : Std.HashMap String ℕ := {}
  let mut seen : Std.HashSet T := {}
  let mut cnt := 0
  let rd := fun P : T => (classes cap dep P).run {}
  let init : List T := [Wide.stubP,mixP,epsT,selfT 0,newT] ++ (((← IO.FS.readFile "pool.in").splitOn "\n").filter (· ≠ "")).map fun l => ((l.splitOn " ").filter (· ≠ "")).map parseRow
  for P in init do
    let (r,_) := rd P
    pool := pool.insert r ((pool.getD r #[]).push P)
    seen := seen.insert P
    if P.length < best.getD r 99 then
      best := best.insert r P.length
      IO.println s!"{r} {P.length} {sh P}"
  while (← IO.monoMsNow) < t0 + 1000*secs do
    let ks := pool.toArray.map (·.1)
    let k := ks[← IO.rand 0 (ks.size-1)]!
    let ar := pool[k]!
    let mut P := ar[← IO.rand 0 (ar.size-1)]!
    let d ← IO.rand 0 4
    P := P.take (max 3 (P.length-d))
    let u ← IO.rand 0 3
    for _ in List.range u do
      if P.length < mx then
        for _ in List.range 40 do
          let m ← IO.rand 0 (2^(P.length+1)-1)
          let l ← IO.rand 1 5
          let Q := P ++ [((List.range (P.length+1)).filter (fun i => m.testBit i) ++ [P.length+1,P.length+2],l)]
          if OmegaLinedSeeds.patternSyntax Q then
            P := Q
            break
    if seen.contains P || P.length > mx then continue
    seen := seen.insert P
    cnt := cnt+1
    let (r,_) := rd P
    if r.contains '?' || r == "0111111" || r == "1111111" || r == "0000000" then continue
    let b := best.getD r 99
    if P.length ≤ b+1 || (← IO.rand 0 9) == 0 then
      let ar := pool.getD r #[]
      let j ← IO.rand 0 59
      pool := pool.insert r (if ar.size < 60 then ar.push P else ar.set! j P)
    if P.length < b then
      best := best.insert r P.length
      IO.println s!"{r} {P.length} {sh P}"
      (← IO.getStdout).flush
  IO.println s!"tried {cnt} {best.toList}"
