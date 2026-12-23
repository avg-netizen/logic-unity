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
/-- One search for all classes: bits 0..5 = Z P K C A W. State: table, number of nodes left. The mask holds the classes for which a yes was found; the flag says that something was not finished. -/
abbrev M := StateM (Std.HashMap T (ℕ × Bool) × ℕ)
def allB : ℕ := 63
def leafMask (P : T) : ℕ :=
  if 3 < P.length && P.take 3 ≠ stem && (noteFor P).isNone then 0 else   -- every leaf is clear or begins with the stem
  if leafs 0 P then 63 else
  if !leafs 4 P then 0 else
  let p := leafs 1 P
  let k := leafs 2 P
  let w := p || leafs 5 P
  let c := p || k || leafs 3 P
  let a := true
  (if p then 2 else 0) + (if k then 4 else 0) + (if c then 8 else 0) + (if a then 16 else 0) + (if w then 32 else 0)
partial def clo (cap : ℕ) (P : T) : M (ℕ × Bool) := do
  let (tab,left) ← get
  if let some b := tab[P]? then return b
  if left = 0 || P.length > cap then return (0,true)
  set (tab,left-1)
  if !OmegaLinedSeeds.patternSyntax P then return (0,false)
  -- a loop cannot occur in a finished search; the entry only stops a repeated visit
  let put (b : ℕ × Bool) : M (ℕ × Bool) := do modify (fun (t,l) => (t.insert P b,l)); return b
  let mut m := leafMask P
  if m = 63 then return ← put (63,false)
  let mut un := false
  match childOf P with
  | none => pure ()
  | some Q =>
    let (a,u) ← clo cap Q
    m := m ||| a
    un := un || u
  if m = 63 then return ← put (63,false)
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    let (a,u) ← clo cap (base++D)
    m := m ||| a
    un := un || u
  for c in List.range P.length do
    if m = 63 then break
    let U := P.take c
    let D := unLift (c-2) (P.drop c)
    if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
      let (a,u) ← clo cap U
      if a ≠ 0 || u then
        let (b,v) ← clo cap (base++D)
        m := m ||| (a &&& b)
        un := un || ((u || v) && !((a = 0 && !u) || (b = 0 && !v)))
  put (m,un && m ≠ 63)
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
def sh (P : T) : String := " ".intercalate (P.map fun r => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
/-- T Z P W K C A -/
def classes (cap nodes : ℕ) (P : T) : String :=
  if treeB' P then "1111111" else
  let ((m,u),_) := (clo cap P).run ({},nodes)
  "0" ++ String.join ([0,1,5,2,3,4].map fun i => if m.testBit i then "1" else if u then "?" else "0")
open Wide in
/-- Wide blocks with at most mx rows over blocks of at most four rows and the 6-row composites; words over the eps-step built in two rounds. Printed: leaves of OrdW that are none of OrdP, with leaf mask. -/
def _root_.main (a : List String) : IO Unit := do
  let mx := (a.headD "8").toNat!
  let mut L := [stem]
  let mut A : List Bl := []
  for _ in List.range 4 do
    L := (L.flatMap ext).filter fun Q => (Q.drop 3).all formOK && leafs 4 Q
    A := A ++ (L.filter (leafs 1)).map fun P => .leaf (P.drop 3)
  let sp := (((← IO.FS.readFile "fa.out").splitOn "\n").filter fun l => l.startsWith "5" || l.startsWith "6").map fun l => (((l.splitOn " ").drop 1).map parseRow).drop 3
  let S := (sp.filter (·.length ≤ mx-1)).map Bl.leaf ++ [.leaf factorRows]
  let let1 := A ++ S
  let w0 : List Ww := [.st .eps]
  let grow := fun (W : List Ww) => W ++ W.map .cp ++ (W.flatMap fun w => (let1.filter fun X => X.rows.length + (w.den 4).length ≤ mx).map fun X => .ov w X) ++ (W.flatMap fun u => W.map fun v => .cat u v) ++
    (W.flatMap fun w => [[.s],[.c,.s],[.l,.s],[.c,.l,.s],[.c],[.c,.c]].flatMap fun p => [0,1].map fun v => .mk w p v)
  let w1 := (grow w0).filter fun w => (w.den 4).length ≤ mx
  let w2 := ((grow (w1.take 40)).filter fun w => (w.den 4).length ≤ mx)
  IO.println s!"# {A.length} {S.length} {w1.length} {w2.length} eps {(epsStep 4).length}"
  let mut seen : Std.HashSet T := {}
  let mut n := 0
  for (bs,ws) in [(S,w2),(A.take 30,w2),(A,w1)] do
    for b in bs do
      for x in (Bl.stub b) :: ws.map (Bl.row b) do
        let R := x.rows
        if R.length ≤ mx && !seen.contains R then
          seen := seen.insert R
          n := n+1
          if x.ex.isSome then
            let P := stem ++ R
            if !leafs 1 P then
              IO.println s!"{leafMask P} {sh P}"
              (← IO.getStdout).flush
    IO.println s!"# {n}"
    (← IO.getStdout).flush
