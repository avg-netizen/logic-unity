import UniqSrc
import LogicUnity.CrossRepo.RankWidthSeed
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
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
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Compose (Tm)
namespace SB
def isoRow (i : ℕ) (r : Row × ℕ) : Bool :=
  r.1.all (i+1 ≤ ·) || (decide (r.1.take 3 = [0,1,2]) && (r.1.drop 3).all (i+1 ≤ ·) &&
    ((decide (r.1.length = 5) && decide (r.2 = 2)) || (decide (r.1.length = 6) && decide (r.2 = 3))))
def unl (i : ℕ) (D : Pat) : Pat := D.map fun r => (r.1.map fun x => if x < 3 then x else x-(i-2),r.2)
def settle : ℕ → Pat → Option Pat
  | 0, _ => none
  | k+1, P => if P.length > 45 then none else match Raw.case P with
    | .M => (M P).bind (settle k)
    | _ => some P
def psum (l : List Tm) : Tm := l.foldr (fun a b => Compose.Tm.add a b) .z
def ev : ℕ → Pat → Option Tm
  | 0, _ => none
  | k+1, P => (settle 40 P).bind fun P =>
    if P.length ≤ 2 then some .z else
    match Raw.case P with
    | .successor => (ev k P.dropLast).map fun A => Compose.Tm.add A (Compose.Tm.pow .z)
    | .limit =>
      let is := (List.range P.length).filter fun i => decide (2 ≤ i) && (P.drop i).all (isoRow i)
      match is.getLast? with
      | none => none
      | some i =>
        let D := unl i (P.drop i)
        if D.head? = some (nodeRow 0 3) then
          (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep 8) (D.length+1) (let U := D.drop 1; U)).bind fun A =>
            (ev k (P.take i)).map fun B => Compose.Tm.add B (Compose.Tm.pow A)
        else none
    | _ => none
def rowsAt (i : ℕ) : List (Row × ℕ) :=
  ((List.range i).sublists.filter (· ≠ [])).flatMap fun s =>
    let r := s ++ [i,i+1]
    ((List.range r.length).filter fun l => decide ((r.length%2=1 ∧ 2*l+1=r.length) ∨ (r.length=4 ∧ l=1) ∨
      (4<r.length ∧ r.length%2=0 ∧ (2*l=r.length ∨ 2*l+2=r.length)))).map fun l => (r,l)
def ext (P : Pat) : List Pat := (rowsAt (P.length+1)).map fun r => P ++ [r]
def words : ℕ → List Pat
  | 0 => [base]
  | n+1 => (words n).flatMap fun P => (ext P).filter stableOK
partial def shT : Tm → String
  | .z => "0"
  | .pw e .z => "w^(" ++ shT e ++ ")"
  | .pw e r => "w^(" ++ shT e ++ ")+" ++ shT r
  | .ep f .z => "e(" ++ toString (repr f) ++ ")"
  | .ep f r => "e(" ++ toString (repr f) ++ ")+" ++ shT r
end SB
open SB
def dbl (x : ℕ) (P : Pat) : Pat := P ++ [([x,P.length+1,P.length+2],1)]
def bodyE (m : ℕ) : Pat := stem ++ Compose.Tm.bot (some (NONote.ofNat m))
def nds : ℕ → Pat
  | 0 => stem ++ [nodeRow 3 4]
  | k+1 => dbl 4 (nds k)
def fins : ℕ → Pat
  | 0 => stem
  | k+1 => dbl 3 (fins k)
def epsN : ℕ → Pat
  | 0 => bodyE 1
  | k+1 => dbl 7 (epsN k)
#eval show IO Unit from do
  for m in [1,2,3,4,5] do
    let P := dbl 7 (bodyE m)
    IO.println s!"half {m}: rows {P.length}, M = body: {decide (M P = some (bodyE (2*m)))}, body rows {(bodyE (2*m)).length}, class {(stem ++ tapeS (.low (NONote.ofNat (2*m)))).length}, valid {OmegaLinedSeeds.patternSyntax P} stable {stableOK P} case {decide (Raw.case P = .M)}"
  IO.println s!"start row of digits: {(bodyE 1).drop 6}"
  for k in [0,1,2,3] do
    IO.println s!"nodes {k}: rows {(nds k).length}, {(ev 200 (nds k)).map shT} valid {OmegaLinedSeeds.patternSyntax (nds k)} stable {stableOK (nds k)}"
  for k in [1,2,3,4] do
    IO.println s!"finite {k}: rows {(fins k).length} rank {((ev 200 (fins k)).bind Compose.Tm.nat)}"
  for k in [0,1,2] do
    IO.println s!"eps nested {k}: rows {(epsN k).length} {(settle 40 (epsN k)).map (·.length)} valid {OmegaLinedSeeds.patternSyntax (epsN k)} stable {stableOK (epsN k)}"
