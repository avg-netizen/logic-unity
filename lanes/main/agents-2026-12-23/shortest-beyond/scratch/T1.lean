import UniqSrc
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
def nt : List (ℕ × ℕ) → NONote
  | [] => 0
  | (e,n)::t => (List.replicate n (PointerCover.Stack.pow (NONote.ofNat e))).foldr (fun a b => a+b) (nt t)
def cd : Pat → String := fun U => toString (U.map fun r => (r.1,r.2))
#eval show IO Unit from do
  for ds in ([[],[(0,1)],[(0,2)],[(0,3)],[(1,1)],[(1,1),(0,1)],[(1,1),(0,2)],[(1,2)],[(1,2),(0,1)],[(2,1)],[(2,1),(0,1)],[(2,1),(1,1)],[(2,1),(1,1),(0,1)],[(3,1)],[(3,2),(1,1)]] : List (List (ℕ × ℕ))) do
    let f := nt ds
    let B := Compose.Tm.pTape (.ep f .z)
    let S := tapeS (.low f)
    let r := (Compose.Tm.pathLeaf epsStep 12 S).isSome
    IO.println s!"{ds} inplace {B.length} class {S.length} cost {cD (.low f)} same {decide (B = S)} S in cone {r}"
  IO.println (cd (tapeS (.low (nt [(0,1)]))))
  IO.println (cd (Compose.Tm.pTape (.ep (nt [(0,1)]) .z)))
  IO.println (cd (tapeS (.low (nt [(1,1)]))))
  IO.println (cd (Compose.Tm.pTape (.ep (nt [(1,1)]) .z)))
