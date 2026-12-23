
import UniqImage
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
section Reader
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
variable {T : ℕ → Pat} {P U : Pat} {R : Reader}

/-- The first row of the block agrees. -/
def hd1 : Pat → Option (List ℕ × ℕ) → Bool
  | [], _ => true
  | r::_, some r' => decide (r = r')
  | _::_, none => false

def rdMove (T : ℕ → Pat) (R : Reader) (U : Pat) : Option Mixed :=
  (List.range U.length).findSome? fun i =>
    let P := U.take i
    if hd1 (T (slot P)) U[i]? = true then
      let a := Placement.start T P
      if U.take a.fixed.length = a.fixed then (R P).bind (fun p => a.read R U (PointerCover.Stack.Mixed.Parse.finish T R p))
      else none
    else none

/-- The block stands somewhere in the rows. -/
def occ (T : ℕ → Pat) (P : Pat) : Bool :=
  (List.range P.length).any fun i => (T (slot (P.take i))).isPrefixOf (P.drop i)

def rd : ℕ → (ℕ → Pat) → Reader
  | 0, _, P => if P = factorRows then some .seed else none
  | n+1, T, P =>
    if P = factorRows then some .seed
    else if P.take 5 = factorRows ∧ (T 5).length + 19 ≤ P.length then
      rdMove T (rd n T) P <|> (if occ (nextBase T) P = true then (rd n (nextBase T) P).map Mixed.raise else none)
    else none
end Reader
def base5 : Pat := [([3,4,5,6],1),([0,1,2,5,6,7],3)]
#eval epsStep 5
def descF (V : Pat) : Option Expr :=
  (rd (V.length - 20) (PointerCover.Stack.Mixed.Parse.extendBase base5) V).map Mixed.Normal.form
def descG (V : Pat) : Option Expr := describe base5 (stem ++ V)
def lW : Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([5, 6, 7, 8], 1), ([0, 1, 2, 6, 8, 9], 3), ([3, 4, 9, 10], 1), ([0, 1, 2, 9, 10, 11], 3), ([3, 4, 9, 11, 12], 2), ([0, 1, 2, 9, 12, 13], 3), ([3, 4, 9, 11, 13, 14], 3), ([0, 1, 2, 9, 14, 15], 3), ([0, 1, 2, 13, 15, 16], 3), ([13, 15, 16, 17], 1), ([13, 15, 16, 17, 18], 2), ([16, 17, 18, 19], 1), ([0, 1, 2, 17, 19, 20], 3), ([0, 1, 2, 11, 20, 21], 3), ([11, 20, 21, 22], 1), ([11, 20, 21, 22, 23], 2), ([21, 22, 23, 24], 1), ([0, 1, 2, 22, 24, 25], 3), ([11, 20, 25, 26], 1), ([0, 1, 2, 25, 26, 27], 3), ([11, 20, 25, 27, 28], 2), ([0, 1, 2, 25, 28, 29], 3), ([11, 20, 25, 27, 29, 30], 3), ([0, 1, 2, 25, 30, 31], 3), ([0, 1, 2, 29, 31, 32], 3), ([29, 31, 32, 33], 1), ([29, 31, 32, 33, 34], 2), ([32, 33, 34, 35], 1), ([0, 1, 2, 33, 35, 36], 3), ([0, 1, 2, 27, 36, 37], 3), ([27, 36, 37, 38], 1), ([27, 36, 37, 38, 39], 2), ([37, 38, 39, 40], 1), ([0, 1, 2, 38, 40, 41], 3), ([11, 20, 41, 42], 1), ([0, 1, 2, 41, 42, 43], 3), ([11, 20, 41, 43, 44], 2), ([0, 1, 2, 41, 44, 45], 3), ([11, 20, 41, 43, 45, 46], 3), ([0, 1, 2, 41, 46, 47], 3), ([0, 1, 2, 45, 47, 48], 3), ([45, 47, 48, 49], 1), ([45, 47, 48, 49, 50], 2), ([48, 49, 50, 51], 1), ([0, 1, 2, 49, 51, 52], 3), ([0, 1, 2, 43, 52, 53], 3), ([43, 52, 53, 54], 1), ([43, 52, 53, 54, 55], 2), ([53, 54, 55, 56], 1), ([0, 1, 2, 54, 56, 57], 3), ([0, 1, 2, 41, 57, 58], 3), ([41, 57, 58, 59], 1), ([41, 57, 58, 59, 60], 2), ([58, 59, 60, 61], 1), ([0, 1, 2, 59, 61, 62], 3), ([0, 1, 2, 41, 62, 63], 3), ([0, 1, 2, 62, 63, 64], 3)]
def lD : Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([0, 1, 2, 5, 6, 7], 3), ([3, 4, 7, 8], 1), ([0, 1, 2, 7, 8, 9], 3), ([0, 1, 2, 7, 9, 10], 3), ([7, 9, 10, 11], 1), ([7, 9, 10, 11, 12], 2), ([10, 11, 12, 13], 1), ([0, 1, 2, 11, 13, 14], 3), ([7, 9, 14, 15], 1), ([0, 1, 2, 14, 15, 16], 3), ([7, 9, 14, 16, 17], 2), ([0, 1, 2, 14, 17, 18], 3), ([7, 9, 14, 16, 18, 19], 3), ([0, 1, 2, 14, 19, 20], 3), ([0, 1, 2, 18, 20, 21], 3), ([18, 20, 21, 22], 1), ([18, 20, 21, 22, 23], 2), ([21, 22, 23, 24], 1), ([0, 1, 2, 22, 24, 25], 3), ([0, 1, 2, 16, 25, 26], 3), ([16, 25, 26, 27], 1), ([16, 25, 26, 27, 28], 2), ([26, 27, 28, 29], 1), ([0, 1, 2, 27, 29, 30], 3), ([16, 25, 30, 31], 1), ([0, 1, 2, 30, 31, 32], 3), ([16, 25, 30, 32, 33], 2), ([0, 1, 2, 30, 33, 34], 3), ([16, 25, 30, 32, 34, 35], 3), ([0, 1, 2, 30, 35, 36], 3), ([0, 1, 2, 34, 36, 37], 3), ([34, 36, 37, 38], 1), ([34, 36, 37, 38, 39], 2), ([37, 38, 39, 40], 1), ([0, 1, 2, 38, 40, 41], 3), ([0, 1, 2, 32, 41, 42], 3), ([32, 41, 42, 43], 1), ([32, 41, 42, 43, 44], 2), ([42, 43, 44, 45], 1), ([0, 1, 2, 43, 45, 46], 3), ([16, 25, 46, 47], 1), ([0, 1, 2, 46, 47, 48], 3), ([16, 25, 46, 48, 49], 2), ([0, 1, 2, 46, 49, 50], 3), ([16, 25, 46, 48, 50, 51], 3), ([0, 1, 2, 46, 51, 52], 3), ([0, 1, 2, 50, 52, 53], 3), ([50, 52, 53, 54], 1), ([50, 52, 53, 54, 55], 2), ([53, 54, 55, 56], 1), ([0, 1, 2, 54, 56, 57], 3), ([0, 1, 2, 48, 57, 58], 3), ([48, 57, 58, 59], 1), ([48, 57, 58, 59, 60], 2), ([58, 59, 60, 61], 1), ([0, 1, 2, 59, 61, 62], 3), ([0, 1, 2, 46, 62, 63], 3), ([46, 62, 63, 64], 1), ([46, 62, 63, 64, 65], 2), ([63, 64, 65, 66], 1), ([0, 1, 2, 64, 66, 67], 3), ([0, 1, 2, 46, 67, 68], 3), ([46, 67, 68, 69], 1)]
set_option Elab.async false
set_option profiler true
theorem b5 : epsStep 5 = base5 := by decide +kernel
def cnd (X : Pat) (m l : ℕ) : Pat :=
  let r := (X[m]?.getD ([],0)).1
  let a := r.getD 3 0
  let b := r.getD 4 0 - 4
  ((X.drop m).take l).map (mapRow fun y => if y < 3 then y else if y = a then 3 else y-b)
def sc (X : Pat) (m : ℕ) (ls : List ℕ) : Bool := ls.all fun l => match descF (cnd X m l) with
  | some w => (match w with | .seed => true | .move _ _ _ _ => true)
  | none => true
theorem S0 : sc lD 5 [59] = true := by decide +kernel
run_cmd Lean.logInfo "5 [59]"
theorem S1 : sc lD 5 [60] = true := by decide +kernel
run_cmd Lean.logInfo "5 [60]"
theorem S2 : sc lD 5 [50] = true := by decide +kernel
run_cmd Lean.logInfo "5 [50]"
theorem S3 : sc lD 5 [40] = true := by decide +kernel
run_cmd Lean.logInfo "5 [40]"
theorem S4 : sc lD 5 [30] = true := by decide +kernel
run_cmd Lean.logInfo "5 [30]"
theorem S5 : sc lD 5 [10] = true := by decide +kernel
run_cmd Lean.logInfo "5 [10]"
theorem S6 : sc lD 21 [40] = true := by decide +kernel
run_cmd Lean.logInfo "21 [40]"
theorem S7 : sc lD 21 [43] = true := by decide +kernel
run_cmd Lean.logInfo "21 [43]"
theorem S8 : sc lD 16 [40] = true := by decide +kernel
run_cmd Lean.logInfo "16 [40]"
theorem S9 : sc lD 32 [33] = true := by decide +kernel
run_cmd Lean.logInfo "32 [33]"
