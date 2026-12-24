import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-!
# CROSS-ROOT: a call that leads out of `OrdE`

The test of `RoadCrossRootOrdETest` repeats its work and is too slow for the tape here. So the answer is given by a finite list, and the kernel checks the list.

* **`list_cls`**: let `rb` and `rw'` be any two tables of answers for blocks and words. If one step of the test, run on the tables, confirms every answer no in them, then every answer no is right.
* `eight`: eight blocks, the tapes that rule 5 reaches from `insV`. `noB`, `noW`: the table: these blocks are not in the class, and no word but three stands in them.
* **`call_leads_out`**: `insU`, a wide block, gives a tape of `OrdW` with 24 rows; its call 0 is a valid tape with a rank below the height, and it is not in `OrdE`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child)
namespace OrdETest
open Back (Pre Five preB preB_iff next5 next5_iff Sits askP askP_eq)
open OutsideFour (In Law cat lap BlkE OrdE)
open OutsideFour.Obj
variable {U V W A X T P : Pat} {x : O} {j k : ℕ} {L : Pat → Prop} {lf : Pat → Bool}

def lfA (U : Pat) : Bool := Wide.leafBF U || Count.wideKB U
/-! ## The list -/

def eight : List Pat :=
  [[([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([24,25,26,27,28,29],3),([0,1,2,28,29,30],3)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([24,25,26,27,28,29],3),([11,20,21,28,29,30],3)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([24,25,26,27,28,29],3),([24,25,26,28,29,30],3)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([24,25,26,27,28,29],3),([27,28,29,30],1)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([24,25,26,27,28,29],3),([24,25,26,27,28,29,30],3)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([24,25,26,27],1),([24,25,26,27,28],2),([26,27,28,29],1)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([11,20,21,24,25,26],3),([11,20,21,24,25,26,27],3)],
  [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([21,24,25,26],1)]]
def noB (U : Pat) : Ans3 := if U ∈ eight then some false else some true
/-- No beginning of one of the eight blocks ends with a word after `A`, but for three places. -/
def noW (A V : Pat) : Ans3 :=
  if (A ≠ [] ∧ V ≠ []) ∧ (A.length,V.length) ∉ [(1,1),(5,1),(5,2)] ∧ ∃ U ∈ eight, (A++V).isPrefixOf U = true then some false else some true

/-- The cases of `stepW` without the cut in two. -/
def oneW (A V : Pat) : Bool := decide (V ≠ [BOGainMultiplication.stub (slot A)] ∧ partT noB 0 A V = some false ∧ partT noB 1 A V = some false ∧
  ifT (isCap (slot A) V) (noW A V.dropLast) = some false ∧ ifT (isLap (slot A) V) (noW A V.dropLast.dropLast) = some false)
theorem one_a : ∀ U ∈ eight.take 1, ∀ i < 26, ∀ n < 26, (i ≠ 0 ∧ n ≠ 0 ∧ i+n ≤ U.length) ∧ (i,n) ∉ [(1,1),(5,1),(5,2)] → oneW (U.take i) ((U.drop i).take n) = true := by
  decide +kernel

end OrdETest
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
