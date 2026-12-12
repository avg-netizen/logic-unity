import LogicUnity.Lanes.AstraA6.InitFifthCompletedFrame

/-! The 60 transient singleton moves after the fifth completion.
The wider children use the same four cuts on this finite chart. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def fifthFillTerms : List (Row × ℕ) := [
  (List.range' 261 257, 128),
  ([511, 512, 513, 515, 516, 517], 3),
  (List.range' 261 125++List.range' 389 122++[515, 516, 517], 125),
  (List.range' 133 125++List.range' 389 122++[515, 516, 517], 125),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 57++List.range' 389 122++[515, 516, 517], 125),
  (List.range' 389 59++List.range' 455 56++[515, 516, 517], 59),
  (List.range' 261 59++List.range' 455 56++[515, 516, 517], 59),
  (List.range' 133 59++List.range' 455 56++[515, 516, 517], 59),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 45++List.range' 455 56++[515, 516, 517], 59),
  ([505, 506, 507, 515, 516, 517], 3),
  (List.range' 261 119++List.range' 389 116++[515, 516, 517], 119),
  (List.range' 133 119++List.range' 389 116++[515, 516, 517], 119),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 51++List.range' 389 116++[515, 516, 517], 119),
  (List.range' 389 53++List.range' 455 50++[515, 516, 517], 53),
  (List.range' 261 53++List.range' 455 50++[515, 516, 517], 53),
  (List.range' 133 53++List.range' 455 50++[515, 516, 517], 53),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 39++List.range' 455 50++[515, 516, 517], 53),
  ([497, 498, 499, 515, 516, 517], 3),
  (List.range' 261 111++List.range' 389 108++[515, 516, 517], 111),
  (List.range' 133 111++List.range' 389 108++[515, 516, 517], 111),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 43++List.range' 389 108++[515, 516, 517], 111),
  (List.range' 389 45++List.range' 455 42++[515, 516, 517], 45),
  (List.range' 261 45++List.range' 455 42++[515, 516, 517], 45),
  (List.range' 133 45++List.range' 455 42++[515, 516, 517], 45),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 31++List.range' 455 42++[515, 516, 517], 45),
  ([487, 488, 489, 515, 516, 517], 3),
  (List.range' 261 101++List.range' 389 98++[515, 516, 517], 101),
  (List.range' 133 101++List.range' 389 98++[515, 516, 517], 101),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 33++List.range' 389 98++[515, 516, 517], 101),
  (List.range' 389 35++List.range' 455 32++[515, 516, 517], 35),
  (List.range' 261 35++List.range' 455 32++[515, 516, 517], 35),
  (List.range' 133 35++List.range' 455 32++[515, 516, 517], 35),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 21++List.range' 455 32++[515, 516, 517], 35),
  ([475, 476, 477, 515, 516, 517], 3),
  (List.range' 261 89++List.range' 389 86++[515, 516, 517], 89),
  (List.range' 133 89++List.range' 389 86++[515, 516, 517], 89),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 21++List.range' 389 86++[515, 516, 517], 89),
  (List.range' 389 23++List.range' 455 20++[515, 516, 517], 23),
  (List.range' 261 23++List.range' 455 20++[515, 516, 517], 23),
  (List.range' 133 23++List.range' 455 20++[515, 516, 517], 23),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 9++List.range' 455 20++[515, 516, 517], 23),
  ([463, 464, 465, 515, 516, 517], 3),
  (List.range' 261 77++List.range' 389 74++[515, 516, 517], 77),
  (List.range' 133 77++List.range' 389 74++[515, 516, 517], 77),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 9++List.range' 389 74++[515, 516, 517], 77),
  (List.range' 389 11++List.range' 455 8++[515, 516, 517], 11),
  (List.range' 261 11++List.range' 455 8++[515, 516, 517], 11),
  (List.range' 133 11++List.range' 455 8++[515, 516, 517], 11),
  ([0, 1, 2, 3]++List.range' 5 7++List.range' 455 8++[515, 516, 517], 11),
  ([458, 459, 460, 515, 516, 517], 3),
  (List.range' 261 72++List.range' 389 69++[515, 516, 517], 72),
  (List.range' 133 72++List.range' 389 69++[515, 516, 517], 72),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71, 72, 73, 74]++List.range' 389 69++[515, 516, 517], 72),
  (List.range' 389 6++[455, 456, 457, 515, 516, 517], 6),
  (List.range' 261 6++[455, 456, 457, 515, 516, 517], 6),
  (List.range' 133 6++[455, 456, 457, 515, 516, 517], 6),
  ([0, 1, 2, 3, 5, 6, 455, 456, 457, 515, 516, 517], 6),
  ([455, 456, 457, 515, 516, 517], 3),
  (List.range' 261 69++List.range' 389 66++[515, 516, 517], 69),
  (List.range' 133 69++List.range' 389 66++[515, 516, 517], 69),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71]++List.range' 389 66++[515, 516, 517], 69)]

def fifthFillTerm (i : ℕ) : Row × ℕ := fifthFillTerms.getD i ([],0)
def fifthFillState (n i : ℕ) : Pat :=
  fourthGapFrame n (fifthFill 0)++[mapRow (fourthGapMap n) (fifthFillTerm i)]

theorem fifth_fill_start : fifthFillTerm 0=fifthFillTerminal 0 := by decide

def fifthFillCert (i : ℕ) : Prop :=
  let P := fourthGapRef++fifthFill 0
  let t := fifthFillTerm i
  let s := fifthFillTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (fifthFillCert i) := by unfold fifthFillCert; infer_instance

end LogicUnity.Lanes.AstraA6
