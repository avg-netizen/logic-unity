import LogicUnity.Lanes.AstraA6.InitFourthCompletedFrame

/-! The 87 transient singleton moves after the two-entry completion.
The wider children use the same three cuts on this finite chart. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def fourthRunTerms : List (Row × ℕ) := [
  (List.range' 383 9, 4),
  (List.range' 133 127++List.range' 261 122++List.range' 387 5, 127),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 59++List.range' 261 122++List.range' 387 5, 127),
  (List.range' 261 61++List.range' 327 56++List.range' 387 5, 61),
  (List.range' 133 61++List.range' 327 56++List.range' 387 5, 61),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 47++List.range' 327 56++List.range' 387 5, 61),
  (List.range' 377 5++List.range' 387 5, 5),
  (List.range' 133 121++List.range' 261 116++List.range' 387 5, 121),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 53++List.range' 261 116++List.range' 387 5, 121),
  (List.range' 261 55++List.range' 327 50++List.range' 387 5, 55),
  (List.range' 133 55++List.range' 327 50++List.range' 387 5, 55),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 41++List.range' 327 50++List.range' 387 5, 55),
  (List.range' 369 5++List.range' 387 5, 5),
  (List.range' 133 113++List.range' 261 108++List.range' 387 5, 113),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 45++List.range' 261 108++List.range' 387 5, 113),
  (List.range' 261 47++List.range' 327 42++List.range' 387 5, 47),
  (List.range' 133 47++List.range' 327 42++List.range' 387 5, 47),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 33++List.range' 327 42++List.range' 387 5, 47),
  (List.range' 359 5++List.range' 387 5, 5),
  (List.range' 133 103++List.range' 261 98++List.range' 387 5, 103),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 35++List.range' 261 98++List.range' 387 5, 103),
  (List.range' 261 37++List.range' 327 32++List.range' 387 5, 37),
  (List.range' 133 37++List.range' 327 32++List.range' 387 5, 37),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 23++List.range' 327 32++List.range' 387 5, 37),
  (List.range' 347 5++List.range' 387 5, 5),
  (List.range' 133 91++List.range' 261 86++List.range' 387 5, 91),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 23++List.range' 261 86++List.range' 387 5, 91),
  (List.range' 261 25++List.range' 327 20++List.range' 387 5, 25),
  (List.range' 133 25++List.range' 327 20++List.range' 387 5, 25),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 11++List.range' 327 20++List.range' 387 5, 25),
  (List.range' 335 5++List.range' 387 5, 5),
  (List.range' 133 79++List.range' 261 74++List.range' 387 5, 79),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 11++List.range' 261 74++List.range' 387 5, 79),
  (List.range' 261 13++List.range' 327 8++List.range' 387 5, 13),
  (List.range' 133 13++List.range' 327 8++List.range' 387 5, 13),
  ([0, 1, 2, 3]++List.range' 5 9++List.range' 327 8++List.range' 387 5, 13),
  (List.range' 330 5++List.range' 387 5, 5),
  (List.range' 133 74++List.range' 261 69++List.range' 387 5, 74),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 6++List.range' 261 69++List.range' 387 5, 74),
  (List.range' 261 8++[327, 328, 329]++List.range' 387 5, 8),
  (List.range' 133 8++[327, 328, 329]++List.range' 387 5, 8),
  ([0, 1, 2, 3, 5, 6, 7, 8, 327, 328, 329]++List.range' 387 5, 8),
  (List.range' 387 5, 2),
  ([383, 384, 385, 389, 390, 391], 3),
  (List.range' 133 125++List.range' 261 122++[389, 390, 391], 125),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 57++List.range' 261 122++[389, 390, 391], 125),
  (List.range' 261 59++List.range' 327 56++[389, 390, 391], 59),
  (List.range' 133 59++List.range' 327 56++[389, 390, 391], 59),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 45++List.range' 327 56++[389, 390, 391], 59),
  ([377, 378, 379, 389, 390, 391], 3),
  (List.range' 133 119++List.range' 261 116++[389, 390, 391], 119),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 51++List.range' 261 116++[389, 390, 391], 119),
  (List.range' 261 53++List.range' 327 50++[389, 390, 391], 53),
  (List.range' 133 53++List.range' 327 50++[389, 390, 391], 53),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 39++List.range' 327 50++[389, 390, 391], 53),
  ([369, 370, 371, 389, 390, 391], 3),
  (List.range' 133 111++List.range' 261 108++[389, 390, 391], 111),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 43++List.range' 261 108++[389, 390, 391], 111),
  (List.range' 261 45++List.range' 327 42++[389, 390, 391], 45),
  (List.range' 133 45++List.range' 327 42++[389, 390, 391], 45),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 31++List.range' 327 42++[389, 390, 391], 45),
  ([359, 360, 361, 389, 390, 391], 3),
  (List.range' 133 101++List.range' 261 98++[389, 390, 391], 101),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 33++List.range' 261 98++[389, 390, 391], 101),
  (List.range' 261 35++List.range' 327 32++[389, 390, 391], 35),
  (List.range' 133 35++List.range' 327 32++[389, 390, 391], 35),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 21++List.range' 327 32++[389, 390, 391], 35),
  ([347, 348, 349, 389, 390, 391], 3),
  (List.range' 133 89++List.range' 261 86++[389, 390, 391], 89),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 21++List.range' 261 86++[389, 390, 391], 89),
  (List.range' 261 23++List.range' 327 20++[389, 390, 391], 23),
  (List.range' 133 23++List.range' 327 20++[389, 390, 391], 23),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 9++List.range' 327 20++[389, 390, 391], 23),
  ([335, 336, 337, 389, 390, 391], 3),
  (List.range' 133 77++List.range' 261 74++[389, 390, 391], 77),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 9++List.range' 261 74++[389, 390, 391], 77),
  (List.range' 261 11++List.range' 327 8++[389, 390, 391], 11),
  (List.range' 133 11++List.range' 327 8++[389, 390, 391], 11),
  ([0, 1, 2, 3]++List.range' 5 7++List.range' 327 8++[389, 390, 391], 11),
  ([330, 331, 332, 389, 390, 391], 3),
  (List.range' 133 72++List.range' 261 69++[389, 390, 391], 72),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71, 72, 73, 74]++List.range' 261 69++[389, 390, 391], 72),
  (List.range' 261 6++[327, 328, 329, 389, 390, 391], 6),
  (List.range' 133 6++[327, 328, 329, 389, 390, 391], 6),
  ([0, 1, 2, 3, 5, 6, 327, 328, 329, 389, 390, 391], 6),
  ([327, 328, 329, 389, 390, 391], 3),
  (List.range' 133 69++List.range' 261 66++[389, 390, 391], 69),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71]++List.range' 261 66++[389, 390, 391], 69)]

def fourthRunTerm (i : ℕ) : Row × ℕ := fourthRunTerms.getD i ([],0)
def fourthRefTail : Pat := thirdFill 0++fourthAddedRows
def fourthRunState (n i : ℕ) : Pat :=
  thirdGapFrame n fourthRefTail++[mapRow (thirdGapMap n) (fourthRunTerm i)]

theorem fourth_run_start : fourthRunTerm 0=fourthCompletedTail := by decide

def fourthRunCert (i : ℕ) : Prop :=
  let P := thirdGapRef++fourthRefTail
  let t := fourthRunTerm i
  let s := fourthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (fourthRunCert i) := by unfold fourthRunCert; infer_instance

end LogicUnity.Lanes.AstraA6
