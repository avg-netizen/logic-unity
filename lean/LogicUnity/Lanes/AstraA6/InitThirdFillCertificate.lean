import LogicUnity.Lanes.AstraA6.InitThirdCompletedFrame

/-! Exact consecutive singleton moves after the third full completion.
Only the finite reference chart is evaluated; relocation is symbolic. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private def fillTerms : List (Row × ℕ) := [
  (List.range' 133 257, 128),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 61++List.range' 261 129, 129),
  (List.range' 261 63++List.range' 327 63, 63),
  (List.range' 133 63++List.range' 327 63, 63),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 49++List.range' 327 63, 63),
  (List.range' 385 5, 2),
  (List.range' 133 127++List.range' 261 124++[387, 388, 389], 127),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 59++List.range' 261 124++[387, 388, 389], 127),
  (List.range' 261 61++List.range' 327 58++[387, 388, 389], 61),
  (List.range' 133 61++List.range' 327 58++[387, 388, 389], 61),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 47++List.range' 327 58++[387, 388, 389], 61),
  (List.range' 377 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 121++List.range' 261 116++[383, 384, 387, 388, 389], 121),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 53++List.range' 261 116++[383, 384, 387, 388, 389], 121),
  (List.range' 261 55++List.range' 327 50++[383, 384, 387, 388, 389], 55),
  (List.range' 133 55++List.range' 327 50++[383, 384, 387, 388, 389], 55),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 41++List.range' 327 50++[383, 384, 387, 388, 389], 55),
  (List.range' 369 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 113++List.range' 261 108++[383, 384, 387, 388, 389], 113),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 45++List.range' 261 108++[383, 384, 387, 388, 389], 113),
  (List.range' 261 47++List.range' 327 42++[383, 384, 387, 388, 389], 47),
  (List.range' 133 47++List.range' 327 42++[383, 384, 387, 388, 389], 47),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 33++List.range' 327 42++[383, 384, 387, 388, 389], 47),
  (List.range' 359 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 103++List.range' 261 98++[383, 384, 387, 388, 389], 103),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 35++List.range' 261 98++[383, 384, 387, 388, 389], 103),
  (List.range' 261 37++List.range' 327 32++[383, 384, 387, 388, 389], 37),
  (List.range' 133 37++List.range' 327 32++[383, 384, 387, 388, 389], 37),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 23++List.range' 327 32++[383, 384, 387, 388, 389], 37),
  (List.range' 347 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 91++List.range' 261 86++[383, 384, 387, 388, 389], 91),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 23++List.range' 261 86++[383, 384, 387, 388, 389], 91),
  (List.range' 261 25++List.range' 327 20++[383, 384, 387, 388, 389], 25),
  (List.range' 133 25++List.range' 327 20++[383, 384, 387, 388, 389], 25),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 11++List.range' 327 20++[383, 384, 387, 388, 389], 25),
  (List.range' 335 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 79++List.range' 261 74++[383, 384, 387, 388, 389], 79),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 11++List.range' 261 74++[383, 384, 387, 388, 389], 79),
  (List.range' 261 13++List.range' 327 8++[383, 384, 387, 388, 389], 13),
  (List.range' 133 13++List.range' 327 8++[383, 384, 387, 388, 389], 13),
  ([0, 1, 2, 3]++List.range' 5 9++List.range' 327 8++[383, 384, 387, 388, 389], 13),
  (List.range' 330 5++[383, 384, 387, 388, 389], 5),
  (List.range' 133 74++List.range' 261 69++[383, 384, 387, 388, 389], 74),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 6++List.range' 261 69++[383, 384, 387, 388, 389], 74),
  (List.range' 261 8++[327, 328, 329, 383, 384, 387, 388, 389], 8),
  (List.range' 133 8++[327, 328, 329, 383, 384, 387, 388, 389], 8),
  ([0, 1, 2, 3, 5, 6, 7, 8, 327, 328, 329, 383, 384, 387, 388, 389], 8)]


def fillTerm (i : ℕ) : Row × ℕ := fillTerms.getD i ([],0)

def initThirdFillState (n i : ℕ) : Pat :=
  thirdGapFrame n (thirdFill 0)++[mapRow (thirdGapMap n) (fillTerm i)]

theorem fill_start : fillTerm 0=thirdFillTerminal 0 := by decide

def fillCert (i : ℕ) : Prop :=
  let P := thirdGapRef++thirdFill 0
  let t := fillTerm i
  let s := fillTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (fillCert i) := by unfold fillCert; infer_instance

end LogicUnity.Lanes.AstraA6
