import LogicUnity.Lanes.AstraA6.InitFiveGapTrace

/-! The 31 singleton moves after the fifth width cut.
All five cuts are guarded for arbitrary positive-child width. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def sixthRunTerms : List (Row × ℕ) := [
  ([451, 452, 453, 454, 515, 516, 517, 518], 4),
  (List.range' 261 66++List.range' 389 62++[515, 516, 517, 518], 66),
  (List.range' 133 66++List.range' 389 62++[515, 516, 517, 518], 66),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 52++List.range' 389 62++[515, 516, 517, 518], 66),
  ([445, 446, 447, 448, 515, 516, 517, 518], 4),
  (List.range' 261 60++List.range' 389 56++[515, 516, 517, 518], 60),
  (List.range' 133 60++List.range' 389 56++[515, 516, 517, 518], 60),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 46++List.range' 389 56++[515, 516, 517, 518], 60),
  ([439, 440, 441, 442, 515, 516, 517, 518], 4),
  (List.range' 261 54++List.range' 389 50++[515, 516, 517, 518], 54),
  (List.range' 133 54++List.range' 389 50++[515, 516, 517, 518], 54),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 40++List.range' 389 50++[515, 516, 517, 518], 54),
  ([431, 432, 433, 434, 515, 516, 517, 518], 4),
  (List.range' 261 46++List.range' 389 42++[515, 516, 517, 518], 46),
  (List.range' 133 46++List.range' 389 42++[515, 516, 517, 518], 46),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 32++List.range' 389 42++[515, 516, 517, 518], 46),
  ([421, 422, 423, 424, 515, 516, 517, 518], 4),
  (List.range' 261 36++List.range' 389 32++[515, 516, 517, 518], 36),
  (List.range' 133 36++List.range' 389 32++[515, 516, 517, 518], 36),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 22++List.range' 389 32++[515, 516, 517, 518], 36),
  ([409, 410, 411, 412, 515, 516, 517, 518], 4),
  (List.range' 261 24++List.range' 389 20++[515, 516, 517, 518], 24),
  (List.range' 133 24++List.range' 389 20++[515, 516, 517, 518], 24),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 10++List.range' 389 20++[515, 516, 517, 518], 24),
  ([397, 398, 399, 400, 515, 516, 517, 518], 4),
  (List.range' 261 12++List.range' 389 8++[515, 516, 517, 518], 12),
  (List.range' 133 12++List.range' 389 8++[515, 516, 517, 518], 12),
  ([0, 1, 2, 3]++List.range' 5 8++List.range' 389 8++[515, 516, 517, 518], 12),
  ([392, 393, 394, 395, 515, 516, 517, 518], 4),
  (List.range' 261 7++[389, 390, 391, 515, 516, 517, 518], 7),
  (List.range' 133 7++[389, 390, 391, 515, 516, 517, 518], 7),
  ([0, 1, 2, 3, 5, 6, 7, 389, 390, 391, 515, 516, 517, 518], 7)]

def sixthRunTerm (i : ℕ) : Row × ℕ := sixthRunTerms.getD i ([],0)
def sixthRunState (n i : ℕ) : Pat :=
  fifthGapFrame n []++[mapRow (fifthGapMap n) (sixthRunTerm i)]

theorem sixth_run_start : sixthRunTerm 0=sixthSeed := by decide

def sixthRunCert (i : ℕ) : Prop :=
  let P := fifthGapRef
  let t := sixthRunTerm i
  let s := sixthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (sixthRunCert i) := by unfold sixthRunCert; infer_instance

end LogicUnity.Lanes.AstraA6
