import LogicUnity.Lanes.AstraA6.InitFourGapTrace

/-! The 23 transient singleton moves after the fourth gap copy.
The wider children use the same four cuts on this finite chart. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def fifthRunTerms : List (Row × ℕ) := [
  ([323, 324, 325, 326, 389, 390, 391, 392], 4),
  (List.range' 133 66++List.range' 261 62++[389, 390, 391, 392], 66),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 52++List.range' 261 62++[389, 390, 391, 392], 66),
  ([317, 318, 319, 320, 389, 390, 391, 392], 4),
  (List.range' 133 60++List.range' 261 56++[389, 390, 391, 392], 60),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 46++List.range' 261 56++[389, 390, 391, 392], 60),
  ([311, 312, 313, 314, 389, 390, 391, 392], 4),
  (List.range' 133 54++List.range' 261 50++[389, 390, 391, 392], 54),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 40++List.range' 261 50++[389, 390, 391, 392], 54),
  ([303, 304, 305, 306, 389, 390, 391, 392], 4),
  (List.range' 133 46++List.range' 261 42++[389, 390, 391, 392], 46),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 32++List.range' 261 42++[389, 390, 391, 392], 46),
  ([293, 294, 295, 296, 389, 390, 391, 392], 4),
  (List.range' 133 36++List.range' 261 32++[389, 390, 391, 392], 36),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 22++List.range' 261 32++[389, 390, 391, 392], 36),
  ([281, 282, 283, 284, 389, 390, 391, 392], 4),
  (List.range' 133 24++List.range' 261 20++[389, 390, 391, 392], 24),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 10++List.range' 261 20++[389, 390, 391, 392], 24),
  ([269, 270, 271, 272, 389, 390, 391, 392], 4),
  (List.range' 133 12++List.range' 261 8++[389, 390, 391, 392], 12),
  ([0, 1, 2, 3]++List.range' 5 8++List.range' 261 8++[389, 390, 391, 392], 12),
  ([264, 265, 266, 267, 389, 390, 391, 392], 4),
  (List.range' 133 7++[261, 262, 263, 389, 390, 391, 392], 7),
  ([0, 1, 2, 3, 5, 6, 7, 261, 262, 263, 389, 390, 391, 392], 7)]

def fifthRunTerm (i : ℕ) : Row × ℕ := fifthRunTerms.getD i ([],0)
def fifthRunState (n i : ℕ) : Pat :=
  fourthGapFrame n []++[mapRow (fourthGapMap n) (fifthRunTerm i)]

theorem fifth_run_start : fifthRunTerm 0=fifthSeed := by decide

def fifthRunCert (i : ℕ) : Prop :=
  let P := fourthGapRef++[]
  let t := fifthRunTerm i
  let s := fifthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (fifthRunCert i) := by unfold fifthRunCert; infer_instance

end LogicUnity.Lanes.AstraA6
