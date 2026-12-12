import LogicUnity.Lanes.AstraA6.InitSevenGapTrace
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

/-! Reference terms during the fixed seventh-gap prefix. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

def tenthRunTerm : ℕ → Row × ℕ
  | 0 => ((List.range' 701 4++List.range' 761 4),4)
  | 1 => ((List.range' 515 66++(List.range' 639 62++List.range' 761 4)),66)
  | 2 => ((List.range' 389 66++(List.range' 639 62++List.range' 761 4)),66)
  | 3 => ((List.range' 261 66++(List.range' 639 62++List.range' 761 4)),66)
  | 4 => ((List.range' 133 66++(List.range' 639 62++List.range' 761 4)),66)
  | 5 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 52++(List.range' 639 62++List.range' 761 4)))),66)
  | 6 => ((List.range' 695 4++List.range' 761 4),4)
  | 7 => ((List.range' 515 60++(List.range' 639 56++List.range' 761 4)),60)
  | 8 => ((List.range' 389 60++(List.range' 639 56++List.range' 761 4)),60)
  | 9 => ((List.range' 261 60++(List.range' 639 56++List.range' 761 4)),60)
  | 10 => ((List.range' 133 60++(List.range' 639 56++List.range' 761 4)),60)
  | 11 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 46++(List.range' 639 56++List.range' 761 4)))),60)
  | 12 => ((List.range' 689 4++List.range' 761 4),4)
  | 13 => ((List.range' 515 54++(List.range' 639 50++List.range' 761 4)),54)
  | 14 => ((List.range' 389 54++(List.range' 639 50++List.range' 761 4)),54)
  | 15 => ((List.range' 261 54++(List.range' 639 50++List.range' 761 4)),54)
  | 16 => ((List.range' 133 54++(List.range' 639 50++List.range' 761 4)),54)
  | 17 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 40++(List.range' 639 50++List.range' 761 4)))),54)
  | 18 => ((List.range' 681 4++List.range' 761 4),4)
  | 19 => ((List.range' 515 46++(List.range' 639 42++List.range' 761 4)),46)
  | 20 => ((List.range' 389 46++(List.range' 639 42++List.range' 761 4)),46)
  | 21 => ((List.range' 261 46++(List.range' 639 42++List.range' 761 4)),46)
  | 22 => ((List.range' 133 46++(List.range' 639 42++List.range' 761 4)),46)
  | 23 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 32++(List.range' 639 42++List.range' 761 4)))),46)
  | 24 => ((List.range' 671 4++List.range' 761 4),4)
  | 25 => ((List.range' 515 36++(List.range' 639 32++List.range' 761 4)),36)
  | 26 => ((List.range' 389 36++(List.range' 639 32++List.range' 761 4)),36)
  | 27 => ((List.range' 261 36++(List.range' 639 32++List.range' 761 4)),36)
  | 28 => ((List.range' 133 36++(List.range' 639 32++List.range' 761 4)),36)
  | 29 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++(List.range' 639 32++List.range' 761 4)))),36)
  | 30 => ((List.range' 659 4++List.range' 761 4),4)
  | 31 => ((List.range' 515 24++(List.range' 639 20++List.range' 761 4)),24)
  | 32 => ((List.range' 389 24++(List.range' 639 20++List.range' 761 4)),24)
  | 33 => ((List.range' 261 24++(List.range' 639 20++List.range' 761 4)),24)
  | 34 => ((List.range' 133 24++(List.range' 639 20++List.range' 761 4)),24)
  | 35 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 10++(List.range' 639 20++List.range' 761 4)))),24)
  | 36 => ((List.range' 647 4++List.range' 761 4),4)
  | 37 => ((List.range' 515 12++(List.range' 639 8++List.range' 761 4)),12)
  | 38 => ((List.range' 389 12++(List.range' 639 8++List.range' 761 4)),12)
  | 39 => ((List.range' 261 12++(List.range' 639 8++List.range' 761 4)),12)
  | 40 => ((List.range' 133 12++(List.range' 639 8++List.range' 761 4)),12)
  | 41 => ((List.range' 0 4++(List.range' 5 8++(List.range' 639 8++List.range' 761 4))),12)
  | 42 => ((List.range' 642 4++List.range' 761 4),4)
  | 43 => ((List.range' 515 7++(List.range' 639 3++List.range' 761 4)),7)
  | 44 => ((List.range' 389 7++(List.range' 639 3++List.range' 761 4)),7)
  | 45 => ((List.range' 261 7++(List.range' 639 3++List.range' 761 4)),7)
  | 46 => ((List.range' 133 7++(List.range' 639 3++List.range' 761 4)),7)
  | 47 => ((List.range' 0 4++(List.range' 5 3++(List.range' 639 3++List.range' 761 4))),7)
  | _=> ([],0)

def tenthRunCert (i : ℕ) : Prop :=
  let P := seventhGapRef
  let t := tenthRunTerm i
  let s := tenthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (tenthRunCert i) := by unfold tenthRunCert; infer_instance


end LogicUnity.Lanes.AstraA6
