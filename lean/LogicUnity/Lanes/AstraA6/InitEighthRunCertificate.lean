import LogicUnity.Lanes.AstraA6.InitSixGapTrace
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

/-! Numeric reference terms for the next stable six-cut stretch.
The separate interval witnesses check their actual raw steps. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def eighthRunTerm : ℕ → Row × ℕ
  | 0 => ((List.range' 577 4++List.range' 639 4),4)
  | 1 => ((List.range' 389 66++(List.range' 515 62++List.range' 639 4)),66)
  | 2 => ((List.range' 261 66++(List.range' 515 62++List.range' 639 4)),66)
  | 3 => ((List.range' 133 66++(List.range' 515 62++List.range' 639 4)),66)
  | 4 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 52++(List.range' 515 62++List.range' 639 4)))),66)
  | 5 => ((List.range' 571 4++List.range' 639 4),4)
  | 6 => ((List.range' 389 60++(List.range' 515 56++List.range' 639 4)),60)
  | 7 => ((List.range' 261 60++(List.range' 515 56++List.range' 639 4)),60)
  | 8 => ((List.range' 133 60++(List.range' 515 56++List.range' 639 4)),60)
  | 9 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 46++(List.range' 515 56++List.range' 639 4)))),60)
  | 10 => ((List.range' 565 4++List.range' 639 4),4)
  | 11 => ((List.range' 389 54++(List.range' 515 50++List.range' 639 4)),54)
  | 12 => ((List.range' 261 54++(List.range' 515 50++List.range' 639 4)),54)
  | 13 => ((List.range' 133 54++(List.range' 515 50++List.range' 639 4)),54)
  | 14 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 40++(List.range' 515 50++List.range' 639 4)))),54)
  | 15 => ((List.range' 557 4++List.range' 639 4),4)
  | 16 => ((List.range' 389 46++(List.range' 515 42++List.range' 639 4)),46)
  | 17 => ((List.range' 261 46++(List.range' 515 42++List.range' 639 4)),46)
  | 18 => ((List.range' 133 46++(List.range' 515 42++List.range' 639 4)),46)
  | 19 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 32++(List.range' 515 42++List.range' 639 4)))),46)
  | 20 => ((List.range' 547 4++List.range' 639 4),4)
  | 21 => ((List.range' 389 36++(List.range' 515 32++List.range' 639 4)),36)
  | 22 => ((List.range' 261 36++(List.range' 515 32++List.range' 639 4)),36)
  | 23 => ((List.range' 133 36++(List.range' 515 32++List.range' 639 4)),36)
  | 24 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++(List.range' 515 32++List.range' 639 4)))),36)
  | 25 => ((List.range' 535 4++List.range' 639 4),4)
  | 26 => ((List.range' 389 24++(List.range' 515 20++List.range' 639 4)),24)
  | 27 => ((List.range' 261 24++(List.range' 515 20++List.range' 639 4)),24)
  | 28 => ((List.range' 133 24++(List.range' 515 20++List.range' 639 4)),24)
  | 29 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 10++(List.range' 515 20++List.range' 639 4)))),24)
  | 30 => ((List.range' 523 4++List.range' 639 4),4)
  | 31 => ((List.range' 389 12++(List.range' 515 8++List.range' 639 4)),12)
  | 32 => ((List.range' 261 12++(List.range' 515 8++List.range' 639 4)),12)
  | 33 => ((List.range' 133 12++(List.range' 515 8++List.range' 639 4)),12)
  | 34 => ((List.range' 0 4++(List.range' 5 8++(List.range' 515 8++List.range' 639 4))),12)
  | 35 => ((List.range' 518 4++List.range' 639 4),4)
  | 36 => ((List.range' 389 7++(List.range' 515 3++List.range' 639 4)),7)
  | 37 => ((List.range' 261 7++(List.range' 515 3++List.range' 639 4)),7)
  | 38 => ((List.range' 133 7++(List.range' 515 3++List.range' 639 4)),7)
  | 39 => ((List.range' 0 4++(List.range' 5 3++(List.range' 515 3++List.range' 639 4))),7)
  | _=> ([],0)

def eighthRunCert (i : ℕ) : Prop :=
  let P := sixthGapRef
  let t := eighthRunTerm i
  let s := eighthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (eighthRunCert i) := by unfold eighthRunCert; infer_instance


end LogicUnity.Lanes.AstraA6
