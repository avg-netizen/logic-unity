import LogicUnity.Lanes.AstraA6.InitSeventhCompletedFrame
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

/-! Numeric reference terms for the next stable six-cut stretch.
The separate interval witnesses check their actual raw steps. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def ninthRunTerm : ℕ → Row × ℕ
  | 0 => (List.range' 515 249,124)
  | 1 => ((List.range' 389 125++List.range' 639 125),125)
  | 2 => ((List.range' 261 125++List.range' 639 125),125)
  | 3 => ((List.range' 133 125++List.range' 639 125),125)
  | 4 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 125)))),125)
  | 5 => ((List.range' 639 59++List.range' 705 59),59)
  | 6 => ((List.range' 515 59++List.range' 705 59),59)
  | 7 => ((List.range' 389 59++List.range' 705 59),59)
  | 8 => ((List.range' 261 59++List.range' 705 59),59)
  | 9 => ((List.range' 133 59++List.range' 705 59),59)
  | 10 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++List.range' 705 59))),59)
  | 11 => ((List.range' 755 3++List.range' 761 3),3)
  | 12 => ((List.range' 515 119++(List.range' 639 116++List.range' 761 3)),119)
  | 13 => ((List.range' 389 119++(List.range' 639 116++List.range' 761 3)),119)
  | 14 => ((List.range' 261 119++(List.range' 639 116++List.range' 761 3)),119)
  | 15 => ((List.range' 133 119++(List.range' 639 116++List.range' 761 3)),119)
  | 16 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 51++(List.range' 639 116++List.range' 761 3))))),119)
  | 17 => ((List.range' 639 53++(List.range' 705 50++List.range' 761 3)),53)
  | 18 => ((List.range' 515 53++(List.range' 705 50++List.range' 761 3)),53)
  | 19 => ((List.range' 389 53++(List.range' 705 50++List.range' 761 3)),53)
  | 20 => ((List.range' 261 53++(List.range' 705 50++List.range' 761 3)),53)
  | 21 => ((List.range' 133 53++(List.range' 705 50++List.range' 761 3)),53)
  | 22 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 705 50++List.range' 761 3)))),53)
  | 23 => ((List.range' 747 3++List.range' 761 3),3)
  | 24 => ((List.range' 515 111++(List.range' 639 108++List.range' 761 3)),111)
  | 25 => ((List.range' 389 111++(List.range' 639 108++List.range' 761 3)),111)
  | 26 => ((List.range' 261 111++(List.range' 639 108++List.range' 761 3)),111)
  | 27 => ((List.range' 133 111++(List.range' 639 108++List.range' 761 3)),111)
  | 28 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 43++(List.range' 639 108++List.range' 761 3))))),111)
  | 29 => ((List.range' 639 45++(List.range' 705 42++List.range' 761 3)),45)
  | 30 => ((List.range' 515 45++(List.range' 705 42++List.range' 761 3)),45)
  | 31 => ((List.range' 389 45++(List.range' 705 42++List.range' 761 3)),45)
  | 32 => ((List.range' 261 45++(List.range' 705 42++List.range' 761 3)),45)
  | 33 => ((List.range' 133 45++(List.range' 705 42++List.range' 761 3)),45)
  | 34 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 31++(List.range' 705 42++List.range' 761 3)))),45)
  | 35 => ((List.range' 737 3++List.range' 761 3),3)
  | 36 => ((List.range' 515 101++(List.range' 639 98++List.range' 761 3)),101)
  | 37 => ((List.range' 389 101++(List.range' 639 98++List.range' 761 3)),101)
  | 38 => ((List.range' 261 101++(List.range' 639 98++List.range' 761 3)),101)
  | 39 => ((List.range' 133 101++(List.range' 639 98++List.range' 761 3)),101)
  | 40 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 33++(List.range' 639 98++List.range' 761 3))))),101)
  | 41 => ((List.range' 639 35++(List.range' 705 32++List.range' 761 3)),35)
  | 42 => ((List.range' 515 35++(List.range' 705 32++List.range' 761 3)),35)
  | 43 => ((List.range' 389 35++(List.range' 705 32++List.range' 761 3)),35)
  | 44 => ((List.range' 261 35++(List.range' 705 32++List.range' 761 3)),35)
  | 45 => ((List.range' 133 35++(List.range' 705 32++List.range' 761 3)),35)
  | 46 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 21++(List.range' 705 32++List.range' 761 3)))),35)
  | 47 => ((List.range' 725 3++List.range' 761 3),3)
  | 48 => ((List.range' 515 89++(List.range' 639 86++List.range' 761 3)),89)
  | 49 => ((List.range' 389 89++(List.range' 639 86++List.range' 761 3)),89)
  | 50 => ((List.range' 261 89++(List.range' 639 86++List.range' 761 3)),89)
  | 51 => ((List.range' 133 89++(List.range' 639 86++List.range' 761 3)),89)
  | 52 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++(List.range' 639 86++List.range' 761 3))))),89)
  | 53 => ((List.range' 639 23++(List.range' 705 20++List.range' 761 3)),23)
  | 54 => ((List.range' 515 23++(List.range' 705 20++List.range' 761 3)),23)
  | 55 => ((List.range' 389 23++(List.range' 705 20++List.range' 761 3)),23)
  | 56 => ((List.range' 261 23++(List.range' 705 20++List.range' 761 3)),23)
  | 57 => ((List.range' 133 23++(List.range' 705 20++List.range' 761 3)),23)
  | 58 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 9++(List.range' 705 20++List.range' 761 3)))),23)
  | 59 => ((List.range' 713 3++List.range' 761 3),3)
  | 60 => ((List.range' 515 77++(List.range' 639 74++List.range' 761 3)),77)
  | 61 => ((List.range' 389 77++(List.range' 639 74++List.range' 761 3)),77)
  | 62 => ((List.range' 261 77++(List.range' 639 74++List.range' 761 3)),77)
  | 63 => ((List.range' 133 77++(List.range' 639 74++List.range' 761 3)),77)
  | 64 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 9++(List.range' 639 74++List.range' 761 3))))),77)
  | 65 => ((List.range' 639 11++(List.range' 705 8++List.range' 761 3)),11)
  | 66 => ((List.range' 515 11++(List.range' 705 8++List.range' 761 3)),11)
  | 67 => ((List.range' 389 11++(List.range' 705 8++List.range' 761 3)),11)
  | 68 => ((List.range' 261 11++(List.range' 705 8++List.range' 761 3)),11)
  | 69 => ((List.range' 133 11++(List.range' 705 8++List.range' 761 3)),11)
  | 70 => ((List.range' 0 4++(List.range' 5 7++(List.range' 705 8++List.range' 761 3))),11)
  | 71 => ((List.range' 708 3++List.range' 761 3),3)
  | 72 => ((List.range' 515 72++(List.range' 639 69++List.range' 761 3)),72)
  | 73 => ((List.range' 389 72++(List.range' 639 69++List.range' 761 3)),72)
  | 74 => ((List.range' 261 72++(List.range' 639 69++List.range' 761 3)),72)
  | 75 => ((List.range' 133 72++(List.range' 639 69++List.range' 761 3)),72)
  | 76 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++(List.range' 639 69++List.range' 761 3))))),72)
  | 77 => ((List.range' 639 6++(List.range' 705 3++List.range' 761 3)),6)
  | 78 => ((List.range' 515 6++(List.range' 705 3++List.range' 761 3)),6)
  | 79 => ((List.range' 389 6++(List.range' 705 3++List.range' 761 3)),6)
  | 80 => ((List.range' 261 6++(List.range' 705 3++List.range' 761 3)),6)
  | 81 => ((List.range' 133 6++(List.range' 705 3++List.range' 761 3)),6)
  | 82 => ((List.range' 0 4++(List.range' 5 2++(List.range' 705 3++List.range' 761 3))),6)
  | 83 => ((List.range' 705 3++List.range' 761 3),3)
  | 84 => ((List.range' 515 69++(List.range' 639 66++List.range' 761 3)),69)
  | 85 => ((List.range' 389 69++(List.range' 639 66++List.range' 761 3)),69)
  | 86 => ((List.range' 261 69++(List.range' 639 66++List.range' 761 3)),69)
  | 87 => ((List.range' 133 69++(List.range' 639 66++List.range' 761 3)),69)
  | 88 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++([71]++(List.range' 639 66++List.range' 761 3))))),69)
  | _=> ([],0)

def ninthRunCert (i : ℕ) : Prop :=
  let P := sixthGapRef++seventhFill 0
  let t := ninthRunTerm i
  let s := ninthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (ninthRunCert i) := by unfold ninthRunCert; infer_instance


end LogicUnity.Lanes.AstraA6
