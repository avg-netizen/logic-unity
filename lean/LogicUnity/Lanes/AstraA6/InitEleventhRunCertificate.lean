import LogicUnity.Lanes.AstraA6.InitEighthCompletedFrame
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

/-! Reference terms during the fixed eighth-fill prefix. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

def eleventhRunTerm : ℕ → Row × ℕ
  | 0 => (List.range' 639 245,122)
  | 1 => ((List.range' 515 123++List.range' 761 123),123)
  | 2 => ((List.range' 389 123++List.range' 761 123),123)
  | 3 => ((List.range' 261 123++List.range' 761 123),123)
  | 4 => ((List.range' 133 123++List.range' 761 123),123)
  | 5 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 55++List.range' 761 123)))),123)
  | 6 => ((List.range' 761 57++List.range' 827 57),57)
  | 7 => ((List.range' 639 57++List.range' 827 57),57)
  | 8 => ((List.range' 515 57++List.range' 827 57),57)
  | 9 => ((List.range' 389 57++List.range' 827 57),57)
  | 10 => ((List.range' 261 57++List.range' 827 57),57)
  | 11 => ((List.range' 133 57++List.range' 827 57),57)
  | 12 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 43++List.range' 827 57))),57)
  | 13 => ((List.range' 869 7++List.range' 877 7),7)
  | 14 => ((List.range' 639 115++(List.range' 761 108++List.range' 877 7)),115)
  | 15 => ((List.range' 515 115++(List.range' 761 108++List.range' 877 7)),115)
  | 16 => ((List.range' 389 115++(List.range' 761 108++List.range' 877 7)),115)
  | 17 => ((List.range' 261 115++(List.range' 761 108++List.range' 877 7)),115)
  | 18 => ((List.range' 133 115++(List.range' 761 108++List.range' 877 7)),115)
  | 19 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++(List.range' 761 108++List.range' 877 7))))),115)
  | 20 => ((List.range' 761 49++(List.range' 827 42++List.range' 877 7)),49)
  | 21 => ((List.range' 639 49++(List.range' 827 42++List.range' 877 7)),49)
  | 22 => ((List.range' 515 49++(List.range' 827 42++List.range' 877 7)),49)
  | 23 => ((List.range' 389 49++(List.range' 827 42++List.range' 877 7)),49)
  | 24 => ((List.range' 261 49++(List.range' 827 42++List.range' 877 7)),49)
  | 25 => ((List.range' 133 49++(List.range' 827 42++List.range' 877 7)),49)
  | 26 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 35++(List.range' 827 42++List.range' 877 7)))),49)
  | 27 => ((List.range' 859 7++List.range' 877 7),7)
  | 28 => ((List.range' 639 105++(List.range' 761 98++List.range' 877 7)),105)
  | 29 => ((List.range' 515 105++(List.range' 761 98++List.range' 877 7)),105)
  | 30 => ((List.range' 389 105++(List.range' 761 98++List.range' 877 7)),105)
  | 31 => ((List.range' 261 105++(List.range' 761 98++List.range' 877 7)),105)
  | 32 => ((List.range' 133 105++(List.range' 761 98++List.range' 877 7)),105)
  | 33 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++(List.range' 761 98++List.range' 877 7))))),105)
  | 34 => ((List.range' 761 39++(List.range' 827 32++List.range' 877 7)),39)
  | 35 => ((List.range' 639 39++(List.range' 827 32++List.range' 877 7)),39)
  | 36 => ((List.range' 515 39++(List.range' 827 32++List.range' 877 7)),39)
  | 37 => ((List.range' 389 39++(List.range' 827 32++List.range' 877 7)),39)
  | 38 => ((List.range' 261 39++(List.range' 827 32++List.range' 877 7)),39)
  | 39 => ((List.range' 133 39++(List.range' 827 32++List.range' 877 7)),39)
  | 40 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 25++(List.range' 827 32++List.range' 877 7)))),39)
  | 41 => ((List.range' 847 7++List.range' 877 7),7)
  | 42 => ((List.range' 639 93++(List.range' 761 86++List.range' 877 7)),93)
  | 43 => ((List.range' 515 93++(List.range' 761 86++List.range' 877 7)),93)
  | 44 => ((List.range' 389 93++(List.range' 761 86++List.range' 877 7)),93)
  | 45 => ((List.range' 261 93++(List.range' 761 86++List.range' 877 7)),93)
  | 46 => ((List.range' 133 93++(List.range' 761 86++List.range' 877 7)),93)
  | 47 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++(List.range' 761 86++List.range' 877 7))))),93)
  | 48 => ((List.range' 761 27++(List.range' 827 20++List.range' 877 7)),27)
  | 49 => ((List.range' 639 27++(List.range' 827 20++List.range' 877 7)),27)
  | 50 => ((List.range' 515 27++(List.range' 827 20++List.range' 877 7)),27)
  | 51 => ((List.range' 389 27++(List.range' 827 20++List.range' 877 7)),27)
  | 52 => ((List.range' 261 27++(List.range' 827 20++List.range' 877 7)),27)
  | 53 => ((List.range' 133 27++(List.range' 827 20++List.range' 877 7)),27)
  | 54 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 13++(List.range' 827 20++List.range' 877 7)))),27)
  | 55 => ((List.range' 835 7++List.range' 877 7),7)
  | 56 => ((List.range' 639 81++(List.range' 761 74++List.range' 877 7)),81)
  | 57 => ((List.range' 515 81++(List.range' 761 74++List.range' 877 7)),81)
  | 58 => ((List.range' 389 81++(List.range' 761 74++List.range' 877 7)),81)
  | 59 => ((List.range' 261 81++(List.range' 761 74++List.range' 877 7)),81)
  | 60 => ((List.range' 133 81++(List.range' 761 74++List.range' 877 7)),81)
  | 61 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 13++(List.range' 761 74++List.range' 877 7))))),81)
  | 62 => ((List.range' 761 15++(List.range' 827 8++List.range' 877 7)),15)
  | 63 => ((List.range' 639 15++(List.range' 827 8++List.range' 877 7)),15)
  | 64 => ((List.range' 515 15++(List.range' 827 8++List.range' 877 7)),15)
  | 65 => ((List.range' 389 15++(List.range' 827 8++List.range' 877 7)),15)
  | 66 => ((List.range' 261 15++(List.range' 827 8++List.range' 877 7)),15)
  | 67 => ((List.range' 133 15++(List.range' 827 8++List.range' 877 7)),15)
  | 68 => ((List.range' 0 4++(List.range' 5 10++([16]++(List.range' 827 8++List.range' 877 7)))),15)
  | _=> ([],0)

def eleventhRunCert (i : ℕ) : Prop :=
  let P := (seventhGapRef++eighthFill 0)
  let t := eleventhRunTerm i
  let s := eleventhRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (eleventhRunCert i) := by unfold eleventhRunCert; infer_instance


end LogicUnity.Lanes.AstraA6
