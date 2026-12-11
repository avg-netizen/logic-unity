import LogicUnity.Lanes.AstraA6.InitNinthCopy
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

/-! Reference terms during the fixed archive after the two-row ninth copy. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

def twelfthRunTerm : ℕ → Row × ℕ
  | 0 => (List.range' 879 6,2)
  | 1 => ((List.range' 639 240++List.range' 881 4),122)
  | 2 => ((List.range' 515 122++(List.range' 761 118++List.range' 881 4)),122)
  | 3 => ((List.range' 389 122++(List.range' 761 118++List.range' 881 4)),122)
  | 4 => ((List.range' 261 122++(List.range' 761 118++List.range' 881 4)),122)
  | 5 => ((List.range' 133 122++(List.range' 761 118++List.range' 881 4)),122)
  | 6 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 54++(List.range' 761 118++List.range' 881 4))))),122)
  | 7 => ((List.range' 761 56++(List.range' 827 52++List.range' 881 4)),56)
  | 8 => ((List.range' 639 56++(List.range' 827 52++List.range' 881 4)),56)
  | 9 => ((List.range' 515 56++(List.range' 827 52++List.range' 881 4)),56)
  | 10 => ((List.range' 389 56++(List.range' 827 52++List.range' 881 4)),56)
  | 11 => ((List.range' 261 56++(List.range' 827 52++List.range' 881 4)),56)
  | 12 => ((List.range' 133 56++(List.range' 827 52++List.range' 881 4)),56)
  | 13 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 42++(List.range' 827 52++List.range' 881 4)))),56)
  | 14 => ((List.range' 869 6++(List.range' 877 2++List.range' 881 4)),6)
  | 15 => ((List.range' 639 114++(List.range' 761 108++(List.range' 877 2++List.range' 881 4))),114)
  | 16 => ((List.range' 515 114++(List.range' 761 108++(List.range' 877 2++List.range' 881 4))),114)
  | 17 => ((List.range' 389 114++(List.range' 761 108++(List.range' 877 2++List.range' 881 4))),114)
  | 18 => ((List.range' 261 114++(List.range' 761 108++(List.range' 877 2++List.range' 881 4))),114)
  | 19 => ((List.range' 133 114++(List.range' 761 108++(List.range' 877 2++List.range' 881 4))),114)
  | 20 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 46++(List.range' 761 108++(List.range' 877 2++List.range' 881 4)))))),114)
  | 21 => ((List.range' 761 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 22 => ((List.range' 639 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 23 => ((List.range' 515 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 24 => ((List.range' 389 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 25 => ((List.range' 261 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 26 => ((List.range' 133 48++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))),48)
  | 27 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 34++(List.range' 827 42++(List.range' 877 2++List.range' 881 4))))),48)
  | 28 => ((List.range' 859 6++(List.range' 877 2++List.range' 881 4)),6)
  | 29 => ((List.range' 639 104++(List.range' 761 98++(List.range' 877 2++List.range' 881 4))),104)
  | 30 => ((List.range' 515 104++(List.range' 761 98++(List.range' 877 2++List.range' 881 4))),104)
  | 31 => ((List.range' 389 104++(List.range' 761 98++(List.range' 877 2++List.range' 881 4))),104)
  | 32 => ((List.range' 261 104++(List.range' 761 98++(List.range' 877 2++List.range' 881 4))),104)
  | 33 => ((List.range' 133 104++(List.range' 761 98++(List.range' 877 2++List.range' 881 4))),104)
  | 34 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++(List.range' 761 98++(List.range' 877 2++List.range' 881 4)))))),104)
  | 35 => ((List.range' 761 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 36 => ((List.range' 639 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 37 => ((List.range' 515 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 38 => ((List.range' 389 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 39 => ((List.range' 261 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 40 => ((List.range' 133 38++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))),38)
  | 41 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 827 32++(List.range' 877 2++List.range' 881 4))))),38)
  | 42 => ((List.range' 847 6++(List.range' 877 2++List.range' 881 4)),6)
  | 43 => ((List.range' 639 92++(List.range' 761 86++(List.range' 877 2++List.range' 881 4))),92)
  | 44 => ((List.range' 515 92++(List.range' 761 86++(List.range' 877 2++List.range' 881 4))),92)
  | 45 => ((List.range' 389 92++(List.range' 761 86++(List.range' 877 2++List.range' 881 4))),92)
  | 46 => ((List.range' 261 92++(List.range' 761 86++(List.range' 877 2++List.range' 881 4))),92)
  | 47 => ((List.range' 133 92++(List.range' 761 86++(List.range' 877 2++List.range' 881 4))),92)
  | 48 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 24++(List.range' 761 86++(List.range' 877 2++List.range' 881 4)))))),92)
  | 49 => ((List.range' 761 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 50 => ((List.range' 639 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 51 => ((List.range' 515 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 52 => ((List.range' 389 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 53 => ((List.range' 261 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 54 => ((List.range' 133 26++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))),26)
  | 55 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 12++(List.range' 827 20++(List.range' 877 2++List.range' 881 4))))),26)
  | 56 => ((List.range' 835 6++(List.range' 877 2++List.range' 881 4)),6)
  | 57 => ((List.range' 639 80++(List.range' 761 74++(List.range' 877 2++List.range' 881 4))),80)
  | 58 => ((List.range' 515 80++(List.range' 761 74++(List.range' 877 2++List.range' 881 4))),80)
  | 59 => ((List.range' 389 80++(List.range' 761 74++(List.range' 877 2++List.range' 881 4))),80)
  | 60 => ((List.range' 261 80++(List.range' 761 74++(List.range' 877 2++List.range' 881 4))),80)
  | 61 => ((List.range' 133 80++(List.range' 761 74++(List.range' 877 2++List.range' 881 4))),80)
  | 62 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++(List.range' 761 74++(List.range' 877 2++List.range' 881 4)))))),80)
  | 63 => ((List.range' 761 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 64 => ((List.range' 639 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 65 => ((List.range' 515 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 66 => ((List.range' 389 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 67 => ((List.range' 261 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 68 => ((List.range' 133 14++(List.range' 827 8++(List.range' 877 2++List.range' 881 4))),14)
  | 69 => ((List.range' 0 4++(List.range' 5 10++(List.range' 827 8++(List.range' 877 2++List.range' 881 4)))),14)
  | 70 => (List.range' 881 4,1)
  | _=> ([],0)

def twelfthRunCert (i : ℕ) : Prop :=
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0]))
  let t := twelfthRunTerm i
  let s := twelfthRunTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (suitable s.1=true → Local (P++[s]) s) ∧
  (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

instance (i : ℕ) : Decidable (twelfthRunCert i) := by unfold twelfthRunCert; infer_instance


end LogicUnity.Lanes.AstraA6
