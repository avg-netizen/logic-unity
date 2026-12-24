import SynMain
import SynLevel
open LogicUnity.CrossRepo.WeakBase.Syn
def Tm.sz {n : ℕ} : Tm n → ℕ
  | .var _ | .zero | .one => 1
  | .add s t | .mul s t => sz s + sz t + 1
def sz : {n k : ℕ} → Fml Tm n k → ℕ
  | _, _, .eq s t | _, _, .lt s t => Tm.sz s + Tm.sz t + 1
  | _, _, .mem t _ => Tm.sz t + 2
  | _, _, .not φ | _, _, .all φ | _, _, .allS φ => sz φ + 1
  | _, _, .and φ ψ => sz φ + sz ψ + 1
#eval (sz rangeSent, sz woSent, sz closSent, sz collSent, sz minSent, sz levelSent)
#print axioms aca_range
#print axioms bs2_coll
#print axioms wo_sentence
#print axioms clos_sentence
#print axioms min_sentence
#print axioms level_sentence
#print axioms aca_of_wo
#print axioms aca_of_clos
#print axioms bs2_of_min
#print axioms rca_iff
