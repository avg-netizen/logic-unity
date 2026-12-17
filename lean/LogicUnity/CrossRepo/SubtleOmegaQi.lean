import LogicUnity.CrossRepo.SubtleOmegaMain
import LogicUnity.CrossRepo.QiEvaluatorTotality

/-! Corollary: under `HomogOmega`, ranks and totality of Qi's evaluator. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawMacroLeaves

theorem ranks_and_Qi_total_of_homogOmega {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (supply : HomogOmega Ω) :
    (∀ P : Pat, Valid P → Ranked P) ∧
      (∀ (P : Pat), Valid P → ∀ m : ℕ, 0 < m →
        ∃ v b, QiEvaluator.Computes P m v ∧ ∀ fuel ≥ b, QiEvaluator.eval fuel P m = some v) :=
  ⟨ranked_of_homogOmega supply,
    fun _ p _ hm => QiEvaluator.eval_total_of_general_i1 (ranked_of_homogOmega supply) p hm⟩

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.ranks_and_Qi_total_of_homogOmega
