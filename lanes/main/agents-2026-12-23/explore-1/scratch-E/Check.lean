import LogicUnity.CrossRepo.RankLowerBounds
import LogicUnity.CrossRepo.RoadWeakBaseDrvRca
import LogicUnity.CrossRepo.RoadWeakBaseLinKt
import LogicUnity.CrossRepo.RoadWeakBaseFnfSen
/-! What `../E.md` relies on. Nothing new is proved here except two lines that unfold a definition. -/
#check @LogicUnity.CrossRepo.RankLowerBounds.rank_lt_literal_type
#print axioms LogicUnity.CrossRepo.RankLowerBounds.rank_lt_literal_type
namespace LogicUnity.CrossRepo.WeakBase.Syn
/-- The statement of item 1: comprehension for ∀X θ, θ without set quantifiers. -/
def PI1 : Set Sentence := ACA ∪ {χ | ∃ m k, ∃ θ : Fml Tm (m+1) (k+1), Arith θ ∧ χ = compAx θ.allS}
example : Sentence := Uni.ktSent
#check (Prv PI1 Uni.ktSent)
example {𝔐 : Model.{0}} {m k : ℕ} (θ : Fml Tm (m+1) (k+1)) : Tru 𝔐 (compAx θ.allS) ↔
    ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), {a | Sat θ.allS (cns a p) V} ∈ 𝔐.sets := tru_comp _
end LogicUnity.CrossRepo.WeakBase.Syn
