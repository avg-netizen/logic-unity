import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootWqoVwide
import LogicUnity.CrossRepo.RoadCrossRootWqoLow
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomp] theorem c_Tm_cuts : Computable fun p : Calc.Gen.Wide.Tm => @Calc.Gen.Wide.Tm.cuts p := by comp_rec fun p => tsz p
theorem m_Tm_ll : (RC F (fun p : γ × (Calc.Gen.Wide.Tm × Calc.Gen.Wide.Tm) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.Wide.Tm.ll p.2.1 p.2.2) ∧ (RC F (fun p : γ × (Calc.Gen.Wide.Tm × Calc.Gen.Wide.At) => I p.1) (fun p => R p.1) fun p => @Calc.Gen.Wide.At.hl p.2.1 p.2.2) := fix_two (fun p => tsz p.2.2) (fun p => tsz p.2.2) (by rel_mut) (by rel_mut)
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
