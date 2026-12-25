import FinNota
namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
example : OFn (𝔐 := 𝔐) fun v : Fin 2 → 𝔐.N => cE (ato (v 0)) (ato (v 1)) := by
  apply ofn_cE.app2
  · apply Fn.ato; exact .var _
  · apply Fn.ato; exact .var _
example : OFn (𝔐 := 𝔐) fun v : Fin 2 → 𝔐.N => cE (ato (v 0)) (ato (v 1)) := by odd [ofn_cE.app2, Fn.ato]
example : OFn fun v : Fin 2 → 𝔐.N => ST cE (v 0) (v 1) := by simp only [ST]; odd [ofn_cE.app2, ofn_cN.app2, Fn.op, Fn.xp, Fn.ato]
