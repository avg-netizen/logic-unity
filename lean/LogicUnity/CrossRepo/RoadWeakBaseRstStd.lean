import LogicUnity.CrossRepo.RoadWeakBaseRstCov
import LogicUnity.CrossRepo.RoadWeakBaseTapStdParse

/-!
# WEAK BASE: printed tapes on the standard numbers

`cod_prt_std`: in the model ℕ, print(p) is a canonical code for each legal source p. The proof takes the theorem from the library (`standard_emit`), which uses ranks; it says nothing about other models.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

theorem cod_prt_std {x : standard.N} (h : Leg x) : Cod (prt x) := by
  obtain ⟨p, l, rfl⟩ := leg_std.mp h
  exact cod_std.mpr ⟨⟨_, standard_emit LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_jump l⟩, (prt_std p).symm⟩

end LogicUnity.CrossRepo.WeakBase.Std
