import LogicUnity.CrossRepo.RoadWeakBaseGtzDrv
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
theorem c (x y : ℕ) : cons (𝔐 := standard) x y = ((x + y) * (x + y) + x + 1 : ℕ) := rfl
theorem l0 : L (𝔐 := standard) 0 = (0 : ℕ) := rfl
theorem l1 : L (𝔐 := standard) 1 = (1 : ℕ) := rfl
theorem l6 : L (𝔐 := standard) 6 = (6 : ℕ) := rfl
theorem z : (0 : standard.N) = (0 : ℕ) := rfl
theorem t : cst (𝔐 := standard) 0 = (2 : ℕ) := by unfold cst nd; rw [l0, z, c, c]
example : dAx (𝔐 := standard) (L 1) (cst 0) (cst 0) (cst 0) (cst 0) = (1565750414539182420027 : ℕ) := by unfold dAx dn; rw [t, l0, l1, c, c, c, c, c]
