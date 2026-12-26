-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCompensOnePlain; whole file.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadStrengthPlain

/-!
# Order 1 with addition ends at 1^∞: the statements from the ground up

This file imports `RoadOrderThreePlain` (the relations ≤ₖ, isominimal sets, the core) and `RoadStrengthPlain` (Bashicu's matrices, 1^∞), and through them mathlib.
It has statements only, no proofs. All are proved, without hypotheses, in `RoadCompensOnePlainProof` (`compensOne`). A reader who wants to know what is claimed has to read sections 1 and 3
of `RoadOrderThreePlain`, sections 1 to 3 of `RoadStrengthPlain`, and this file.

`Core 1 true` is the core of R₁⁺, the ordinals with ≤₁ and addition. `Core 2 false` is the core of R₂, the ordinals with ≤₁ and ≤₂, without addition.
`Mat 2` are the standard Bashicu matrices with at most two rows. `IsOneInf σ` says that σ is Wilken's ordinal 1^∞.
-/

namespace LogicUnity.CompensOne

open Ordinal LogicUnity.OrderThree LogicUnity.Strength

set_option autoImplicit false

/-- There is exactly one ordinal 1^∞. The other statements are about this one. -/
def OneInfUnique : Prop := ∃! σ, IsOneInf σ

/-- **The core of R₁⁺ is the set of all ordinals below 1^∞.** -/
def CoreIs : Prop := ∀ σ, IsOneInf σ → Core 1 true = Set.Iio σ

/-- **1^∞ is the least ordinal that is ≤₁ every later one in R₁⁺** (Wilken 2007, Corollary 5.10, for τ = 1). -/
def LeastUnbounded : Prop := ∀ σ, IsOneInf σ → IsLeast {κ | ∀ y, κ ≤ y → Le 1 true 1 κ y} σ

/-- **Three order types are equal to 1^∞**: that of the core of R₁⁺, that of the core of R₂, and that of the standard matrices with at most two rows. -/
def SameTypes : Prop := ∀ σ, IsOneInf σ →
  HasType (fun x y : Core 1 true => x < y) σ ∧ HasType (fun x y : Core 2 false => x < y) σ ∧ HasType (MatLt 2) σ

/-- **Carlson's compensation conjecture for n = 1**: the core of order 1 with addition and the core of order 2 without it are isomorphic as orders. No other ordinal is named here. -/
def Compensation : Prop := Nonempty (Core 1 true ≃o Core 2 false)

/-- **All statements of this file.** -/
def Results : Prop := OneInfUnique ∧ CoreIs ∧ LeastUnbounded ∧ SameTypes ∧ Compensation

end LogicUnity.CompensOne
