import LogicUnity.CrossRepo.PointerCoverTypeExact

/-!
# FINITE PROOF, lower end: the order type of the canonical order is above ε₀

`qi_type` gives the exact order type of `before` on `QiCode`: the least fixed point of
`ξ ↦ φ(1,0,0,ξ)` (`Ordinal.deriv (FiniteArityVeblen.V (ω ^ ·) [1,0,0]) 0`). Here: it is
above `ε₀`, since `φ(1,0,0,0)` is a fixed point of `ω ^ ·` and lies strictly below it.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Up

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo

/-- `φ(1,0,0,0)` is an epsilon number and lies strictly below the order type. -/
theorem gate_zero_lt_type :
    ε₀ ≤ FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0] 0 ∧
    FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0] 0 <
      Ordinal.type (before (B := epsStep 5)) := by
  rw [qi_type]
  have nrm := root_normal
  have pos := root_pos
  have gn := FiniteArityVeblen.V_normal nrm pos [1,0,0]
  have gp := FiniteArityVeblen.V_pos nrm pos [1,0,0] 0
  have fix := FiniteArityVeblen.base_fixes nrm pos (zero_lt_one' K) [0,0] 0
  refine ⟨epsilon_zero_le_of_omega0_opow_le fix.le, ?_⟩
  have s := gn.strictMono gp
  refine s.trans_le ?_
  rw [deriv_zero_right]
  exact iterate_le_nfp _ 0 2

/-- The order type of the canonical order is above `ε₀`. -/
theorem eps_lt_type : ε₀ < Ordinal.type (before (B := epsStep 5)) :=
  gate_zero_lt_type.1.trans_lt gate_zero_lt_type.2

#print axioms gate_zero_lt_type
#print axioms eps_lt_type

end LogicUnity.CrossRepo.RoadFiniteProof.Up
