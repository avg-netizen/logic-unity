import LogicUnity.CrossRepo.BOPathPositionBounds
import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo

/-!
# A domain for the Wilken estimates at base one

All high parts of the comparison arguments lie below the same
additively principal term, strictly inside the first collapse domain.
-/

namespace LogicUnity.CrossRepo.BOPath.Calibration
open Ordinal Wilken2021 Wilken2021W22Witness
open WilkenBridgeRelativeGammaZero WilkenBridgeRelativeSvoAndLvo
open HeightRelBaseWilkenMuTower (nest_lt_thetaLimSup_of_ladder)
open Above.Product
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (Diag FixAll diag_normal sec_zero_coef mem_range_sec)
open scoped Ordinal
open Order (IsNormal)
private abbrev O := Ordinal.{0}
variable {x y a b π ρ α β γ δ s t u : O} {F G : O → O}

local notation "X" => baseΩ (1:O)
local notation "K" => X 1
local notation "N" => nest X 2 1
local notation "J" => coreBound
local notation "M" => K ^ K

theorem one : IsE1 (1 : O) := .inl rfl
theorem ladder : Ladder X := baseLadder one
theorem bound_eq : J=infOp 1 := HeightWilkenTrace.C_eq_W.trans infOp_one.symm
theorem bound_lt : J<K := bound_eq.trans_lt (oneInf_lt ladder)
theorem cap_lt : M<N := opow_Omega1_lt_nest21_of_ladder ladder
theorem dom : N<thetaLimSup X 1 :=
  nest_lt_thetaLimSup_of_ladder ladder (n:=2) (m:=1) (by omega)

theorem cap_large : K<M := by
  have p := ladder.one_lt 0
  exact (opow_one K).symm.trans_lt ((isNormal_opow p).strictMono p)

theorem nest_add : IsPrincipal (· + ·) N := by
  have h : N=thetaLim X 1 (X 2) := by
    rw [nest,if_pos (by decide : (1:ℕ)<2),nest,if_neg (lt_irrefl _),thetaLim_zero ladder 2]
  rw [h]
  exact thetaLim_principal ladder _ _

theorem eps_add (e : (ω:O)^x=x) : IsPrincipal (· + ·) x :=
  e ▸ isPrincipal_add_omega0_opow x

theorem bound_add : IsPrincipal (· + ·) J := eps_add core_power

theorem low (p : x<J) : TLim X 0 x :=
  (TLim_zero_iff_lt_oneInf ladder (p.trans bound_lt)).mpr (p.trans_eq bound_eq)

theorem small (h : x<N) (v : TLim X 0 x) : thetaLim X 0 x<J :=
  (theta0_data ladder (h.trans dom) v).2.trans_eq bound_eq.symm

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.one
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.ladder
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.bound_eq
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.bound_lt
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.cap_lt
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.dom
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.cap_large
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.nest_add
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.eps_add
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.bound_add
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.low
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.small
