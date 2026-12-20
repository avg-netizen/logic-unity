import LogicUnity.CrossRepo.BOPathCalibrateBand

/-!
# A Wilken monomial for each position and coefficient

The second factor uses ω raised to the coefficient. This gives
strict increase and additive principality even at coefficient zero.
The subterm argument follows WilkenBridgeRelativeSvoAndLvo.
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

noncomputable def term (π b : O) := K^(1+π) * (ω:O)^b

theorem term_mult (π b : O) : K ∣ term π b := by
  unfold term
  rw [opow_add,opow_one,mul_assoc]
  exact dvd_mul_right _ _

theorem term_principal (π b : O) : IsPrincipal (· + ·) (term π b) :=
  isPrincipal_add_Omega1_opow_mul ladder (1+π) b

theorem term_large (π b : O) : K≤term π b := by
  have u : 1≤1+π := le_self_add
  exact ((opow_one K).symm.trans_le ((isNormal_opow (ladder.one_lt 0)).monotone u)).trans
    (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))

theorem term_mono (π : O) : StrictMono (term π) :=
  fun _ _ l=>(isNormal_mul_right (opow_pos _ (ladder.pos 1))).strictMono
    ((isNormal_opow one_lt_omega0).strictMono l)

theorem term_under (p : π<ρ) (h : b<J) : term π b<K^(1+ρ) := by
  have u : (ω:O)^b<K := (opow_lt_Omega_succ ladder (m:=0)
    (omega0_lt_Omega_succ ladder) (h.trans bound_lt))
  calc
    _ < K^(1+π)*K := (isNormal_mul_right (opow_pos _ (ladder.pos 1))).strictMono u
    _ = K^(1+π+1) := (opow_add_one ..).symm
    _ ≤ K^(1+ρ) := (isNormal_opow (ladder.one_lt 0)).monotone (by
      rw [add_assoc]; exact (isNormal_add_right _).monotone (Order.add_one_le_of_lt p))

theorem term_cap (p : π<J) (h : b<J) : term π b<M := by
  have g : 1+J=J := core_add strong
  exact (term_under (ρ:=J) p h).trans (by rw [g];exact (isNormal_opow (ladder.one_lt 0)).strictMono bound_lt)

theorem term_lower (l : ρ<π) (h : a<J) (b : O) : term ρ a<term π b :=
  (term_under l h).trans_le (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))

theorem high_star (v : TLim X 1 α) (p : α<X 2) :
    starLim X 0 (thetaLim X 1 α) ≤ starLim X 0 α := by
  have h : TLim X 1 (thetaLim X 1 α) := .high le_rfl (p.trans (ladder.lt_succ 2)) v
  rcases starLim_mem ladder h with z|w
  · exact z.trans_le zero_le
  have u : starLim X 0 (thetaLim X 1 α)<K := w.2.2.2
  rcases Sub.app_cases ladder w.1 (p.trans (Omega_lt_thetaLimSup ladder 1)) with r|⟨_,t⟩
  · rw [r] at u
    exact False.elim (u.not_ge (Omega_le_thetaLim ladder 1 _))
  exact (starLim_isGreatest ladder v).2 (Or.inr ⟨t,w.2.1,w.2.2.1,u⟩)

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_mult
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_principal
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_large
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_mono
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_under
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_cap
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_lower
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.high_star
