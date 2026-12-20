import LogicUnity.CrossRepo.BOPathCalibrateSections

/-!
# Passing to joint fixed points of every smaller position

One additional summand Ω₁^Ω₁ suffices in the argument of θ₀. The new
estimate may itself be used as the base in the section theorem.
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

theorem cap_data : Band M 1 := by
  have p := ladder.lt_succ 1
  have l := mul_lt_Omega_succ ladder (m:=1) p p
  have r : TLim X 0 (K*K) := by
    rw [←thetaLim_one_Omega1_of_ladder ladder]
    exact .high (by decide) (p.trans (ladder.lt_succ 2)) base_band.zero
  have q : TLim X 1 (K*K) := by
    rw [←thetaLim_one_Omega1_of_ladder ladder]
    exact .high le_rfl (p.trans (ladder.lt_succ 2)) base_band.sub
  have w : starLim X 0 (K*K)≤1 := by
    rw [←thetaLim_one_Omega1_of_ladder ladder]
    exact (high_star base_band.sub p).trans base_band.star
  have u : K ∣ M := by simpa only [opow_one] using opow_dvd_opow K (ladder.one_lt 0).le
  refine ⟨cap_large.le,cap_lt,u,?_,?_,?_,strong⟩
  · rw [←thetaLim_one_sq_of_ladder ladder]
    exact .high (by decide) (l.trans (ladder.lt_succ 2)) r
  · rw [←thetaLim_one_sq_of_ladder ladder]
    exact .high le_rfl (l.trans (ladder.lt_succ 2)) q
  rw [←thetaLim_one_sq_of_ladder ladder]
  exact (high_star q l).trans w

theorem Band.join (h : Band α s) (k : Band β t) : Band (α+β) (max s t) :=
  ⟨h.low.trans le_self_add,nest_add h.high k.high,dvd_add h.mult k.mult,
    .add h.zero k.zero,.add h.sub k.sub,(starLim_add_le ladder h.sub k.sub).trans
    (max_le_max h.star k.star),max_lt h.below k.below⟩

theorem Estimate.large (h : Estimate F α s) (e : EpsilonRange F) :
    Estimate (largeOn F) (α+M) (max s 1) := by
  have k := h.toBand.join cap_data
  have p : EpsilonRange (Decreasing.initial (firstLevel F)) :=
    fun x=>e.atLevel h.norm x 1 0
  apply k.enumerate (isNormal_deriv _) ((p.derive (axis_normal h.norm e)).pos 0)
  intro x r
  apply (large_mem h.norm e).mpr
  have q := k.small r
  exact h.all_fixed (fun ρ l=>controls ρ (l.trans q)) k
    (lt_add_of_pos_right _ ((ladder.pos 1).trans cap_large)) r
    ((le_max_left _ _).trans_lt (k.above r)) (fun _ l=>l)
    (fun _ m _ y=>(isNormal_add_right _).strictMono (term_cap (m.trans q) (y.trans q)))

theorem epsilon : Estimate (fun x=>ε_ x) (K+term 0 1) (support 1 0 1) := by
  have h := controls 0 (zero_lt_one.trans strong) base strong
  rw [level,TransfiniteVeblenCodeFinite.sec_zero_eq power_normal power_positive] at h
  exact h

theorem large_core : largeVeblen J=J := (epsilon.large eps_range).core

theorem large_value : largeHeight=largeVeblen (J+1) := by
  have p := next_at large_jump.normal J
  rw [large_core] at p
  exact p

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.cap_data
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.join
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.large
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.epsilon
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.large_core
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.large_value
