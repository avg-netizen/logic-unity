import LogicUnity.CrossRepo.BOPathCalibrateMonomial

/-!
# Both the domain and star bound survive each new position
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

theorem term_data (p : π<J) (l : b<J) :
    TLim X 0 (term π b) ∧ TLim X 1 (term π b) ∧ starLim X 0 (term π b)≤max π b := by
  have a := omega1_mul_tlim_and_starLim one (p.trans_eq bound_eq)
  have h := p.trans bound_lt
  have u := l.trans bound_lt
  have v : TLim X 0 (K*π+b) := .add a.1 (low l)
  have w : TLim X 1 (K*π+b) := .add a.2.1 (.lowΩ u)
  have r : K*π+b<X 2 := by
    apply lt_trans _ (mul_lt_Omega_succ ladder (m:=1) (ladder.lt_succ 1) (ladder.lt_succ 1))
    calc
      _ < K*π+K := (isNormal_add_right _).strictMono u
      _ = K*(π+1) := (mul_add_one ..).symm
      _ < K*K := (isNormal_mul_right (ladder.pos 1)).strictMono (ladder.add_one_lt h)
  have d : K*π+b<X 3 := r.trans (ladder.lt_succ 2)
  rw [term,←thetaLim_one_mul_add_of_ladder ladder h u]
  refine ⟨.high (by decide) d v,.high le_rfl d w,(high_star w r).trans ?_⟩
  exact (starLim_add_le ladder a.2.1 (.lowΩ u)).trans
    (max_le_max a.2.2.2.2 (starLim_le_self ladder (.lowΩ u) u))

noncomputable def support (s π b : O) := max s (max π b)

theorem Band.extend (h : Band α s) (p : π<J) (l : b<J) :
    Band (α+term π b) (support s π b) := by
  obtain ⟨a,r,u⟩ := term_data p l
  exact ⟨h.low.trans le_self_add,nest_add h.high ((term_cap p l).trans cap_lt),
    dvd_add h.mult (term_mult _ _),.add h.zero a,.add h.sub r,
    (starLim_add_le ladder h.sub r).trans (max_le_max h.star u),
    max_lt h.below (max_lt p l)⟩

theorem level_below (p : ρ<π) (l : a<b) (h : x<J) :
    α+term π a+term ρ x<α+term π b := by
  rw [add_assoc]
  exact (isNormal_add_right _).strictMono
    (term_principal _ _ (term_mono π l) (term_lower p h b))

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.term_data
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.extend
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.level_below
