import LogicUnity.CrossRepo.BOPathCalibrateLarge

/-!
# Closing the estimate under a whole list of Veblen entries

No decreasing-position condition is needed for the estimate. The list
is evaluated from its first entry, with the current function as base.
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

open TransfiniteVeblenCodeSem (V Entry)
open TransfiniteVeblenCodeSurj (LV LVset)

theorem omega_inside : (ω:O)<J := (omega0_lt_epsilon 0).trans (epsilon.small (zero_lt_one.trans strong))

theorem omega_value : omegaHeight=level ω omegaPower 1 (J+1) := by
  have p := next_at omega_standard_jump.normal J
  rw [level_core omega_inside strong] at p
  exact p

theorem lv_inside : LV<J := by
  rw [←large_zero]
  exact (epsilon.large eps_range).small (zero_lt_one.trans strong)

theorem core_mem : J ∈ LVset := by
  rw [←large_range]
  exact ⟨_,large_core⟩

def Bounded (w : List Entry) := ∀ e ∈ w, e.1<J ∧ e.2<J

theorem Estimate.word (h : Estimate F α s) {w : List Entry} (l : Bounded w) :
    ∃ β t, Estimate (V F w) β t := by
  induction w generalizing F α s with
  | nil => exact ⟨_,_,h⟩
  | cons e w ih =>
    obtain ⟨p,q⟩ := l e List.mem_cons_self
    exact ih (controls _ p h q) fun d r=>l d (List.mem_cons_of_mem e r)

theorem word_core {w : List Entry} (l : Bounded w) : V omegaPower w J=J := by
  obtain ⟨_,_,h⟩ := base.word l
  exact h.core

theorem word_inside {w : List Entry} (l : Bounded w) (r : x<J) : V omegaPower w x<J := by
  obtain ⟨_,_,h⟩ := base.word l
  exact h.small r

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.omega_inside
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.omega_value
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.lv_inside
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.core_mem
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.word
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.word_core
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.word_inside
