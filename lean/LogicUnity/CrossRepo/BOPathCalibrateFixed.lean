import LogicUnity.CrossRepo.BOPathCalibrateTerm

/-!
# An enumeration bound from an interval of fixed points

Strict increase in the low argument bounds each value of a normal
enumeration. At a larger high part the same estimate implies closure.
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

theorem Band.enumerate (h : Band α s) (v : IsNormal F) (p : 0<F 0)
    (r : ∀ ⦃x⦄,x<J → upper α s x ∈ Set.range F) : Estimate F α s := by
  refine ⟨h,v,p,?_⟩
  intro x l
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    rw [←enumOrd_range v.strictMono]
    refine enumOrd_le_of_forall_lt (r l) ?_
    intro y m
    rw [enumOrd_range v.strictMono]
    exact (ih y m (m.trans l)).trans_lt (h.strict l m)

theorem Estimate.fixed (f : Estimate F α s) (k : Band β t) (p : α<β)
    (l : x<J) (u : s<upper β t x) : F (upper β t x)=upper β t x := by
  refine le_antisymm ?_ f.norm.strictMono.le_apply
  rw [f.norm.le_iff_forall_le (eps_limit (k.eps l))]
  intro y v
  exact (f.upper_le (v.trans (k.small l))).trans (f.toBand.compare k p l u v).le

theorem Band.above (h : Band α s) (l : x<J) : s<upper α s x :=
  le_self_add.trans_lt (h.tail l)

theorem support_parts (h : support s π b<y) : s<y ∧ π<y ∧ b<y :=
  ⟨(max_lt_iff.mp h).1,max_lt_iff.mp (max_lt_iff.mp h).2⟩

theorem base_band : Band K 1 := by
  have h := omega1_mul_tlim_and_starLim one (strong.trans_eq bound_eq)
  rw [mul_one] at h
  exact ⟨le_rfl,cap_large.trans cap_lt,dvd_refl _,h.1,h.2.1,h.2.2.2.2,strong⟩

theorem base : Estimate omegaPower K 1 := by
  refine ⟨base_band,power_normal,power_positive,?_⟩
  intro x l
  exact (power_normal.strictMono (le_add_self.trans_lt (base_band.tail l))).le.trans_eq
    (base_band.eps l)

theorem Estimate.core (f : Estimate F α s) : F J=J := by
  refine le_antisymm ?_ f.norm.strictMono.le_apply
  rw [f.norm.le_iff_forall_le (eps_limit core_power)]
  exact fun _ l=>(f.small l).le

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.enumerate
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.fixed
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.above
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.support_parts
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.base_band
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.base
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.core
