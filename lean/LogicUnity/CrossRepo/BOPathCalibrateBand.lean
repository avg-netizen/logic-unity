import LogicUnity.CrossRepo.BOPathCalibrateRegion

/-!
# Uniform estimates for a normal function

The small argument contains an upper bound for the star of the high
part. This ensures a comparison can be made at a lower high part even
when the new small argument is larger.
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

noncomputable def upper (α s x : O) := thetaLim X 0 (α+(s+x))

structure Band (α s : O) : Prop where
  low : K≤α
  high : α<N
  mult : K ∣ α
  zero : TLim X 0 α
  sub : TLim X 1 α
  star : starLim X 0 α≤s
  below : s<J

structure Estimate (F : O → O) (α s : O) : Prop extends Band α s where
  norm : IsNormal F
  pos : 0<F 0
  upper_le : ∀ ⦃x⦄, x<J → F x≤upper α s x

theorem Band.domain (h : Band α s) (l : x<J) : α+(s+x)<thetaLimSup X 1 :=
  (nest_add h.high (((bound_add h.below l).trans bound_lt).trans (cap_large.trans cap_lt))).trans dom

theorem Band.small (h : Band α s) (l : x<J) : upper α s x<J :=
  (theta0_data ladder (h.domain l) (.add h.zero (Calibration.low (bound_add h.below l)))).2.trans_eq
    bound_eq.symm

theorem Band.eps (h : Band α s) (l : x<J) : (ω:O)^upper α s x=upper α s x :=
  ((thetaLim_epsilon_iff ladder (h.domain l)).mpr (h.low.trans le_self_add)).1

theorem Band.tail (h : Band α s) (l : x<J) : s+x<upper α s x :=
  lt_thetaLim_add ladder h.mult ((bound_add h.below l).trans bound_lt) (h.domain l)

theorem Band.strict (h : Band α s) (l : x<J) (p : y<x) : upper α s y<upper α s x :=
  thetaLim_add_lt ladder h.mult ((isNormal_add_right s).strictMono p)
    ((bound_add h.below l).trans bound_lt) (h.domain l)

theorem mult_separated (u : K ∣ α) (v : K ∣ β) (p : α<β) (h : x<K) : α+x<β := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  have q := (isNormal_mul_right (ladder.pos 1)).strictMono.lt_iff_lt.mp p
  exact ((isNormal_add_right _).strictMono h).trans_le (by
    rw [←mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt q) _)

theorem Band.compare (h : Band α s) (k : Band β t) (p : α<β) (l : x<J)
    (u : s<upper β t x) (v : y<upper β t x) : upper α s y<upper β t x := by
  have e := k.eps l
  have m := eps_add e u v
  have r := m.trans ((k.small l).trans bound_lt)
  exact (thetaLim_lt_thetaLim_iff ladder (h.domain (v.trans (k.small l))) (k.domain l)).mpr
    (.inl ⟨(mult_separated h.mult k.mult p r).trans_le le_self_add,
      (starLim_add_le (m:=0) ladder h.sub (.lowΩ r)).trans_lt (max_lt (h.star.trans_lt u)
        ((starLim_le_self ladder (.lowΩ r) r).trans_lt m))⟩)

theorem Estimate.small (h : Estimate F α s) (l : x<J) : F x<J :=
  (h.upper_le l).trans_lt (h.toBand.small l)

end LogicUnity.CrossRepo.BOPath.Calibration

#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.domain
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.small
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.eps
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.tail
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.strict
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.mult_separated
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Band.compare
#print axioms LogicUnity.CrossRepo.BOPath.Calibration.Estimate.small
