import LogicUnity.CrossRepo.ConeWilkenUpperBound
import LogicUnity.CrossRepo.ConeWilkenCompareCut

/-!
# The common value of the BO rank and Wilken's tower

Both finite comparisons are strict and uniform in the choice of ladder.
The two translations need not be inverse at individual arguments.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper
open Ordinal Wilken2021
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}
variable (L : Ladder Ω)
include L

open ConeDownJointStack (nestN rank_bo height_eq gain_limit_eq bracket estimate)
open ConeDownOpusObstruction (L H)
open ConeBuchholzNCardinal (capN)
open BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.Lanes.AstraA LogicUnity.TrackA.Raw

theorem tower_eq (base : Ω 0 = 1) : oneInf Ω = DotBuchholzReference.O :=
  le_antisymm (ConeWilkenCompare.oneInf_le_O L base) (cut_le_oneInf L)

theorem rank_tower (base : Ω 0 = 1) : HasRankRaw Named.bo (oneInf Ω) :=
  (tower_eq L base).symm ▸ rank_bo

theorem height_tower (base : Ω 0 = 1) : DotConeCompactRank.Bheight = oneInf Ω :=
  height_eq.trans (tower_eq L base).symm

theorem gain_tower (base : Ω 0 = 1) : BOGainSeriesValue.ν = oneInf Ω :=
  gain_limit_eq.trans (tower_eq L base).symm

theorem tower_sandwich (base : Ω 0 = 1) {n m : ℕ} (h : n+2 ≤ 2^m) :
    thetaSup Ω (n+1) 0 < nestN (n+1) 0 (capN (n+1)) ∧
    nestN (n+1) 0 (capN (n+1)) ≤ H m ∧ H m ≤ fundamentalGain m ∧
    fundamentalGain m < ConeDownOpusObstruction.L (2^(m+1)+1) ∧
    ConeDownOpusObstruction.L (2^(m+1)+1) < thetaSup Ω (2^(m+1)+1+2) 0 :=
  ⟨ConeWilkenCompare.thetaSup_lt_cap L base (Nat.zero_lt_succ n),
    (bracket estimate h).2.1,(ConeDownJointStack.comparison h).2.1,
    (ConeDownJointStack.comparison h).2.2,index_lt_thetaSup L _⟩

omit L in
theorem W_eq_O : oneInf stdΩ = DotBuchholzReference.O := tower_eq stdLadder stdΩ_zero

omit L in
theorem B_eq_W : BOGainSeriesValue.ν = oneInf stdΩ := gain_tower stdLadder stdΩ_zero

omit L in
theorem rank_BO_W : HasRankRaw Named.bo (oneInf stdΩ) := rank_tower stdLadder stdΩ_zero


end LogicUnity.CrossRepo.ConeWilkenUpper

#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.tower_eq
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.rank_tower
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.height_tower
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.gain_tower
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.tower_sandwich
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.W_eq_O
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.B_eq_W
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.rank_BO_W

