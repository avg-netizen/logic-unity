import LogicUnity.CrossRepo.BOPathSeriesHeights

/-!
# Sharp range of the single-step height transformation

Exponentiation sends C + ε₀ exactly to the top of the larger
order. Thus the strict input cutoff is internal to the order.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open Ordinal
open Alexander313.Carlson (coreBound)
open Above (power top gain_pos)
open BOCalibrationEndpoint (fundamentalGain)

theorem core_fixed : (ω : O)^coreBound = coreBound := by
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  have e := hasRankRaw_unique BOCalibrationEndpoint.bo_rank_exact_fundamental_gains
    HeightWilkenTrace.rank_coreBound
  nth_rw 1 [← e]
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro j
  have q := Notation.veblen_lt gain_pos
    ((Notation.gain_lt j).trans (Notation.window_lt j))
  rw [veblen_zero_apply] at q
  exact q.le

theorem core_large : (ε₀ : O) < coreBound := by
  have l : 1 < coreBound := by simpa using Notation.veblen_lt gain_pos gain_pos
  exact Notation.veblen_lt l gain_pos

noncomputable def cutoff : O := coreBound + ε₀

theorem interior : cutoff < top := by
  have l : (2 : O) < ε₀ := (natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
  apply lt_trans _ ((isNormal_mul_right gain_pos).strictMono l)
  rw [← one_add_one_eq_two,mul_add_one,mul_one]
  exact (isNormal_add_right _).strictMono core_large

theorem boundary : (ω : O)^cutoff = top := by
  rw [cutoff,opow_add,core_fixed,omega0_opow_epsilon,top]

theorem range_iff : (ω : O)^a < top ↔ a < cutoff := by
  rw [← boundary]
  exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt

theorem above_bound (n : ℕ) :
    (ω : O) ^ (coreBound + power n) = Ordinal.typein below (atRoot (n+1)) := by
  rw [atRoot_pos,opow_add,core_fixed,Above.power_next]

theorem cutoff_sup : (⨆ n, coreBound + power n) = cutoff := by
  rw [← Ordinal.add_iSup,Above.sup_power,cutoff]


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.core_fixed
#print axioms LogicUnity.CrossRepo.BOPath.Series.core_large
#print axioms LogicUnity.CrossRepo.BOPath.Series.interior
#print axioms LogicUnity.CrossRepo.BOPath.Series.boundary
#print axioms LogicUnity.CrossRepo.BOPath.Series.range_iff
#print axioms LogicUnity.CrossRepo.BOPath.Series.above_bound
#print axioms LogicUnity.CrossRepo.BOPath.Series.cutoff_sup
