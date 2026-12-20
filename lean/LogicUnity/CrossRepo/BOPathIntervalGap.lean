import LogicUnity.CrossRepo.BOPathIntervalStage

/-!
# Quantitative separation above the unstable alternative
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)
open Projection (stableSup all_spectrum stable_below below_stable upper)

theorem finite_sum (t : Full) (h : y<allRankSup) (n : ℕ) :
    y*n < posStageOneI := by
  induction n with
  | zero => simpa using pos t
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact shift_rank t ih h

theorem omega_blocks (t : Full) (h : y<allRankSup) : y*ω ≤ posStageOneI := by
  rw [← iSup_mul_natCast]
  exact Ordinal.iSup_le fun n => (finite_sum t h n).le

theorem left_absorbed (t : Full) (h : y<allRankSup) : y+posStageOneI=posStageOneI :=
  add_eq_right_iff_mul_omega0_le.mpr (omega_blocks t h)

theorem gap (t : Full) (h : stableSup<allRankSup) :
    allRankSup < stableSup*ω ∧ stableSup*ω ≤ posStageOneI := by
  refine ⟨?_,omega_blocks t h⟩
  have l := upper.trans_lt ((isNormal_add_right _).strictMono epsilon_lt)
  exact l.trans_le (by
    rw [←Ordinal.mul_two]
    exact mul_le_mul_right (by simpa using natCast_lt_omega0 2 |>.le) _)

theorem step (t : Full) (h : x<posStageOneI) : x+allRankSup≤posStageOneI := by
  letI : Nonempty {P : Pat // Valid P ∧ ∃ α : O, HasRankRaw P α} :=
    ⟨⟨_,Above.seed.ok,_,Above.seed.rank⟩⟩
  unfold allRankSup
  rw [Ordinal.add_iSup]
  refine Ordinal.iSup_le fun p => (shift_rank t h ?_).le
  exact Projection.below_all p.property.1 p.property.2.choose_spec


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.finite_sum
#print axioms LogicUnity.CrossRepo.BOPath.Interval.omega_blocks
#print axioms LogicUnity.CrossRepo.BOPath.Interval.left_absorbed
#print axioms LogicUnity.CrossRepo.BOPath.Interval.gap
#print axioms LogicUnity.CrossRepo.BOPath.Interval.step
