import LogicUnity.CrossRepo.BOPathAboveBase

/-!
# Factors of the iterated pointer construction

Successive factors satisfy M₀ = ω and Mₙ₊₁ = Mₙ^ω.
This calculation uses the actual positive dyadic child indices.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


noncomputable def factor (n : ℕ) : O := ω ^ (ω ^ (n : O))

theorem factor_zero : factor 0 = ω := by simp [factor]

theorem factor_succ (n : ℕ) : factor (n+1) = factor n ^ (ω : O) := by
  unfold factor
  rw [Nat.cast_succ,opow_add_one,opow_mul]

theorem factor_gt (n : ℕ) : 1 < factor n :=
  one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩

theorem dyadic {b : O} (p : 1 < b) (a : O) :
    (⨆ m : ℕ, a * b ^ ((2^(m+1) : ℕ) : O)) = a * b ^ (ω : O) := by
  have h : (⨆ n : ℕ, b ^ (n : O)) = b ^ (ω : O) :=
    apply_omega0_of_isNormal (isNormal_opow p)
  rw [← h,Ordinal.mul_iSup]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => a * b ^ (n : O)) (2^(m+1))
  refine Ordinal.iSup_le fun m => le_trans ?_ (Ordinal.le_iSup
    (fun n : ℕ => a * b ^ ((2^(n+1) : ℕ) : O)) m)
  have q : m ≤ 2^(m+1) := by have := Nat.lt_two_pow_self (n:=m+1); omega
  exact mul_le_mul_right (opow_le_opow_right p.pos (by exact_mod_cast q)) a

theorem factors (a : O) :
    (⨆ n : ℕ, a * factor n) = a * ω ^ (ω ^ (ω : O)) := by
  rw [← Ordinal.mul_iSup]
  exact congrArg (a * ·) (apply_omega0_of_isNormal
    ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)))


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.factor_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.factor_succ
#print axioms LogicUnity.CrossRepo.BOPath.Above.factor_gt
#print axioms LogicUnity.CrossRepo.BOPath.Above.dyadic
#print axioms LogicUnity.CrossRepo.BOPath.Above.factors
