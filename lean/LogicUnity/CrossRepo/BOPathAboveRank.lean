import LogicUnity.CrossRepo.BOPathAboveAppend

/-!
# Exact multiplication by ω^(ω^n) on literal Qi blocks

The multiplier uses only n+1 additional pointer rows. At a successor
level one expansion repeats the preceding multiplier 2^(m+1) times.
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


def Multiplies (n : ℕ) := ∀ {D a}, Solid D a → Solid (attach D n) (a * factor n)

theorem times (t : Multiplies n) (h : Solid D a) (k : ℕ) :
    Solid (run D n k) (a * factor n ^ (k : O)) := by
  induction k with
  | zero => simpa [run_zero] using h
  | succ k ih =>
    rw [run_more h.pos,Nat.cast_succ,opow_add_one,← mul_assoc]
    exact t ih

theorem multiplies (n : ℕ) : Multiplies n := by
  induction n with
  | zero =>
    intro D a h
    rw [factor_zero]
    exact h.first
  | succ n ih =>
    intro D a h
    have v := ih h
    have s := point_gt h.pos
    have l : point D < point (attach D n) := by
      rw [attach,point_add,stair_len]
      omega
    have eq : attach D (n+1) = push (attach D n) (point D) := attach_succ D n
    have c : Raw.case (base++attach D (n+1)) = .limit := by
      rw [eq]
      exact tag _ s.le
    have g := expand h v.ok
    have r : HasRankRaw (base++attach D (n+1)) (a * factor (n+1)) := by
      rw [factor_succ,← dyadic (factor_gt n)]
      exact .lim _ _ c (fun i => g (i+1))
        (fun i => (times ih h (2^(i+1))).rank)
    have f : NoDel (base++attach D (n+1)) := limit_free c fun m =>
      ⟨_,g (m+1),(times ih h (2^(m+1))).free⟩
    rw [eq] at r f ⊢
    exact v.push s.le l r f


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.times
#print axioms LogicUnity.CrossRepo.BOPath.Above.multiplies
