import LogicUnity.CrossRepo.BOPathAboveClimb
import LogicUnity.CrossRepo.BOPathAboveBound

/-!
# A single nested sequence of roots cofinal in C times ε₀

Every root is an actual finite tape and has a rank without any
measure assumption.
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


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

def tape (n : ℕ) := base ++ climb gainBody 3 n

noncomputable def size (n : ℕ) := coreBound * power n
noncomputable def top : O := coreBound * ε₀

theorem roots (n : ℕ) : Root (tape n) := (seed.climb n).root

theorem ranks (n : ℕ) : HasRankRaw (tape n) (size n) := (seed.climb n).rank

theorem prefix_of_le (l : m ≤ n) : tape m <+: tape n := by
  obtain ⟨U,e⟩ := climb_prefix gainBody 3 l
  exact ⟨U,by rw [tape,tape,List.append_assoc,e]⟩

theorem sup_size : (⨆ n, size n) = top := by
  unfold size top
  rw [← Ordinal.mul_iSup,sup_power]

theorem size_lt (n : ℕ) : size n < top :=
  (isNormal_mul_right gain_pos).strictMono (power_lt n)

theorem top_le : top ≤ allRankSup := by
  rw [← sup_size]
  exact Ordinal.iSup_le fun n => below_all (roots n).valid (ranks n)

theorem beats : coreBound * ω ^ (ω ^ (ω : O)) < top := by
  have h := size_lt 3
  simpa only [size,show (3:ℕ)=0+1+1+1 from rfl,power_next,power_zero,opow_one] using h

theorem top_stage {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω] (M : SubtleOmega.NormalMeasure Ω) :
    top ≤ posStageOneI ∧ posStageOneI ≤ ImageCore.next (0 : O) :=
  ⟨top_le.trans (allRankSup_le_posStageOneI_of_normalMeasure M),posStageOneI_le_stageOneI⟩


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.roots
#print axioms LogicUnity.CrossRepo.BOPath.Above.ranks
#print axioms LogicUnity.CrossRepo.BOPath.Above.prefix_of_le
#print axioms LogicUnity.CrossRepo.BOPath.Above.sup_size
#print axioms LogicUnity.CrossRepo.BOPath.Above.size_lt
#print axioms LogicUnity.CrossRepo.BOPath.Above.top_le
#print axioms LogicUnity.CrossRepo.BOPath.Above.beats
#print axioms LogicUnity.CrossRepo.BOPath.Above.top_stage
