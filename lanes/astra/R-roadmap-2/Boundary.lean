import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathCalibrateLarge
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

namespace LogicUnity.CrossRepo.RoadmapBoundary
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem level_zero : ceilingAt (stage (fun x => ε_ x) 0) = largeVeblen (coreBound+1) := by
  rw [PointerCover.Stack.stage, Function.iterate_zero_apply]
  exact BOPath.Calibration.large_value

theorem omitted {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (n : ℕ) (p : Mixed) :
    p.rank F ≠ ceilingAt (stage F n) := by
  by_cases h : n+1 < p.grade
  · exact (Mixed.above g p h).ne'
  · exact (Four.upper g p.shape (le_of_not_gt h)).ne

theorem interior {T : ℕ → Pat} {F : O → O} (g : Jumps T F) :
    coreBound + 1 < ceilingAt F := by
  have v := isPrincipal_add_omega0_opow (ceilingAt F)
  rw [ceiling_eps g] at v
  exact v (ceiling_spec g).1.1 (ceiling_high g)

theorem missed_succ {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (p : Mixed) (l : p.legal) :
    p.rank F ≠ coreBound+1 := by
  have v := isPrincipal_add_omega0_opow (p.rank F)
  rw [(Mixed.exact g p l).eps] at v
  intro e
  rw [e] at v
  exact (lt_irrefl _) (v (lt_add_one _) (strong.trans (lt_add_one _)))

theorem exists_inside : ∃ P, Valid P ∧ HasRankRaw P (coreBound+1) := by
  have h := large_block
  apply BOPath.Projection.all_spectrum.mpr
  exact (interior epsilon_jump).trans (BOPath.Projection.below_all h.root.valid h.rank)

#print axioms level_zero
#print axioms omitted
#print axioms interior
#print axioms missed_succ
#print axioms exists_inside
end LogicUnity.CrossRepo.RoadmapBoundary
