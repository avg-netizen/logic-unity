import LogicUnity.CrossRepo.BOPathAboveSupremum

/-!
# Adding the rank of an entire isolated block

The stronger block condition, including the whole reachable cone,
is preserved by literal inflation. Thus a nested family of suffixes
can be used to present a translated interval of heights.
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


def stack (D F : Pat) := D ++ Lift D.length F

theorem stack_eq (D F : Pat) :
    base ++ stack D F = inflate (base++D) F := by
  simp [inflate,stack,base]

theorem Solid.sum (h : Solid D a) (k : Solid F b) :
    Solid (stack D F) (a+b) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simp only [stack,List.length_append]
    exact lt_of_lt_of_le h.pos (Nat.le_add_right ..)
  · rw [stack_eq]
    exact inflate_valid h.ok k.ok
  · rw [stack_eq]
    exact stable_after_copy k.ok k.st (List.prefix_append base D) h.st
  · apply isolated_append h.iso
    intro r m
    obtain ⟨s,v,rfl⟩ := List.mem_map.mp m
    exact BOReactivatedPointer.shell_shift (k.iso _ v) le_rfl
  · rw [stack_eq]
    exact add_isolated h.ok h.st k.ok k.iso h.rank k.rank
  rw [stack_eq]
  exact noDel_inflate h.ok h.st h.free k.ok k.iso k.free

def leaf : Pat := [nodeRow 0 3]

theorem leaf_solid : Solid leaf 1 := by
  refine ⟨oneBlock,start (by decide) ?_⟩
  intro i Q h
  have c : Raw.case (base++leaf)=.successor := by decide
  rw [rawStep,c] at h
  have r : i=0 ∧ base=Q := by simpa [leaf,base] using h
  rw [← r.2]
  apply start (by decide)
  intro m R u
  simp [rawStep,show Raw.case base=.zero by decide] at u

theorem leaf_power (n : ℕ) : Solid (climb leaf 3 n) (power n) := by
  simpa using leaf_solid.climb n


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.stack_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.sum
#print axioms LogicUnity.CrossRepo.BOPath.Above.leaf_solid
#print axioms LogicUnity.CrossRepo.BOPath.Above.leaf_power
