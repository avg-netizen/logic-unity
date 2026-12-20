import LogicUnity.CrossRepo.ImageCoreCofinalLiftFinitePivot

/-!
# A strict reach bound on fixed failures

Projection to the head and pivot controls the entire completion if
the head cannot reach beyond the first limit past the pivot.
A terminal truth at the least positive core that fails in every
earlier tail must have a head reaching strictly beyond the first
limit past the jump threshold.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem Holes.beyond (v : Holes D xs l) (hd : xs.head? = some a) :
    Beyond reg a (xs[l]'(v.nontrivial reg)) D := by
  have ad := before_last v.1 _ (List.mem_of_head? hd)
  exact ⟨ad,pivot_at v.1 hd (List.getElem?_eq_getElem _),reachMax_lt_D reg ad⟩

theorem Holes.triple (v : Holes D xs l) (hd : xs.head? = some a)
    (s : Suitable (xs ++ [D]) l) (p : xs[l]? = some b)
    (lim : E a ≤ crest reg b) : Holes D [a,b] 1 := by
  have ad := before_last v.1 _ (List.mem_of_head? hd)
  have safe : Safe a (crest reg b) :=
    fun i h k _ j => (safe_reachMax ad i h k _ j).trans_le lim
  have t := pivot_at v.1 hd p
  have e := positive_space reg (triple_shape t).2
  refine ⟨t,?_⟩
  intro q r
  obtain ⟨y,u,m,j⟩ := v.2 _ (max_lt r e)
  exact ⟨y,u,(le_max_left ..).trans_lt m,fun h => j
    ((finite_pivot_iff v.1 s hd safe p ((le_max_right ..).trans m.le)).mpr h)⟩

theorem Holes.long_pivot (v : Holes D xs l) (hd : xs.head? = some a)
    (s : Suitable (xs ++ [D]) l) (p : xs[l]? = some b)
    (short : b < crest reg J) : crest reg b < E a := by
  by_contra! lim
  have t := v.triple reg hd s p lim
  have ab := (triple_shape (pivot_at v.1 hd p)).1
  have n := (t.suitable reg (by simpa using And.intro (ab.trans short) short)).2
  omega

theorem Holes.strict (v : Holes D xs l) (hd : xs.head? = some a) :
    crest reg J < E a := by
  by_contra! lim
  have ad := before_last v.1 _ (List.mem_of_head? hd)
  have low (x) (i : x ∈ xs) := (proper_strict v.1 (v.nontrivial reg) hd ad _ i).trans_le lim
  have s := v.suitable reg low
  have n := v.nontrivial reg
  have u := v.long_pivot reg hd s (List.getElem?_eq_getElem n) (low _ (List.getElem_mem n))
  exact u.not_ge (lim.trans (crest_mono reg (v.suitable_pivot reg s)))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.beyond
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.long_pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.strict

