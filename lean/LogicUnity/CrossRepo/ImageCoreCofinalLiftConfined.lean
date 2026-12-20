import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitUnification

/-!
# Finite guards inside the interval between consecutive cuts

Every crossing of a label strictly inside the interval can be
witnessed with a roof at most its right endpoint. Finite supports
therefore force the image of any chosen interior label to remain
on the same side as the left endpoint of every target cut.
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


def Confined (d x y : Ω) :=
  ∃ F : Finset Ω, (∀ t ∈ F, t ≤ x) ∧ d ∈ F ∧ y ∈ F ∧
    ∀ b f, PosCopy b F f → ∀ r, Cut r → f d < r → f y < r

theorem confined_le (dx : d < x) (yd : y ≤ d) : Confined d x y := by
  refine ⟨{d,y},by simp [dx.le,(yd.trans dx.le)],by simp,by simp,?_⟩
  intro _ f k r _ l
  rcases yd.lt_or_eq with a|rfl
  exacts [(k.1 _ (by simp) _ (by simp) a).trans l,l]

theorem Confined.row (k : Confined d x a) (s : Cut x)
    (ax : a < x) (v : Fact (xs ++ [z]) l) (n : l < xs.length)
    (i : a ∈ xs) (j : y ∈ xs) (zx : z ≤ x) (ty : p ≤ y) : Confined d x p := by
  obtain ⟨F,b,h,m,u⟩ := k
  let H := insert p (F ∪ (xs ++ [z]).toFinset)
  have sub : F ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have mem (t) (e : t ∈ xs ++ [z]) : t ∈ H := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (List.mem_toFinset.mpr e))
  have lim (t) (e : t ∈ xs) : t < x := by
    have w := s v (by simp;omega) ⟨a,by simp [i],ax⟩
    rw [List.dropLast_concat] at w
    exact w t e
  have hp : p ∈ H := Finset.mem_insert_self ..
  refine ⟨H,?_,sub h,hp,?_⟩
  · intro t o
    rcases Finset.mem_insert.mp o with rfl|o
    · exact ty.trans (lim _ j).le
    rcases Finset.mem_union.mp o with t|t
    · exact b _ t
    exact (List.mem_append.mp (List.mem_toFinset.mp t)).elim (fun e => (lim _ e).le)
      (fun e => (List.mem_singleton.mp e).le.trans zx)
  intro b' f g r c fd
  have t := g.2.2 _ _ mem v
  rw [List.map_append,List.map_singleton] at t
  have q := c t (by simp;omega) ⟨f a,by simp [List.mem_map_of_mem (f:=f) i],
    u _ _ (posCopy_mono_subset g sub) _ c fd⟩
  rw [List.dropLast_concat] at q
  have hy := q _ (List.mem_map_of_mem (f:=f) j)
  rcases ty.lt_or_eq with l|rfl
  exacts [(g.1 _ hp _ (mem _ (by simp [j])) l).trans hy,hy]


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Confined.row
