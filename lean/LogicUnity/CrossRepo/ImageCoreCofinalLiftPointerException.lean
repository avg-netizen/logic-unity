import LogicUnity.CrossRepo.ImageCoreCofinalLiftAdjacentAnswers

/-!
# The only possible successor obstruction

If the least escaping request at a head and roof has a
predecessor, its initial stride is exactly two. Every stable
answer to that predecessor has a true pointer. The next
point still gives a recurring expanded row but fails the
pointer. The original answer is therefore inactive.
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


theorem FirstEscape.stride_two (s : FirstEscape d p xs l x) (reg : Reg Ω) (e : a ⋖ x) :
    l = 2 := by
  have k := s.suitable.2
  exact k.eq_or_lt.resolve_right (fun t => s.limit reg (by omega) _ e) |>.symm

theorem FirstEscape.failed_pointer (s : FirstEscape d p xs l x) (reg : Reg Ω) (e : a ⋖ x)
    (v : StableOne d xs l a b) :
    PointerAt xs l b ∧ ¬Active b ∧
      ∃ y, b ⋖ y ∧ Recurs d (extendPair xs l x y) (l+1) ∧ ¬PointerAt xs l y := by
  have t := s.toSingleEscape.at_prev reg e
  have n := s.suitable.2
  have len := s.toSingleEscape.len
  obtain ⟨y,g,w⟩ := v.next reg len n s.head t s.asks e
  have r := skip_often len n t e.1 v w
  have no : ¬PointerAt xs l y := fun h => s.no y ((stable_one_iff len).mpr ⟨r,h⟩)
  have u := pointer_of_answer len v.1
  refine ⟨u,?_,y,g,r,no⟩
  rintro ⟨z,m,k⟩
  apply no
  intro j
  exact lift_fact (k.trim g.1.le (le_of_not_gt fun h => g.2 m h)) (u j)

theorem FirstEscape.succ (s : FirstEscape d p xs l x) (reg : Reg Ω) (e : a ⋖ x) :
    l = 2 ∧ ∃ b y, b ⋖ y ∧ ¬ Active b ∧ StableOne d xs l a b ∧
      Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
      Recurs d (extendPair xs l x y) (l+1) := by
  have t := s.stride_two reg e
  obtain ⟨b,u⟩ := s.stable (s.toSingleEscape.at_prev reg e) e.1
  obtain ⟨k,m,y,j,r,v⟩ := s.failed_pointer reg e u
  exact ⟨t,b,y,j,m,u,k t,fun h => v (fun _ => h),r⟩

theorem first_escape_cases (v : EscapeAt d p) (reg : Reg Ω) :
    ∃ xs l x, FirstEscape d p xs l x ∧
      ((∀ a, ¬a ⋖ x) ∨ (l = 2 ∧ ∃ a b y, a ⋖ x ∧ b ⋖ y ∧ ¬Active b ∧
        StableOne d xs l a b ∧ Fact (xs.drop l ++ [b]) 1 ∧ ¬Fact (xs.drop l ++ [y]) 1 ∧
        Recurs d (extendPair xs l x y) (l+1))) := by
  obtain ⟨xs,l,x,s⟩ := first_escape v
  refine ⟨xs,l,x,s,?_⟩
  by_cases u : ∃ a, a ⋖ x
  · obtain ⟨a,e⟩ := u
    obtain ⟨m,b,y,j,w⟩ := s.succ reg e
    exact .inr ⟨m,a,b,y,e,j,w⟩
  exact .inl (fun _ t => u ⟨_,t⟩)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstEscape.failed_pointer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstEscape.succ
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_escape_cases

