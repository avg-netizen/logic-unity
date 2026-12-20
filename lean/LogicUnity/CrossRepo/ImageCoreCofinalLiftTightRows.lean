import LogicUnity.CrossRepo.ImageCoreCofinalLiftTightReflection

/-!
# Reconstructing the three short tests at their first possible roof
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


variable {t v w : Ω}

theorem tight_shape (reg : Reg Ω) (h : Fact (xs ++ [y] ++ [z]) l)
    (low : ∀ u ∈ xs, u < x) : ShapedFacts.Shape (xs ++ [x] ++ [stepUp reg x]) l := by
  have k := (List.pairwise_append.mp (List.pairwise_append.mp (fact_shape h).1).1).1
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨k,by simp,?_⟩,by simp,?_⟩,
    by simpa using (fact_shape h).2⟩
  · intro u i s j
    rw [List.mem_singleton.mp j]; exact low _ i
  intro u i s j
  rw [List.mem_singleton.mp j]
  rcases List.mem_append.mp i with a|a
  · exact (low _ a).trans (cov_step reg _).1
  rw [List.mem_singleton.mp a]; exact (cov_step reg _).1

theorem tight_low (h : Fact (xs ++ [b] ++ [y] ++ [z]) l) (bx : b < x) :
    ∀ u ∈ xs ++ [b], u < x := by
  have j := (List.pairwise_append.mp (List.pairwise_append.mp (fact_shape h).1).1).1
  intro u i
  rcases List.mem_append.mp i with v|v
  · exact ((List.pairwise_append.mp j).2.2 _ v _ (List.mem_singleton_self _)).trans bx
  exact (List.mem_singleton.mp v).trans_lt bx

theorem tight_gap (reg : Reg Ω) (h : Fact [a,t,b,y,z] 2) (tb : t ⋖ b)
    (bx : b < x) (r : Reach x y) : Fact [a,t,b,x,stepUp reg x] 2 := by
  have k : Fact ([a,t] ++ [b] ++ [y] ++ [z]) 2 := h
  have low := tight_low k bx
  apply coinduct (stepUp reg x) {([a,t,b,x,stepUp reg x],2)} _
    ([a,t,b,x,stepUp reg x],2) rfl
  rintro i rfl
  refine ⟨rfl,⟨tight_shape reg k low,tight_refl (a:=a) reg k (by simp) rfl low r,
    by simp⟩,?_⟩
  intro _ us req
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ req.1
  exact (tb.2 ((req.2.2 _ m).1 _ (by simp)) ((req.2.2 _ m).2 _ (by simp))).elim

theorem tight_two (reg : Reg Ω) (h : Fact [a,t,v,w,b,y,z] 4)
    (bx : b < x) (r : Reach x y) : Fact [a,t,v,w,b,x,stepUp reg x] 4 := by
  have k : Fact ([a,t,v,w] ++ [b] ++ [y] ++ [z]) 4 := h
  have low := tight_low k bx
  exact fact_of_basic (c:=stepUp reg x) rfl
    ⟨tight_shape reg k low,tight_refl (a:=a) reg k (by simp) rfl low r,
      by simp⟩ (by simp [Suitable])

theorem tight_three (reg : Reg Ω) (h : Fact [a,v,t,w,b,c,y,z] 4)
    (cx : c < x) (r : Reach x y) : Fact [a,v,t,w,b,c,x,stepUp reg x] 4 := by
  have k : Fact ([a,v,t,w,b] ++ [c] ++ [y] ++ [z]) 4 := h
  have low := tight_low k cx
  exact fact_of_basic (c:=stepUp reg x) rfl
    ⟨tight_shape reg k low,tight_refl (a:=a) reg k (by simp) rfl low r,
      by simp⟩ (by simp [Suitable])

theorem three_two (h : Fact [a,v,t,w,b,c,y,z] 4) : Fact [a,v,t,w,b,c,z] 4 := by
  have u : Fact ([a,v,t,w,b,c,y] ++ [z]) 4 := h
  have k := List.pairwise_iff_getElem.mp (fact_shape h).1
  exact two_links (a:=a) (n:=1) u rfl (k 0 1 (by simp) (by simp) (by decide))
    (k 1 2 (by simp) (by simp) (by decide)) (k 2 3 (by simp) (by simp) (by decide))
    (k 3 4 (by simp) (by simp) (by decide)) (k 4 5 (by simp) (by simp) (by decide))
    (k 5 7 (by simp) (by simp) (by decide)) ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_two
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_three
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.three_two

