import LogicUnity.CrossRepo.ImageCoreCofinalLiftStrideTests

/-!
# Three short joint tests

All three projections use only finite reflection. In the
stride-two test the request interval is empty. Neither of the
stride-four tests is suitable for completion.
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

def Link (xs : List Ω) (r : ℕ) (a b : Ω) :=
  ∃ j, xs[j]? = some a ∧ xs[j+r]? = some b

theorem closed_pair (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (alt : a < t) (tb : t ⋖ b) (bly : b < y) (yz : y < z)
    (i0 : Link xs (n*l) a b) (i1 : Link xs (n*l) t y) :
    Fact [a,t,b,y,z] 2 := by
  have sh : ShapedFacts.Shape [a,t,b,y,z] 2 := by
    have := tb.1
    simp [ShapedFacts.Shape]
    grind
  have r : Refl (BelowR Fact z) [a,t,b,y] z 2 := by
    apply stride_refl h hd (by simp) n
    intro j s t p u
    have q := (List.getElem?_eq_some_iff.mp u).1
    simp only [List.length_cons,List.length_nil] at q
    have : j ≤ 1 := by omega
    interval_cases j
    · simp at p u
      subst s t
      exact i0
    · simp at p u
      subst s t
      exact i1
  apply coinduct z {([a,t,b,y,z],2)} _ ([a,t,b,y,z],2) rfl
  rintro j rfl
  refine ⟨rfl,⟨sh,r,by simp⟩,?_⟩
  intro _ us req
  obtain ⟨u,k⟩ := List.exists_mem_of_ne_nil _ req.1
  exact (tb.2 ((req.2.2 _ k).1 _ (by simp)) ((req.2.2 _ k).2 _ (by simp))).elim

theorem two_links (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (alt : a < t) (tv : t < v) (vw : v < w) (wb : w < b) (bly : b < y) (yz : y < z)
    (i0 : Link xs (n*l) a b) (i1 : Link xs (n*l) t y) :
    Fact [a,t,v,w,b,y,z] 4 := by
  have sh : ShapedFacts.Shape [a,t,v,w,b,y,z] 4 := by
    simp [ShapedFacts.Shape]
    grind
  have r : Refl (BelowR Fact z) [a,t,v,w,b,y] z 4 := by
    apply stride_refl h hd (by simp) n
    intro j s t p u
    have q := (List.getElem?_eq_some_iff.mp u).1
    simp only [List.length_cons,List.length_nil] at q
    have : j ≤ 1 := by omega
    interval_cases j
    · simp at p u
      subst s t
      exact i0
    · simp at p u
      subst s t
      exact i1
  exact fact_of_basic (c:=z) rfl ⟨sh,r,by simp⟩ (by simp [Suitable])

theorem three_links (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (av : a < v) (vt : v < t) (tw : t < w) (wb : w < b) (bc : b < c) (cy : c < y) (yz : y < z)
    (i0 : Link xs (n*l) a b) (i1 : Link xs (n*l) v c) (i2 : Link xs (n*l) t y) :
    Fact [a,v,t,w,b,c,y,z] 4 := by
  have sh : ShapedFacts.Shape [a,v,t,w,b,c,y,z] 4 := by
    simp [ShapedFacts.Shape]
    grind
  have r : Refl (BelowR Fact z) [a,v,t,w,b,c,y] z 4 := by
    apply stride_refl h hd (by simp) n
    intro j s t p u
    have q := (List.getElem?_eq_some_iff.mp u).1
    simp only [List.length_cons,List.length_nil] at q
    have : j ≤ 2 := by omega
    interval_cases j
    · simp at p u
      subst s t
      exact i0
    · simp at p u
      subst s t
      exact i1
    · simp at p u
      subst s t
      exact i2
  exact fact_of_basic (c:=z) rfl ⟨sh,r,by simp⟩ (by simp [Suitable])

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.closed_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.two_links
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.three_links

