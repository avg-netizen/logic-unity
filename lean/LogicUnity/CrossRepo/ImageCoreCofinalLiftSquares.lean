import LogicUnity.CrossRepo.ImageCoreCofinalLiftTwoGaps

/-!
# The unique completion shape through gap two

It occupies five successive positions at stride two. Its reflection
clause reduces to the width-one test, and there is no point strictly
between its second entry and the pivot from which to make a request.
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


def Square (reg : Reg Ω) (G : Finset Ω) :=
  ∃ x, (∀ i ≤ 4, run reg x i ∈ G) ∧ Width reg 1 x (run reg x 2)

variable {reg : Reg Ω}

theorem square_fact (h : Width reg 1 x (run reg x 2)) :
    Fact [x,run reg x 1,run reg x 2,run reg x 3,run reg x 4] 2 := by
  let a := run reg x 1
  let b := run reg x 2
  let c := run reg x 3
  let d := run reg x 4
  let zs := [x,a,b,c,d]
  have u : x < a := (run_cov reg _ 0).1
  have v : a ⋖ b := run_cov reg x 1
  have w : b < c := (run_cov reg _ 2).1
  have t : c < d := (run_cov reg _ 3).1
  have s : ShapedFacts.Shape zs 2 := by
    simp [ShapedFacts.Shape,zs,u,v.1,w,t,u.trans v.1,(u.trans v.1).trans w,
      ((u.trans v.1).trans w).trans t,v.1.trans w,(v.1.trans w).trans t,w.trans t]
  have eq : run reg b (1+1) = d := by unfold b d;rw [run_plus]
  have r : Aligned reg zs 2 1 x b := by
    intro i p q j k
    have l := (List.getElem?_eq_some_iff.mp k).choose
    have e : i+2 < 4 := by simpa [zs] using l
    have : i ≤ 1 := by omega
    interval_cases i
    · simp [zs] at j k
      exact ⟨0,by decide,j.symm,k.symm⟩
    simp [zs] at j k
    exact ⟨1,by decide,j.symm,k.symm.trans (show run reg b 1 = c by unfold b c;rw [run_plus]).symm⟩
  have refl : Refl (BelowR Fact d) zs.dropLast d 2 := by
    rw [← eq]
    exact h.reflect (by simp [zs]) r
  apply coinduct d {(zs,2)} _ (zs,2) rfl
  rintro z rfl
  refine ⟨rfl,⟨s,refl,by simp⟩,?_⟩
  intro _ us req
  obtain ⟨q,j⟩ := List.exists_mem_of_ne_nil _ req.1
  exact (v.2 ((req.2.2 _ j).1 _ (by simp [zs])) ((req.2.2 _ j).2 _ (by simp [zs]))).elim

theorem Square.completion (h : Square reg G) : HasCompletion G := by
  obtain ⟨x,j,k⟩ := h
  exact ⟨_,_,by simp [show x ∈ G from j 0 (by decide),j 1 (by decide),j 2 (by decide),
    j 3 (by decide),j 4 (by decide)],square_fact k,by simp [Suitable]⟩

theorem two_pins (h : Fact zs l) (k : Suitable zs l) (last : zs.getLast? = some z)
    (lim : z ≤ run reg (zs[l]'(by have := k.1;omega)) 2) : l = 2 := by
  have len := k.1
  have pos := k.2
  by_contra! e
  have ne : zs ≠ [] := by intro j; simp [j] at len
  have pw := List.pairwise_iff_getElem.mp (fact_shape h).1
  have u := pw l (l+1) (by omega) (by omega) (by omega)
  have v := pw (l+1) (l+2) (by omega) (by omega) (by omega)
  have w : zs[l+2]'(by omega) < z := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.getLast_eq_getElem ne]
    exact pw _ _ _ _ (by omega)
  have m : run reg (zs[l]'(by omega)) 1 ≤ zs[l+1]'(by omega) :=
    le_of_not_gt fun j => (run_cov reg _ 0).2 u j
  exact (run_cov reg _ 1).2 (m.trans_lt v) (w.trans_le lim)

theorem UpperBound.square (b : UpperBound reg G 2) (h : HasCompletion G) : Square reg G := by
  obtain ⟨zs,l,sub,t,s⟩ := h
  have len := s.1
  have pos := s.2
  have ne : zs ≠ [] := by intro j; simp [j] at len
  have last := List.getLast?_eq_some_getLast ne
  have p := pivot_triple t (by omega) last
  have lim := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _))
    _ (sub _ (List.getLast_mem ne)) p
  have eq := two_pins t s last lim
  subst l
  let x := zs[0]'(by omega)
  let y := zs[2]'(by omega)
  let z := zs.getLast ne
  have pw := List.pairwise_iff_getElem.mp (fact_shape t).1
  have u : y < zs[3]'(by omega) := pw _ _ _ _ (by omega)
  have v : zs[3]'(by omega) < z := by
    unfold z;rw [List.getLast_eq_getElem ne];exact pw _ _ _ _ (by omega)
  have q : run reg y 1 ≤ zs[3]'(by omega) := le_of_not_gt fun j => (run_cov reg _ 0).2 u j
  have r : run reg y 2 = z := (le_of_not_gt fun j => (run_cov reg _ 1).2
    (q.trans_lt v) j).antisymm lim
  have w : zs[3]'(by omega) = run reg y 1 := (le_of_not_gt fun j =>
    (run_cov reg _ 1).2 j (v.trans_eq r.symm)).antisymm q
  have last' : zs.getLast? = some (run reg y (1+1)) := by rw [r];exact last
  have e : run reg x 2 = y := finite_completion_adjacent t s last'
  have m : zs[1]'(by omega) = run reg x 1 := finite_offset t last (m:=1) (by omega) w
  refine ⟨x,?_,?_⟩
  · intro i j
    interval_cases i
    · exact sub _ (List.getElem_mem _)
    · rw [← m];exact sub _ (List.getElem_mem _)
    · rw [e];exact sub _ (List.getElem_mem _)
    · rw [show run reg x 3 = run reg (run reg x 2) 1 from (run_plus reg x 2 1).symm,e,← w]
      exact sub _ (List.getElem_mem _)
    rw [show run reg x 4 = run reg (run reg x 2) 2 from (run_plus reg x 2 2).symm,e,r]
    exact sub _ (List.getLast_mem ne)
  rw [e,width_iff,r]
  exact p


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.square_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Square.completion
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.two_pins
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UpperBound.square
