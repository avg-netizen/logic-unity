import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarlyCoverage

/-!
# Proper labels lie strictly before the greatest reached point

All proper entries of a nontrivial true row lie in the reach of
the head. Equality with the last reached point is impossible.
The final proper entry has an earlier aligned target. Including
a finite witness of the end of reach in its reflection test
would move that entire witness strictly below the end.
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
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

theorem proper_reached (h : Fact (xs ++ [z]) l) (n : l < xs.length)
    (hd : xs.head? = some a) (j : x ∈ xs) : Reach a x := by
  have k : l+1 < (xs ++ [z]).length := by simp;omega
  have v := reach_member h k (p:=x) (by rw [List.dropLast_concat];exact j)
  rw [List.getElem_append_left (by omega)] at v
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hd
  exact (Option.some.inj hd) ▸ v

theorem aligned_strict (h : Fact (xs ++ [z]) l) (n : l < xs.length)
    (hd : xs.head? = some a) (ad : a < D)
    (i : ℕ) (u : xs[i]? = some x) (v : xs[i+l]? = some y) : y < E a := by
  have sub (t) (j : t ∈ xs) := proper_reached h n hd j
  have ty := sub _ (List.mem_of_getElem? v)
  refine (reach_le_reachMax reg ad ty).lt_of_ne ?_
  intro eq
  have xy : x < y := by
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp u
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp v
    have pos := (fact_shape h).2.1
    exact List.pairwise_iff_getElem.mp (List.pairwise_append.mp (fact_shape h).1).1
      _ _ a b (by omega)
  obtain ⟨A,w⟩ := exists_wall ad
  have yz := before_last h _ (List.mem_of_getElem? v)
  have low (t) (j : t ∈ insert y A) : t < z :=
    (Finset.mem_insert.mp j).elim (fun e => e.trans_lt yz)
      (fun g => ((w.1 _ g).trans_eq eq.symm).trans_lt yz)
  have r := (fact_unfold (c:=z) (by simp) h).1.2.1
  rw [List.dropLast_concat] at r
  obtain ⟨f,_,m,e,t,k⟩ := bounded_refl (before_last h) r low
  have b : PosCopy a (insert y A) f :=
    ⟨m,fun _ j o => e _ j (fun _ j => o.trans_le (sub _ j).1),fun _ _ a b => k _ _ b a⟩
  have iy : y ∈ insert y A := Finset.mem_insert_self _ _
  have lt := (t _ _ _ u v iy).trans_lt (xy.trans_eq eq)
  apply w.2 _ (posCopy_mono_subset b (Finset.subset_insert ..))
  intro p j
  exact ((w.1 _ j).trans_eq eq.symm).lt_or_eq.elim
    (fun o => (m _ (Finset.mem_insert_of_mem j) _ iy o).trans lt)
    (fun o => (congrArg f o).trans_lt lt)

theorem proper_strict (h : Fact (xs ++ [z]) l) (n : l < xs.length)
    (hd : xs.head? = some a) (ad : a < D) : ∀ x ∈ xs, x < E a := by
  intro t j
  obtain ⟨i,e,rfl⟩ := List.mem_iff_getElem.mp j
  rcases lt_or_ge i l with k|k
  · have w := List.pairwise_iff_getElem.mp (List.pairwise_append.mp (fact_shape h).1).1
      _ _ e n k
    exact w.trans_le (reach_le_reachMax reg ad (proper_reached h n hd (List.getElem_mem _)))
  exact aligned_strict h n hd ad (i-l) (List.getElem?_eq_getElem (by omega))
    (by rw [Nat.sub_add_cancel k,List.getElem?_eq_getElem e])

theorem safe_reachMax (ad : a < D) : Safe a (E a) := by
  intro xs z l hd h s
  exact proper_strict h (by have t := s.1;have w := s.2;simp at t;omega) hd ad

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.aligned_strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.proper_strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.safe_reachMax

