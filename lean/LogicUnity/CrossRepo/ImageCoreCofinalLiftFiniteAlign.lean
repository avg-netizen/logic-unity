import LogicUnity.CrossRepo.ImageCoreCofinalLiftPointerException

/-!
# Reflection with all finite successor constraints

A true triple at an arbitrary roof forces every available finite
string over the pivot to move onto the corresponding string over
the head. This remains true in the presence of arbitrary additional
tests all the way up to the roof.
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


variable {reg : Reg Ω}

theorem follow_run (h : Fact [a,b,z] 1) (t : run reg b n < z)
    (low : ∀ x ∈ F, x < z) :
    ∃ f, PosCopy a F f ∧ (∀ i ≤ n, f (run reg b i) = run reg a i) ∧
      ∀ x ∈ F, f x < z := by
  have w : Width reg n a b := ⟨z,t,h⟩
  have marks (i : ℕ) : ∃ r, i < n → r < a ∧ Fact [r,b,run reg b (i+1)] 1 ∧
      ∀ y, ¬Width reg (i+1) r y := by
    by_cases j : i < n
    · obtain ⟨r,l,_,v,q⟩ := (w.mono (Nat.succ_le_of_lt j)).marker (F:=∅) (by simp)
      exact ⟨r,fun _ => ⟨l,(v.trans (w.mono j.le)).row,q⟩⟩
    exact ⟨a,fun e => (j e).elim⟩
  choose r u using marks
  let G := F ∪ ((Finset.range n).image r ∪ (Finset.range (n+1)).image (run reg b))
  have sub : F ⊆ G := Finset.subset_union_left
  have ir (i) (j : i < n) : r i ∈ G := by
    have v := Finset.mem_image_of_mem r (Finset.mem_range.mpr j)
    simp [G,v]
  have ip (i) (j : i ≤ n) : run reg b i ∈ G := by
    have v := Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (Nat.lt_succ_of_le j))
    simp [G,v]
  have ib : b ∈ G := ip 0 (Nat.zero_le _)
  obtain ⟨ab,bz⟩ := triple_shape h
  have lim (x) (i : x ∈ G) : x < z := by
    simp only [G,Finset.mem_union] at i
    rcases i with i|i|i
    · exact low _ i
    · obtain ⟨j,y,rfl⟩ := Finset.mem_image.mp i
      exact (u _ (Finset.mem_range.mp y)).1.trans (ab.trans bz)
    obtain ⟨j,y,rfl⟩ := Finset.mem_image.mp i
    exact ((run_strict reg b).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp y))).trans_lt t
  obtain ⟨f,k,e,l⟩ := (triple_iff ab bz).mp h _ ib lim
  have shift (i) (j : i ≤ n) : f (run reg b i) = run reg a i := by
    refine le_antisymm ?_ (run_le_of_map reg (fun v l =>
      k.1 _ (ip v (by omega)) _ (ip (v+1) (by omega)) (run_cov reg _ _).1) e.ge)
    cases i with
    | zero => exact e.le
    | succ i =>
      have m := Nat.lt_of_succ_le j
      obtain ⟨l,g,d⟩ := u i m
      have row := k.2.2 [r i,b,run reg b (i+1)] 1 (by simp [ir _ m,ib,ip _ j]) g
      simp only [List.map_cons,List.map_nil,e,k.2.1 _ (ir _ m) l] at row
      exact le_of_not_gt fun t => d a ⟨_,t,row⟩
  exact ⟨f,posCopy_mono_subset k sub,shift,fun _ i => l _ (sub i)⟩

theorem bounded_aligned (h : Fact zs l) (last : zs.getLast? = some c)
    (u : l+2 ≤ zs.length) 
    (low : ∀ x ∈ zs.dropLast, x ≤ run reg (zs[l]'(by omega)) n) :
    Aligned reg zs l n (zs[0]'(by omega)) (zs[l]'(by omega)) := by
  intro i x y ix iy
  have upper := low _ (List.mem_of_getElem? iy)
  rw [List.getElem?_eq_some_iff] at ix iy
  obtain ⟨v,rfl⟩ := ix
  obtain ⟨w,rfl⟩ := iy
  have z : i+l+2 ≤ zs.length := by simp at w; omega
  rw [List.getElem_dropLast,List.getElem_dropLast]
  by_cases j : i = 0
  · subst i
    exact ⟨0,by omega,rfl,by simp [run]⟩
  have pw := List.pairwise_iff_getElem.mp (fact_shape h).1
  have lt := pw l (i+l) (by omega) (by omega) (by omega)
  rw [List.getElem_dropLast] at upper
  obtain ⟨r,m,k⟩ := run_index lt upper
  exact ⟨_,Nat.succ_le_of_lt m,finite_offset h last z k.symm,k.symm⟩

theorem Aligned.reflect (v : Aligned reg zs l n a b)
    (u : a ∈ zs.dropLast) (h : Fact [a,b,z] 1) (t : run reg b n < z) :
    Refl (BelowR Fact z) zs.dropLast z l := by
  intro F low
  obtain ⟨f,k,s,e⟩ := follow_run h t low
  refine ⟨f,k.1,fun _ i r => k.2.1 _ i (r _ u),?_,?_⟩
  · intro i x y ix iy _
    obtain ⟨j,m,rfl,rfl⟩ := v _ _ _ ix iy
    exact s _ m
  intro ys m h onF
  refine ⟨k.2.2 _ _ onF h.1,?_⟩
  intro z j
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? j)
  exact e _ (onF _ i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.follow_run
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.bounded_aligned
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Aligned.reflect

