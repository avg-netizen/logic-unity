import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarlyTargets

/-!
# Distant roofs only need a strictly earlier parameter bound

For each nontrivial true row ending a full successor string
above the last permitted proper label q, there is a single
parameter p strictly below q sufficient for lowering the roof.
This includes the pointer and all future completion challenges.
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


omit [WellFoundedLT Ω] in
theorem Targets.mono (v : Targets p xs l) (w : p ≤ q) : Targets q xs l :=
  ⟨by obtain ⟨a,i,j⟩ := v.1; exact ⟨_,i,j.trans w⟩,
    fun _ _ _ m n => (v.2 _ _ _ m n).trans_le w⟩

variable (reg : Reg Ω)

theorem earlier_basic (v : Fact (xs ++ [z]) l) (long : l < xs.length)
    (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y ≤ q) :
    ∃ p < q, Targets p xs l ∧ (l = 3 → xs.length = 5 → Targets p (xs.drop 3) 1) := by
  obtain ⟨p,j,k⟩ := targets_earlier reg v long qz lim
  by_cases e : l = 3 ∧ xs.length = 5
  · obtain ⟨a,n⟩ := e
    obtain ⟨t,r⟩ := (fact_unfold (c:=z) (by simp) v).1.2.2 a (by simp [n])
    rw [List.drop_append_of_le_length (by omega)] at t r
    have m : Fact (xs.drop 3 ++ [z]) 1 :=
      fact_of_basic (c:=z) (by simp) ⟨t,r,by omega⟩ (by simp [Suitable])
    obtain ⟨s,u,w⟩ := targets_earlier reg m (by simp [n]) qz
      (fun _ o => lim _ (List.mem_of_mem_drop o))
    exact ⟨max p s,max_lt j u,k.mono (le_max_left ..),fun _ _ => w.mono (le_max_right ..)⟩
  exact ⟨p,j,k,fun h g => (e ⟨h,g⟩).elim⟩

theorem earlier_roof (v : Fact (xs ++ [z]) l) (long : l < xs.length)
    (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y ≤ q) :
    ∃ p < q, ∀ t, q < t → t ≤ z → Local p t z →
      (∀ a, xs.head? = some a → Safe a t) → Fact (xs ++ [t]) l := by
  by_cases k : Suitable (xs ++ [z]) l
  · have len : xs.length = 2*l := by simpa using k.1
    have big := k.2
    have pw := (List.pairwise_append.mp (fact_shape v).1).1
    have lt : xs[l] < q := (List.pairwise_iff_getElem.mp pw _ (l+1) long (by omega)
      (by omega)).trans_le (lim _ (List.getElem_mem _))
    refine ⟨_,lt,?_⟩
    intro t _ tz u s
    have ne : xs ≠ [] := by intro e;simp [e] at long
    have hd := List.head?_eq_some_head ne
    exact lower_suitable v k hd (s _ hd) ⟨long,le_rfl⟩ tz u
  obtain ⟨p,j,r,h⟩ := earlier_basic reg v long qz lim
  refine ⟨p,j,?_⟩
  intro t qt tz u _
  have b := r.basic h (fun _ i => (lim _ i).trans_lt qt) tz u
    (fact_unfold (c:=z) (by simp) v).1
  exact fact_of_basic (c:=t) (by simp) b (fun s => k ⟨by simpa using s.1,s.2⟩)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.earlier_basic
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.earlier_roof

