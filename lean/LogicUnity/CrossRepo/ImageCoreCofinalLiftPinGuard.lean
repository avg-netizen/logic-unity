import LogicUnity.CrossRepo.ImageCoreCofinalLiftAllPins

/-!
# A finite enlargement protecting all missing root pins

The enlarged support still lies inside the given closed interval.
If the interval is reached from its origin every witness contains
a true triple ending at its distinguished label.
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


theorem missing_pin (reg : Reg Ω) (s : Cut d) (dy : d < y) (k : ¬ Pin d y) :
    ∃ H, ToPivot d y H ∧ (Reach d y → Through H (H.erase y)) ∧ ¬ Echo d H (H.erase y) := by
  by_cases r : Reach d y
  · by_contra t
    apply k
    apply (Cut.pin_iff reg s dy r).mpr
    exact fun H u v => of_not_not fun w => t ⟨H,u,fun _ => v,w⟩
  by_contra t
  apply k
  apply (Cut.all_iff_pin reg s dy).mp
  exact fun H u => of_not_not fun w => t ⟨H,u,fun v => (r v).elim,w⟩

structure PinGuard (d : Ω) (G H : Finset Ω) : Prop where
  start : d ∈ H
  sub : G ⊆ H
  high : ∀ t ∈ H, d ≤ t
  missing : ∀ y ∈ G, d < y → ¬Pin d y →
    ∃ A ⊆ H, ToPivot d y A ∧ (Reach d y → Through A (A.erase y)) ∧ ¬ Echo d A (A.erase y)

theorem pin_guard (reg : Reg Ω) (s : Cut d) (dp : d ≤ p)
    (lim : ∀ z ∈ G, d ≤ z ∧ z ≤ p) :
    ∃ H, PinGuard d G H ∧ ∀ t ∈ H, t ≤ p := by
  classical
  have one (y) : ∃ A : Finset Ω, (∀ t ∈ A, d ≤ t ∧ t ≤ y) ∧
      (d < y → ¬Pin d y → ToPivot d y A ∧ (Reach d y → Through A (A.erase y)) ∧
        ¬ Echo d A (A.erase y)) := by
    by_cases h : d < y ∧ ¬Pin d y
    · obtain ⟨A,u,v,t⟩ := missing_pin reg s h.1 h.2
      exact ⟨A,u.2,fun _ _ => ⟨u,v,t⟩⟩
    exact ⟨∅,by simp,fun m u => (h ⟨m,u⟩).elim⟩
  choose W w using one
  let H := insert d (G ∪ G.biUnion W)
  have bounds (z) (i : z ∈ H) : d ≤ z ∧ z ≤ p := by
    rcases Finset.mem_insert.mp i with l|j
    · rw [l];exact ⟨le_rfl,dp⟩
    rcases Finset.mem_union.mp j with k|k
    · exact lim _ k
    obtain ⟨y,m,v⟩ := Finset.mem_biUnion.mp k
    exact ⟨((w y).1 _ v).1,((w y).1 _ v).2.trans (lim _ m).2⟩
  refine ⟨H,⟨Finset.mem_insert_self ..,Finset.subset_union_left.trans (Finset.subset_insert ..),
    fun _ i => (bounds _ i).1,?_⟩,fun _ i => (bounds _ i).2⟩
  exact fun y i j k => ⟨W y,fun _ m => Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨y,i,m⟩)),(w y).2 j k⟩

theorem PinnedTop.guarded (reg : Reg Ω) (s : Cut d) (t : PinnedTop d G p) :
    ∃ H, PinGuard d G H ∧ PinnedTop d H p := by
  obtain ⟨H,k,w⟩ := pin_guard reg s t.pin.lt.le t.range.2
  exact ⟨H,k,k.start,⟨k.sub t.range.1,fun _ i => ⟨k.high _ i,w _ i⟩⟩,t.pin⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.missing_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_guard
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinnedTop.guarded

