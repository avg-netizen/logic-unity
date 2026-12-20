import LogicUnity.CrossRepo.JointPinsIntervalInitial

/-!
# Exact maximal jump length for the paired realization

An extension requires only the positive squares whose three names
are in scope. It can assign arbitrary functions to all new names.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}
variable {X : Type u} {A B : ℕ → X → X} {F : Segment → X → X}

abbrev gen (a : ℕ) := seg a (a+1)
abbrev twice (a : ℕ) := seg a (a+2)
abbrev thrice (a : ℕ) := seg a (a+3)
abbrev four (a : ℕ) := seg a (a+4)

structure Extension (m : ℕ) (A B : ℕ → X → X) (F : Segment → X → X) : Prop where
  single : ∀ i, F (gen i) = A i
  double : ∀ i, F (twice i) = B i
  squares : ∀ {x y z}, Short m x → Short m y → Short m z → x.prod y = some z →
    ∀ a, Square F x y z a

theorem Extension.obligations (v : Extension m A B F) (h : 4 ≤ m) (n : ℕ) :
    ∃ L Q : X → X, (∀ x, B n (L x) = B (n+2) (B n x)) ∧
      (∀ x, Q (B (n+1) x) = B (n+1) (L x)) ∧
      (∀ x, Q (A (n+3) x) = A (n+3) (L x)) := by
  have j : (twice n).prod (thrice n) = some (twice (n+2)) := by
    apply Slots.Hit.iff_prod.mp
    exact ⟨.inr (.inl ⟨rfl,rfl⟩),rfl,.inl (by simp [twice,thrice,seg])⟩
  have r : (twice (n+1)).prod (thrice n) = some (four n) := by
    apply Slots.Hit.iff_prod.mp
    exact ⟨.inl ⟨Nat.lt_succ_self _,rfl⟩,rfl,.inl le_rfl⟩
  have k : (gen (n+3)).prod (thrice n) = some (four n) := by
    apply Slots.Hit.iff_prod.mp
    exact ⟨.inl ⟨by simp [thrice,gen,seg],rfl⟩,rfl,.inr ⟨rfl,rfl⟩⟩
  have a (n : ℕ) : Short m (twice n) := by simp [Short,twice,seg];omega
  have b : Short m (thrice n) := by simp [Short,thrice,seg];omega
  have c : Short m (four n) := by simp [Short,four,seg];omega
  have d : Short m (gen (n+3)) := by simp [Short,gen,seg];omega
  refine ⟨F (thrice n),F (four n),?_,?_,?_⟩
  · intro x
    simpa only [Square,v.double] using (v.squares (a _) b (a _) j x).symm
  · simpa only [Square,v.double] using v.squares (a _) b c r
  simpa only [Square,v.single] using v.squares d b c k

theorem slots_extension (h : m ≤ 3) : Extension m J R Slots.run := by
  refine ⟨Slots.single,Slots.double,fun {_ _ z} _ _ l t => ?_⟩
  exact ((Slots.short_iff (z:=z) (by unfold Short at *;omega)).mpr t).2

theorem slots_iff : (∃ F, Extension m J R F) ↔ m ≤ 3 := by
  refine ⟨fun ⟨F,v⟩ => ?_,fun h => ⟨_,slots_extension h⟩⟩
  by_contra! u
  exact Obstruction.no_maps 0 (v.obligations u 0)

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Extension.obligations
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.slots_extension
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.slots_iff
