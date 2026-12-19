import LogicUnity.CrossRepo.JointPinsPairSeparated

/-!
# The lifted reindexings have the exact prescribed range

The skipped-coordinate test is hereditary through paired slots. In
particular the comparison domain can be made closed under partial
inverses, a stronger condition than forward invariance.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {q : ℕ → ℕ}

theorem pull_pair (u : StrictMono q) (h : Pair (lift q a) (lift q b)) : Pair a b := by
  refine ⟨(lift_strict u).lt_iff_lt.mp h.lt,?_⟩
  rintro i rfl
  have l := ge_base.mp (h.clear (q i) (lift_base q i))
  rw [lift_level u] at l
  exact ge_base.mpr (u.lt_iff_lt.mp l)

theorem lift_range (u : StrictMono q) (i : ℕ) :
    i ∈ Set.range (lift q) ↔ ∀ j ∈ deps i, j ∈ Set.range q := by
  constructor
  · rintro ⟨x,rfl⟩ j m
    rw [lift_deps u] at m
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨b,rfl⟩
  induction i using PairSlots.induction with
  | base n =>
    intro t
    obtain ⟨m,rfl⟩ := t n (by simp)
    exact ⟨P m,lift_base q m⟩
  | node n a b h l x y =>
    rw [deps_tag h l,Finset.forall_mem_insert,Finset.forall_mem_union]
    rintro ⟨⟨m,rfl⟩,t,v⟩
    obtain ⟨c,rfl⟩ := x t
    obtain ⟨d,rfl⟩ := y v
    rw [←lift_base q m] at l
    exact ⟨_,lift_tag q (pull_pair u h) ((lift_strict u).lt_iff_lt.mp l)⟩

theorem skip_range (n i : ℕ) : i ∈ Set.range (skipAt n) ↔ i ≠ n := by
  constructor
  · rintro ⟨m,rfl⟩
    exact miss _ _
  intro h
  rcases lt_or_gt_of_ne h with l|l
  · exact ⟨i,if_pos l⟩
  exact ⟨i-1,by unfold skipAt; split <;> omega⟩

theorem J_range (n i : ℕ) : i ∈ Set.range (J n) ↔ n ∉ deps i := by
  rw [J,lift_range (skipAt_mono _)]
  simp only [skip_range]
  exact ⟨fun h u => h n u rfl,by rintro h _ m rfl;exact h m⟩

theorem R_base_iff (n m j : ℕ) :
    R n (P m) = P j ↔ m ≠ n+1 ∧ dest n m = j := by
  rw [base]
  by_cases h : m = n+1
  · have g : D n ≠ P j :=
      distinct (pair_bases (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1))) j
    simp [h,g]
  simp [h,inc.injective.eq_iff]

theorem R_range (n m : ℕ) :
    R n (P m) ∈ Set.range P ↔ m ≠ n+1 := by
  constructor
  · rintro ⟨j,e⟩
    exact ((R_base_iff _ _ _).mp e.symm).1
  intro h
  exact ⟨_,((R_base_iff _ _ _).mpr ⟨h,rfl⟩).symm⟩


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.pull_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.J_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.R_base_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.R_range
