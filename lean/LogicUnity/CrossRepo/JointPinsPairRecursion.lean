import LogicUnity.CrossRepo.JointPinsPairTags

/-!
# Structural recursion over the existing natural-number indices
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


inductive View : ℕ → Type
  | base (n : ℕ) : View (P n)
  | node (n a b : ℕ) (h : Pair a b) (l : b < P n) : View (tag n a b)

theorem hasView (i : ℕ) : Nonempty (View i) := by
  rcases decompose i with ⟨n,rfl⟩|⟨n,a,b,h,l,rfl⟩
  · exact ⟨.base n⟩
  exact ⟨.node n a b h l⟩

theorem unique_view {i j : ℕ} (v : View i) (w : View j) (e : i = j) : HEq v w := by
  cases v with
  | base n =>
    cases w with
    | base m => obtain rfl := inc.injective e; rfl
    | node m c d u z => exact (distinct u z n e.symm).elim
  | node n a b h l =>
    cases w with
    | base m => exact (distinct h l m e).elim
    | node m c d u z => obtain ⟨rfl,rfl,rfl⟩ := same h l u z e; rfl

noncomputable def view (i : ℕ) : View i := Classical.choice (hasView i)

theorem view_eq (v : View i) : view i = v := eq_of_heq (unique_view _ _ rfl)

universe u
variable {X : Type u}

set_option linter.unusedVariables false in
noncomputable def fold (root : ℕ → X) (join : ℕ → ℕ → ℕ → X → X → X) (i : ℕ) : X :=
  match view i with
  | .base n => root n
  | .node n a b h l => join n a b (fold root join a) (fold root join b)
termination_by i
decreasing_by
  · exact h.lt.trans (below h l)
  · exact below h l

theorem fold_base (root : ℕ → X) (join : ℕ → ℕ → ℕ → X → X → X) (n : ℕ) :
    fold root join (P n) = root n := by
  rw [fold]
  exact view_eq _

theorem fold_tag (root : ℕ → X) (join : ℕ → ℕ → ℕ → X → X → X)
    (h : Pair a b) (l : b < P n) :
    fold root join (tag n a b) = join n a b (fold root join a) (fold root join b) := by
  rw [fold] <;> first | assumption | exact view_eq _

@[elab_as_elim]
theorem induction {C : ℕ → Prop} (base : ∀ n, C (P n))
    (node : ∀ n a b, Pair a b → b < P n → C a → C b → C (tag n a b))
    (i : ℕ) : C i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases decompose i with ⟨n,rfl⟩|⟨n,a,b,h,l,rfl⟩
    · exact base n
    exact node n a b h l (ih _ (h.lt.trans (below h l))) (ih _ (below h l))

def level (i : ℕ) := Blocks.floor P i

theorem limits (i : ℕ) : P (level i) ≤ i ∧ i < P (level i+1) := blocks.interval _

@[simp] theorem level_base (n : ℕ) : level (P n) = n := blocks.at_base _

theorem level_tag (h : Pair a b) (l : b < P n) : level (tag n a b) = n :=
  blocks.floor_eq (band h l).1.le (band h l).2

theorem level_mono : Monotone level := by
  intro x y l
  exact Nat.le_of_lt_succ (inc.lt_iff_lt.mp (((limits x).1.trans l).trans_lt (limits y).2))

theorem lt_base : i < P n ↔ level i < n := by
  exact ⟨fun l => inc.lt_iff_lt.mp ((limits _).1.trans_lt l),
    fun l => (limits i).2.trans_le (inc.monotone l)⟩

theorem ge_base : P n ≤ i ↔ n ≤ level i := le_iff_le_iff_lt_iff_lt.mpr lt_base

theorem pair_of_lt (l : a < b) (e : ∀ i, a ≠ P i) : Pair a b :=
  ⟨l,fun i h => (e i h).elim⟩

theorem pair_of_levels (l : level a < level b) : Pair a b := by
  refine ⟨(lt_base.mpr l).trans_le (limits b).1,?_⟩
  rintro i rfl
  rw [level_base] at l
  exact ge_base.mpr l


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.unique_view
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.fold_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.fold_tag
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.induction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.level_tag
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lt_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.pair_of_levels
