import LogicUnity.CrossRepo.JointPinsPairLift

/-!
# Least coordinate dependence for the paired blocks
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {q r : ℕ → ℕ}
noncomputable def deps : ℕ → Finset ℕ :=
  fold (fun i => {i}) (fun n _ _ u v => insert n (u ∪ v))

@[simp] theorem deps_base (n : ℕ) : deps (P n) = {n} := fold_base _ _ _

theorem deps_tag (h : Pair a b) (l : b < P n) :
    deps (tag n a b) = insert n (deps a ∪ deps b) := fold_tag _ _ h l

theorem top (i : ℕ) : level i ∈ deps i := by
  rcases decompose i with ⟨n,rfl⟩|⟨n,a,b,h,l,rfl⟩
  · simp
  rw [level_tag h l,deps_tag h l]
  exact Finset.mem_insert_self _ _

theorem below_top (i : ℕ) : ∀ j ∈ deps i, j ≤ level i := by
  induction i using PairSlots.induction with
  | base n => simp
  | node n a b h l x y =>
    rw [level_tag h l,deps_tag h l]
    intro j m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact le_rfl
    rcases Finset.mem_union.mp m with m|m
    · exact (x j m).trans (lt_base.mp (h.lt.trans l)).le
    exact (y j m).trans (lt_base.mp l).le

theorem lift_deps (u : StrictMono q) (i : ℕ) :
    deps (lift q i) = (deps i).image q := by
  induction i using PairSlots.induction with
  | base n => simp
  | node n a b h l x y =>
    rw [lift_tag q h l,deps_tag (lift_pair u h) (lift_lt u l),deps_tag h l,
      x,y,Finset.image_insert,Finset.image_union]

theorem lift_agree (u : StrictMono q) (v : StrictMono r) (i : ℕ) :
    lift q i = lift r i ↔ ∀ j ∈ deps i, q j = r j := by
  induction i using PairSlots.induction with
  | base n => simp [inc.injective.eq_iff]
  | node n a b h l x y =>
    rw [lift_tag q h l,lift_tag r h l,deps_tag h l]
    simp only [Finset.forall_mem_insert,Finset.forall_mem_union,←x,←y]
    exact ⟨same (lift_pair u h) (lift_lt u l) (lift_pair v h) (lift_lt v l),
      by rintro ⟨e,z,w⟩;rw [e,z,w]⟩

theorem lift_fix (u : StrictMono q) (i : ℕ) :
    lift q i = i ↔ ∀ j ∈ deps i, q j = j := by
  simpa only [lift_id,id_eq] using lift_agree u strictMono_id i

theorem lift_fixed (u : StrictMono q) (l : i < P n) (h : ∀ m < n, q m = m) :
    lift q i = i :=
  (lift_fix u i).mpr fun j m => h j ((below_top i j m).trans_lt (lt_base.mp l))

theorem no_slot (n i : ℕ) : n ∉ deps (lift (skipAt n) i) := by
  rw [lift_deps (skipAt_mono n)]
  rintro h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  unfold skipAt at e
  split at e <;> omega


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.below_top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_deps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.no_slot
