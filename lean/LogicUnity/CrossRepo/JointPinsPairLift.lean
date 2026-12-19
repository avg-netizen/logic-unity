import LogicUnity.CrossRepo.JointPinsPairOrder

/-!
# Every increasing reindexing acts on the paired blocks

Each seed goes to its reindexed seed. The order inside each block is
lexicographic on the images of earlier slots.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


variable {q r : ℕ → ℕ}
noncomputable def lift (q : ℕ → ℕ) := fold (fun n => P (q n)) (fun n _ _ => tag (q n))

@[simp] theorem lift_base (q : ℕ → ℕ) (n : ℕ) : lift q (P n) = P (q n) :=
  fold_base _ _ _

theorem lift_tag (q : ℕ → ℕ) (h : Pair a b) (l : b < P n) :
    lift q (tag n a b) = tag (q n) (lift q a) (lift q b) := fold_tag _ _ h l

structure Good (q : ℕ → ℕ) (n : ℕ) : Prop where
  strict : Before (lift q) n
  high : ∀ i < P n, lift q i < P (q n)
  root : ∀ i < P n, ∀ m, lift q i = P m → ∃ j, i = P j ∧ m = q j

theorem Good.pair (g : Good q n) (u : StrictMono q) (h : Pair a b) (l : b < P n) :
    Pair (lift q a) (lift q b) := by
  refine ⟨g.strict h.lt l,fun i e => ?_⟩
  obtain ⟨j,rfl,rfl⟩ := g.root a (h.lt.trans l) i e
  have t := h.clear j rfl
  have z : P (q j+1) ≤ lift q (P (j+1)) := by
    rw [lift_base]
    exact inc.monotone (u (Nat.lt_succ_self j))
  apply z.trans
  rcases t.eq_or_lt with rfl|x
  · exact le_rfl
  exact (g.strict x l).le

theorem good (u : StrictMono q) (n : ℕ) : Good q n := by
  induction n with
  | zero =>
    refine ⟨zero _,?_,?_⟩ <;> rw [blocks.zero] <;> simp
  | succ n g =>
    have f (i) (l : i < P n) : lift q i < lift q (P n) := by rw [lift_base]; exact g.high i l
    have d := u (Nat.lt_succ_self n)
    constructor
    · refine extend g.strict f ?_ ?_
      · intro a b h l
        rw [lift_base,lift_tag q h l]
        exact (band (g.pair u h l) (g.high b l)).1
      intro a b c d h l r v t
      rw [lift_tag q h l,lift_tag q r v]
      exact (compare (g.pair u h l) (g.high _ l) (g.pair u r v) (g.high _ v)).mpr
        (compare_pair g.strict h l r v t)
    · apply extend_high f
      · rw [lift_base]
        exact inc d
      intro a b h l
      rw [lift_tag q h l]
      exact (before (g.pair u h l) (g.high _ l) _).mpr d
    · intro i t m e
      rcases lt_or_ge i (P n) with a|a
      · exact g.root i a m e
      rcases cases_band a t with rfl|⟨z,b,h,l,rfl⟩
      · rw [lift_base] at e
        exact ⟨n,rfl,inc.injective e.symm⟩
      rw [lift_tag q h l] at e
      exact (distinct (g.pair u h l) (g.high _ l) _ e).elim

theorem lift_strict (u : StrictMono q) : StrictMono (lift q) :=
  from_before fun n => (good u n).strict

theorem lift_lt (u : StrictMono q) (l : i < P n) : lift q i < P (q n) :=
  (good u _).high _ l

theorem lift_pair (u : StrictMono q) (h : Pair a b) : Pair (lift q a) (lift q b) :=
  (good u _).pair u h (limits b).2

theorem lift_level (u : StrictMono q) (i : ℕ) : level (lift q i) = q (level i) := by
  rcases decompose i with ⟨n,rfl⟩|⟨n,a,b,h,l,rfl⟩
  · simp
  rw [level_tag h l,lift_tag q h l,level_tag (lift_pair u h) (lift_lt u l)]

theorem lift_comp (u : StrictMono q) (r : ℕ → ℕ) : lift (r ∘ q) = lift r ∘ lift q := by
  funext i
  induction i using PairSlots.induction with
  | base n => simp
  | node n a b h l x y =>
    rw [Function.comp_apply,lift_tag _ h l,lift_tag q h l,
      lift_tag r (lift_pair u h) (lift_lt u l),x,y]
    rfl

theorem lift_id : lift id = id := by
  funext i
  induction i using PairSlots.induction with
  | base n => simp
  | node n a b h l x y => rw [lift_tag id h l,x,y];rfl


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_level
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.lift_id
