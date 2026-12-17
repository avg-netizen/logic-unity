import LogicUnity.CrossRepo.UnitForestNormalization
import LogicUnity.CrossRepo.RnEncoderUnitForest

/-! Effective descent on unit forests.

* `below` decides the comparison of ranks by comparing normal forms.
* `next x y` is a computable rank step from `x` towards any `y` of smaller rank.  At a limit it
  searches for the first member of the fundamental sequence that is not below `y`.
* A neutral step keeps the rank.  Exactly `U.steps x` of them come before the next strict step.
* `walk_reaches`: the resulting path arrives at a forest with the same normal form as `y`. -/
namespace LogicUnity.CrossRepo.UnitDescent
open Ordinal LogicUnity.TrackA
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.UnitForestNormalization
open LogicUnity.CrossRepo.RnEncoderUnitForest (Step Reach t_child_nil)

/-- Compare ranks through normal forms. -/
def below (x y : U) : Bool := less (normalizeU x) (normalizeU y)

theorem below_iff {x y : U} : below x y = true ↔ U.t x < U.t y := by
  rw [below, (semantic_lt_and_eq _ _ (normalizeU_good x) (normalizeU_good y)).1, normalizeU_eval,
    normalizeU_eval]

theorem not_below_iff {x y : U} : below x y = false ↔ U.t y ≤ U.t x := by
  rw [← not_lt, ← below_iff, Bool.not_eq_true]

theorem same_rank_iff {x y : U} : normalizeU x = normalizeU y ↔ U.t x = U.t y := by
  rw [← (semantic_lt_and_eq _ _ (normalizeU_good x) (normalizeU_good y)).2, normalizeU_eval,
    normalizeU_eval]

/-- The forest left after deleting a last leaf child. -/
def leaf : U → Option U
  | .child i .nil => some i
  | _ => none

theorem leaf_some {x i : U} (h : leaf x = some i) : x = U.child i U.nil := by
  unfold leaf at h
  split at h
  · cases h; rfl
  · cases h

theorem lim_of {x : U} (s : U.steps x = 0) (n : x ≠ U.nil) (l : leaf x = none) : U.Lim x := by
  rcases U.leaf_or_lim n s with ⟨c, rfl⟩ | h
  · simp [leaf] at l
  · exact h

theorem found {x y : U} (s : U.steps x = 0) (l : leaf x = none) (h : below y x = true) :
    ∃ m, below (U.E (m + 1) x) y = false := by
  have lt := below_iff.mp h
  have n : x ≠ U.nil := by rintro rfl; simp [U.t] at lt
  rw [← (U.E_facts x (lim_of s n l)).2] at lt
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp lt
  exact ⟨m, not_below_iff.mpr hm.le⟩

/-- **A computable step towards `y`.** -/
def next (x y : U) (h : below y x = true) : U :=
  if s : U.steps x = 0 then
    match l : leaf x with
    | some i => i
    | none => U.E (Nat.find (found s l h) + 1) x
  else U.M x

theorem next_spec (x y : U) (h : below y x = true) :
    Step x (next x y h) ∧ U.t y ≤ U.t (next x y h) ∧
      (U.steps x = 0 → U.t (next x y h) < U.t x) ∧
      (U.steps x ≠ 0 → U.t (next x y h) = U.t x ∧ U.steps (next x y h) + 1 = U.steps x) := by
  have lt := below_iff.mp h
  have n : x ≠ U.nil := by rintro rfl; simp [U.t] at lt
  unfold next
  split_ifs with s
  · refine ⟨?_, ?_, fun _ => ?_, fun c => absurd s c⟩
    all_goals split
    · rename_i i l
      obtain rfl := leaf_some l; exact Step.del i
    · rename_i l; exact Step.lim (lim_of s n l) _
    · rename_i i l
      obtain rfl := leaf_some l
      rw [t_child_nil] at lt; exact Order.lt_add_one_iff.mp lt
    · rename_i l; exact not_below_iff.mp (Nat.find_spec (found s l h))
    · rename_i i l
      obtain rfl := leaf_some l
      rw [t_child_nil]; exact lt_add_one _
    · rename_i l; exact (U.E_facts x (lim_of s n l)).1 _
  · exact ⟨Step.trans s, (U.t_M x s).symm ▸ lt.le, fun c => absurd c s,
      fun _ => ⟨U.t_M x s, U.steps_M x s⟩⟩

/-- Keep stepping towards `y` while the rank is larger. -/
def walk (y : U) : ℕ → U → U
  | 0, x => x
  | n + 1, x => if h : below y x = true then walk y n (next x y h) else x

/-- **The walk arrives**, by rank steps only, at a forest with the normal form of `y`. -/
theorem walk_reaches (y : U) : ∀ x : U, U.t y ≤ U.t x →
    ∃ n, Reach x (walk y n x) ∧ normalizeU (walk y n x) = normalizeU y := by
  suffices H : ∀ α : Ordinal.{0}, ∀ k : ℕ, ∀ x : U, U.t x = α → U.steps x = k → U.t y ≤ U.t x →
      ∃ n, Reach x (walk y n x) ∧ normalizeU (walk y n x) = normalizeU y from
    fun x => H _ _ x rfl rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α iα =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ik =>
  rintro x rfl rfl le
  rcases le.eq_or_lt with e | l
  · exact ⟨0, Relation.ReflTransGen.refl, same_rank_iff.mpr e.symm⟩
  have h : below y x = true := below_iff.mpr l
  obtain ⟨st, ge, strict, neutral⟩ := next_spec x y h
  obtain ⟨n, r, e⟩ : ∃ n, Reach (next x y h) (walk y n (next x y h)) ∧
      normalizeU (walk y n (next x y h)) = normalizeU y := by
    by_cases s : U.steps x = 0
    · exact iα _ (strict s) _ _ rfl rfl ge
    · obtain ⟨t, c⟩ := neutral s
      exact ik _ (by omega) _ t rfl ge
  exact ⟨n + 1, by rw [walk, dif_pos h]; exact r.head st, by rw [walk, dif_pos h]; exact e⟩

/-- **Neutral steps are counted by `U.steps`**: the first `U.steps x` steps of a walk keep the
rank, and the next one lowers it. -/
theorem neutral_count (y : U) : ∀ (k : ℕ) (x : U), U.steps x = k → below y x = true →
    (∀ n ≤ k, U.t (walk y n x) = U.t x) ∧ U.t (walk y (k + 1) x) < U.t x := by
  intro k
  induction k with
  | zero =>
    intro x s h
    refine ⟨fun n hn => by obtain rfl := Nat.le_zero.mp hn; rfl, ?_⟩
    rw [walk, dif_pos h]; exact (next_spec x y h).2.2.1 s
  | succ k ih =>
    intro x s h
    obtain ⟨t, c⟩ := (next_spec x y h).2.2.2 (by omega)
    have h' : below y (next x y h) = true := by
      rw [below_iff, t]; exact below_iff.mp h
    obtain ⟨a, b⟩ := ih _ (by omega) h'
    refine ⟨fun n hn => ?_, ?_⟩
    · rcases n with _ | n
      · rfl
      · rw [walk, dif_pos h, a n (by omega), t]
    · rw [walk, dif_pos h, ← t]; exact b

end LogicUnity.CrossRepo.UnitDescent

#print axioms LogicUnity.CrossRepo.UnitDescent.below_iff
#print axioms LogicUnity.CrossRepo.UnitDescent.walk_reaches
#print axioms LogicUnity.CrossRepo.UnitDescent.neutral_count
