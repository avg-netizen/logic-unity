import LogicUnity.CrossRepo.RnSuccessorMinima

/-!
# Serial unit forests and their finite comparison key

The source class consists of a nonempty finite list of ordinary wrappers of
`pEp`, followed by a finite list of leaf roots. The list is a stack: cons appends
one root to the right of the previously represented forest. Wrapper counts
are retained in the source syntax and disappear from the rank comparison key.
-/

namespace LogicUnity.CrossRepo.RnCompositionalSource

open Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping

/-- The children of the root of `pEp`. -/
def unitKids : U := .child .nil (.unit .nil (.child .nil .nil))

theorem unitKids_value : U.t unitKids = ε₀ := by
  simp only [unitKids, U.t, zero_add, opow_zero]
  rw [J_one_zero, omega0_opow_epsilon]

/-- Append one wrapped `pEp` root to an existing forest. -/
def snocUnit (i : U) (m : ℕ) : U := .child i (wrap m unitKids)

theorem snocUnit_nil (m : ℕ) : snocUnit .nil m = wrap m pEp := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change U.child U.nil (U.child U.nil (wrap m unitKids)) =
      U.child U.nil (wrap m pEp)
    exact congrArg (U.child U.nil) ih

theorem snocUnit_value (i : U) (m : ℕ) :
    U.t (snocUnit i m) = U.t i + ε₀ := by
  change U.t i + ω ^ U.t (wrap m unitKids) = _
  rw [t_wrap_fixed m unitKids_value (omega0_opow_epsilon 0), omega0_opow_epsilon]

/-- A finite ordered list of wrapped unit roots, with its newest root first. -/
def units : List ℕ → U
  | [] => .nil
  | m :: ms => snocUnit (units ms) m

/-- Append the terminal finite leaf forest. -/
def source (ms : List ℕ) (n : ℕ) : U := U.rep n (units ms) .nil

theorem units_value (ms : List ℕ) : U.t (units ms) = ε₀ * (ms.length : Ordinal) := by
  induction ms with
  | nil => simp [units, U.t]
  | cons m ms ih =>
    rw [units, snocUnit_value, ih]
    simp only [List.length_cons, Nat.cast_succ, mul_add_one]

theorem source_value (ms : List ℕ) (n : ℕ) :
    U.t (source ms n) = ε₀ * (ms.length : Ordinal) + (n : Ordinal) := by
  simp only [source, U.t_rep, units_value, U.t, opow_zero, one_mul]

theorem source_rank (ms : List ℕ) (n : ℕ) :
    HasRankU (source ms n) (ε₀ * (ms.length : Ordinal) + (n : Ordinal)) := by
  rw [← source_value]
  exact theorem_J _

theorem units_singleton (m : ℕ) : units [m] = wrap m pEp :=
  snocUnit_nil m

theorem source_singleton (m n : ℕ) :
    source [m] n = U.rep n (wrap m pEp) .nil := by
  rw [source, units_singleton]

theorem noEmptyUnit_unitKids : NoEmptyUnit unitKids := by
  simp [unitKids, NoEmptyUnit]

theorem noEmptyUnit_snocUnit {i : U} (hi : NoEmptyUnit i) (m : ℕ) :
    NoEmptyUnit (snocUnit i m) :=
  ⟨hi, noEmptyUnit_wrap m noEmptyUnit_unitKids⟩

theorem noEmptyUnit_units (ms : List ℕ) : NoEmptyUnit (units ms) := by
  induction ms with
  | nil => trivial
  | cons m ms ih => exact noEmptyUnit_snocUnit ih m

theorem noEmptyUnit_source (ms : List ℕ) (n : ℕ) : NoEmptyUnit (source ms n) := by
  induction n with
  | zero => exact noEmptyUnit_units ms
  | succ n ih => exact ⟨ih, trivial⟩

/-- The ordinal associated with the finite comparison key. -/
noncomputable def keyValue (k n : ℕ) : Ordinal.{0} := ε₀ * (k : Ordinal) + (n : Ordinal)

private theorem finite_lt_epsilon (n : ℕ) : (n : Ordinal) < ε₀ :=
  (natCast_lt_omega0 n).trans_le (omega0_lt_epsilon 0).le

private theorem key_lt_of_count_lt {k l n m : ℕ} (hkl : k < l) :
    keyValue k n < keyValue l m := by
  have hstep : ε₀ * (k : Ordinal) + (n : Ordinal) <
      ε₀ * ((k + 1 : ℕ) : Ordinal) := by
    simp only [Nat.cast_add, Nat.cast_one, mul_add_one]
    exact (add_lt_add_iff_left _).2 (finite_lt_epsilon n)
  have hcount : ((k + 1 : ℕ) : Ordinal) ≤ (l : Ordinal) := by
    exact_mod_cast hkl
  exact hstep.trans_le ((mul_le_mul_right hcount ε₀).trans le_self_add)

/-- Complete rank comparison on the chosen class is lexicographic in the
number of units and the terminal leaf count. -/
theorem keyValue_lt_iff (k n l m : ℕ) :
    keyValue k n < keyValue l m ↔ k < l ∨ k = l ∧ n < m := by
  constructor
  · intro h
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact Or.inl hkl
    · right
      refine ⟨rfl, ?_⟩
      have hnm : (n : Ordinal) < (m : Ordinal) := (add_lt_add_iff_left _).1 h
      exact_mod_cast hnm
    · exact False.elim (lt_asymm h (key_lt_of_count_lt hlk))
  · rintro (hkl | ⟨rfl, hnm⟩)
    · exact key_lt_of_count_lt hkl
    · exact (add_lt_add_iff_left _).2 (by exact_mod_cast hnm)

theorem keyValue_eq_iff (k n l m : ℕ) :
    keyValue k n = keyValue l m ↔ k = l ∧ n = m := by
  constructor
  · intro h
    have hkl : k = l := by
      apply Nat.le_antisymm <;> apply Nat.le_of_not_gt
      · intro hlt
        exact (key_lt_of_count_lt (n := m) (m := n) hlt).ne h.symm
      · intro hlt
        exact (key_lt_of_count_lt (n := n) (m := m) hlt).ne h
    subst l
    refine ⟨rfl, ?_⟩
    have hnm : (n : Ordinal) = (m : Ordinal) := (add_right_inj _).1 h
    exact_mod_cast hnm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Executable comparator; it reads only the two finite comparison keys. -/
def cmp (k n l m : ℕ) : Ordering :=
  if k < l then .lt else if l < k then .gt else compare n m

theorem cmp_lt_iff (k n l m : ℕ) :
    cmp k n l m = .lt ↔ keyValue k n < keyValue l m := by
  rw [keyValue_lt_iff]
  unfold cmp
  split_ifs with hkl hlk
  · simp [hkl]
  · have hne : k ≠ l := (Nat.ne_of_lt hlk).symm
    simp [hkl, hne]
  · have heq : k = l := Nat.le_antisymm (Nat.le_of_not_gt hlk) (Nat.le_of_not_gt hkl)
    simp [heq, Nat.compare_eq_lt]

theorem cmp_eq_iff (k n l m : ℕ) :
    cmp k n l m = .eq ↔ keyValue k n = keyValue l m := by
  rw [keyValue_eq_iff]
  unfold cmp
  split_ifs with hkl hlk
  · simp [Nat.ne_of_lt hkl]
  · simp [(Nat.ne_of_lt hlk).symm]
  · have heq : k = l := Nat.le_antisymm (Nat.le_of_not_gt hlk) (Nat.le_of_not_gt hkl)
    simp [heq]

theorem cmp_gt_iff (k n l m : ℕ) :
    cmp k n l m = .gt ↔ keyValue l m < keyValue k n := by
  rw [keyValue_lt_iff]
  unfold cmp
  split_ifs with hkl hlk
  · simp [(Nat.not_lt_of_ge hkl.le), (Nat.ne_of_lt hkl).symm]
  · simp [hlk]
  · have heq : k = l := Nat.le_antisymm (Nat.le_of_not_gt hlk) (Nat.le_of_not_gt hkl)
    simp [heq, Nat.compare_eq_gt]

/-- Comparator correct against the existing Candidate A rank valuation. -/
theorem cmp_source_lt (ms ns : List ℕ) (n m : ℕ) :
    cmp ms.length n ns.length m = .lt ↔ U.t (source ms n) < U.t (source ns m) := by
  rw [source_value, source_value]
  exact cmp_lt_iff _ _ _ _

end LogicUnity.CrossRepo.RnCompositionalSource

#print axioms LogicUnity.CrossRepo.RnCompositionalSource.source_rank
#print axioms LogicUnity.CrossRepo.RnCompositionalSource.noEmptyUnit_source
#print axioms LogicUnity.CrossRepo.RnCompositionalSource.cmp_lt_iff
#print axioms LogicUnity.CrossRepo.RnCompositionalSource.cmp_eq_iff
#print axioms LogicUnity.CrossRepo.RnCompositionalSource.cmp_gt_iff
