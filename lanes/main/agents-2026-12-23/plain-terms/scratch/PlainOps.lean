import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadCrossRootGuards

/-! # The two operations of section 1 of the exposition, as worded

Definitions `Stable`, `Isolated`, `sum`, `pointer`; they agree with the library; `add_isolated` and `omega_pointer_rank` for `PlainRank`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open LogicUnity.CrossRepo.RawBLPWellFormed (RowAt suitable_size gap_bounds gapLo gapHi predecessor_lt)

variable {P Q U D : Tape} {i : ℕ} {r : Row} {x y : Ordinal.{0}}

/-! ## As worded -/

/-- Row `i` has odd length greater than 3. Only such rows are completed. -/
def Odd3 (P : Tape) (i : ℕ) : Prop := 1 ≤ i ∧ i ≤ P.length ∧ (row P i).1.length % 2 = 1 ∧ (row P i).1.length > 3

/-- **Stable**: completing changes nothing at any row of `P`, whatever rows `R` are appended to `P`. -/
def Stable (P : Tape) : Prop := ∀ R : Tape, ∀ i, Odd3 P i → complete (P ++ R) i = P ++ R

/-- Only entries ≥ 3; or 0,1,2 followed by entries ≥ 3, and five entries with step 2, or six with step 3, or at least l+5 with step l ≥ 3. -/
def IsolatedRow (r : Row) : Prop :=
  (∀ x ∈ r.1, x ≥ 3) ∨ ∃ z, r.1 = [0,1,2] ++ z ∧ (∀ x ∈ z, x ≥ 3) ∧
    (r.1.length = 5 ∧ r.2 = 2 ∨ r.1.length = 6 ∧ r.2 = 3 ∨ r.1.length ≥ r.2+5 ∧ r.2 ≥ 3)

/-- **Isolated.** -/
def Isolated (D : Tape) : Prop := ∀ r ∈ D, IsolatedRow r

/-- **Sum**: `D` is appended to `U`; its entries from 3 on are moved up by the number of rows of `U` less 2. -/
def sum (U D : Tape) : Tape := U ++ D.map fun r => (r.1.map fun x => if x ≥ 3 then x + (U.length-2) else x, r.2)

/-- **ω-pointer**: the row `(0,1,2,3,n+1,n+2)/3` is appended to `two ++ D`; `n` is the number of rows. -/
def pointer (D : Tape) : Tape := two ++ D ++ [([0,1,2,3,(two ++ D).length+1,(two ++ D).length+2],3)]

/-! ## Agreement -/

theorem row_append (R : Tape) (h : 1 ≤ i) (hi : i ≤ P.length) : row (P ++ R) i = row P i := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [row_eq (by simp; omega),row_eq (by omega),List.getElem_append_left]

theorem complete_length (h : 1 ≤ i) (hi : i ≤ P.length) :
    (complete P i).length = P.length + (met P ((row P i).1.getD ((row P i).2-1) 0) ((row P i).1.getD (row P i).2 0)).length := by
  unfold complete
  generalize row P i = r
  obtain ⟨t,l⟩ := r
  dsimp only
  split
  next z => rw [z]; rfl
  next z =>
    simp only [List.length_append,List.length_take,List.length_map,List.length_range',List.length_drop,List.length_singleton]
    omega

/-- Completing changes nothing exactly if no number is met. -/
theorem complete_same (h : 1 ≤ i) (hi : i ≤ P.length) :
    complete P i = P ↔ met P ((row P i).1.getD ((row P i).2-1) 0) ((row P i).1.getD (row P i).2 0) = [] := by
  constructor
  · intro e
    have l := complete_length h hi
    rw [e] at l
    exact List.length_eq_zero_iff.mp (by omega)
  · intro e
    change (if met P ((row P i).1.getD ((row P i).2-1) 0) ((row P i).1.getD (row P i).2 0) = [] then P else _) = _
    rw [if_pos e]

theorem met_nil {p z : ℕ} : met P p z = [] ↔ ¬ (p < fromEnd (row P z).1 3 ∧ fromEnd (row P z).1 3 < z) := by
  rw [met_eq]
  change (if p < fromEnd (row P z).1 3 ∧ fromEnd (row P z).1 3 < z then _ else _) = _ ↔ _
  split
  next h => simp [h]
  next h => simp [h]

theorem odd_suitable (v : RawBLPWellFormed.Valid P) (h : Odd3 P i) :
    RowAt i (row P i) ∧ Raw.suitable (row P i).1 = true ∧ row P i ∈ P := by
  obtain ⟨h1,hi,odd,big⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [row_eq (by omega)] at *
  exact ⟨v.rows k (by omega),by simp [Raw.suitable,odd]; omega,List.getElem_mem _⟩

/-- One row: appended rows never matter, and the test is a single comparison. -/
theorem same_iff (v : RawBLPWellFormed.Valid P) (h : Odd3 P i) (R : Tape) :
    complete (P ++ R) i = P ++ R ↔ LogicUnity.Lanes.AstraA2.Local P (row P i) := by
  obtain ⟨w,s,-⟩ := odd_suitable v h
  obtain ⟨h1,hi,-,-⟩ := h
  obtain ⟨g1,g2,-,-⟩ := gap_bounds w s
  unfold gapLo gapHi at g1
  unfold gapHi at g2
  rw [complete_same h1 (by simp; omega),row_append R h1 hi,met_nil,row_append R (by omega) (by omega)]
  have lt : fromEnd (row P ((row P i).1.getD (row P i).2 0)).1 3 < (row P i).1.getD (row P i).2 0 :=
    predecessor_lt v (by omega) (by omega)
  unfold LogicUnity.Lanes.AstraA2.Local
  change _ ↔ _ ∨ (_ ∧ fromEnd (row P ((row P i).1.getD (row P i).2 0)).1 3 ≤ _)
  constructor
  · intro n; exact .inr ⟨by omega,by omega⟩
  · rintro (n|⟨-,n⟩) <;> omega

/-- **The stable tapes of the text are those of the library**, for valid tapes. -/
theorem stable_iff (v : Valid P) : Stable P ↔ LogicUnity.Lanes.AstraA2.Stable P := by
  have w := valid_iff.mp v
  rw [← Calc.stableOK_iff w,Calc.stableOK,decide_eq_true_eq]
  constructor
  · intro s r m t
    obtain ⟨k,h,rfl⟩ := List.getElem_of_mem m
    have o : 3 < P[k].1.length ∧ P[k].1.length % 2 = 1 := by simpa [Raw.suitable] using t
    have q : Odd3 P (k+1) := ⟨by omega,h,by rw [row_eq h]; exact o.2,by rw [row_eq h]; exact o.1⟩
    have := (same_iff w q []).mp (s [] _ q)
    rwa [row_eq h] at this
  · intro s R i h
    obtain ⟨-,t,m⟩ := odd_suitable w h
    exact (same_iff w h R).mpr (s _ m t)

/-- For a valid tape the appended rows can be left out of the definition. -/
theorem stable_self (v : Valid P) : Stable P ↔ ∀ i, Odd3 P i → complete P i = P := by
  have w := valid_iff.mp v
  constructor
  · intro s i h; simpa using s [] i h
  · intro s R i h
    exact (same_iff w h R).mpr ((same_iff w h []).mp (by simpa using s i h))

/-- **The isolated lists of the text are those of the library.** -/
theorem isolated_iff : Isolated D ↔ RawFrozenSuffixCopy.Isolated D := by
  have row : ∀ r : Row, IsolatedRow r ↔ RawFrozenSuffixCopy.Shell r := by
    rintro ⟨t,l⟩
    constructor
    · rintro (h|⟨z,e,h,k⟩)
      · exact .high h
      · dsimp only at e k; subst e
        simp only [List.length_append,List.length_cons,List.length_nil] at k
        rcases k with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,b⟩
        · exact .root (by omega) h
        · exact .node (by omega) h
        · exact .mixed b (by omega) h
    · intro h
      cases h with
      | high h => exact .inl h
      | root a h => exact .inr ⟨_,rfl,h,.inl ⟨by simp [a],rfl⟩⟩
      | node a h => exact .inr ⟨_,rfl,h,.inr (.inl ⟨by simp [a],rfl⟩)⟩
      | mixed b a h => exact .inr ⟨_,rfl,h,.inr (.inr ⟨by simp; omega,b⟩)⟩
  exact forall₂_congr fun r _ => row r

theorem sum_eq (U D : Tape) : sum U D = RawFrozenSuffixCopy.inflate U D := by
  unfold sum RawFrozenSuffixCopy.inflate RawFrozenSuffixCopy.Lift
  congr 1
  apply List.map_congr_left
  intro r _
  change _ = (r.1.map (Raw.sh 3 (U.length-2)),r.2)
  congr 1
  apply List.map_congr_left
  intro x _
  unfold Raw.sh
  split <;> split <;> omega

theorem pointer_eq (D : Tape) : pointer D = RawIsolatedProduct.omegaPointer D := rfl

/-! ## The two theorems in these terms -/

/-- **Sum.** `U` valid and stable with rank x, `D` isolated, `two ++ D` valid with rank y: the sum is valid and has rank x + y. -/
theorem sum_rank (u : Valid U) (s : Stable U) (h : Isolated D) (v : Valid (two ++ D)) (p : PlainRank U x)
    (q : PlainRank (two ++ D) y) : Valid (sum U D) ∧ PlainRank (sum U D) (x + y) := by
  have w : Valid (sum U D) := by
    rw [sum_eq]
    exact valid_iff.mpr (RawFrozenSuffixCopy.inflate_valid (valid_iff.mp u) (valid_iff.mp v))
  refine ⟨w,(plainRank_iff w).mpr ?_⟩
  rw [sum_eq]
  exact RawIsolatedProduct.add_isolated (valid_iff.mp u) ((stable_iff u).mp s) (valid_iff.mp v) (isolated_iff.mp h)
    ((plainRank_iff u).mp p) ((plainRank_iff v).mp q)

/-- **ω-pointer.** `D` isolated and not empty, `two ++ D` valid and stable with rank x: the result is valid and has rank x·ω. -/
theorem pointer_rank (h : Isolated D) (n : D ≠ []) (v : Valid (two ++ D)) (s : Stable (two ++ D))
    (p : PlainRank (two ++ D) x) : Valid (pointer D) ∧ PlainRank (pointer D) (x * ω) := by
  have w : Valid (pointer D) := by
    apply valid_iff.mpr
    have l := (valid_iff.mp v).base_len
    have k : 0 < D.length := List.length_pos_iff.mpr n
    refine RawBLPWellFormed.valid_snoc (valid_iff.mp v) ⟨?_,by simp,rfl,rfl,?_⟩
    · simp [RawOrderedCopy.Increasing,two]; omega
    · simp [RawBLPWellFormed.StepAllowed]
  exact ⟨w,(plainRank_iff w).mpr (RawIsolatedProduct.omega_pointer_rank (List.length_pos_iff.mpr n) (valid_iff.mp v)
    ((stable_iff v).mp s) (isolated_iff.mp h) ((plainRank_iff v).mp p))⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.stable_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.stable_self
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.isolated_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.sum_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.sum_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.pointer_rank
