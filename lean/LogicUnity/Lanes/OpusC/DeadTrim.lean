import LogicUnity.TrackC.ProofsReal

/-!
# LogicUnity.Lanes.OpusC.DeadTrim

Dead states can be switched off without changing dimension.

A state `k` is *reachable* if some word has a positive entry `(0, k)`, *co-reachable* if
some word has a positive entry `(k, last)`; *dead* if it is not both. The words range over
all seven symbols.

* `zeroRows` — zero the rows of the unreachable states; `zeroCols` — zero the columns of
  the non-co-reachable states. Both keep: weak orientation, first entries, upper
  triangularity, and every top-right entry of every word (`zeroRows_eval`,
  `zeroCols_eval`, `trimRC_corner`). So a strict rule stays strict.
* `equalize_dead` — for an interpretation with a strict rule there is one of the same
  dimension, with the same properties and the same strict rule, which keeps every equality
  between diagonal entries at a state and vanishes on the diagonal at dead states.
* `no_strict_of_dead_unequal` — if no upper triangular interpretation of dimension `d`
  with `diag f = diag t` has a strict rule, then neither has an upper triangular one whose
  states with `f_i ≠ t_i` are all dead.
-/

namespace LogicUnity.Lanes.OpusC

open LogicUnity.TrackC Matrix Classical

variable {d : ℕ}

/-- Reachable from the first state. -/
def Reach (I : MatrixInterp d) (k : Fin (d + 1)) : Prop := ∃ w, 0 < I.eval w 0 k

/-- Co-reachable to the last state. -/
def CoReach (I : MatrixInterp d) (k : Fin (d + 1)) : Prop := ∃ w, 0 < I.eval w k (Fin.last d)

theorem pos_mul_entry {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) {i k j : Fin n} (h1 : 0 < A i k) (h2 : 0 < B k j) :
    0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (f := fun m => A i m * B m j)
      (fun m _ => mul_nonneg (hA i m) (hB m j)) (Finset.mem_univ k))

theorem reach_step (I : MatrixInterp d) {j k : Fin (d + 1)} (hj : Reach I j) (w : List Sym)
    (h : 0 < I.eval w j k) : Reach I k := by
  obtain ⟨u, hu⟩ := hj
  exact ⟨u ++ w, by rw [I.eval_append]; exact pos_mul_entry (I.eval_nonneg _) (I.eval_nonneg _) hu h⟩

theorem coReach_step (I : MatrixInterp d) {j k : Fin (d + 1)} (hk : CoReach I k) (w : List Sym)
    (h : 0 < I.eval w j k) : CoReach I j := by
  obtain ⟨u, hu⟩ := hk
  exact ⟨w ++ u, by rw [I.eval_append]; exact pos_mul_entry (I.eval_nonneg _) (I.eval_nonneg _) h hu⟩

theorem eval_single (I : MatrixInterp d) (σ : Sym) : I.eval [σ] = I.mat σ := by
  simp [MatrixInterp.eval]

theorem reach_zero (I : MatrixInterp d) : Reach I 0 := ⟨[], by simp [MatrixInterp.eval]⟩

theorem coReach_last (I : MatrixInterp d) : CoReach I (Fin.last d) := ⟨[], by simp [MatrixInterp.eval]⟩

theorem reach_last_of_strict (I : MatrixInterp d) {r : Rule} (hs : I.StrictlyOrients r) :
    Reach I (Fin.last d) := ⟨r.lhs, lt_of_le_of_lt (I.eval_nonneg _ _ _) hs⟩

theorem coReach_zero_of_strict (I : MatrixInterp d) {r : Rule} (hs : I.StrictlyOrients r) :
    CoReach I 0 := ⟨r.lhs, lt_of_le_of_lt (I.eval_nonneg _ _ _) hs⟩

/-- An entry from a reachable to an unreachable state vanishes. -/
theorem mat_eq_zero_of_reach (I : MatrixInterp d) {j k : Fin (d + 1)} (hj : Reach I j)
    (hk : ¬ Reach I k) (σ : Sym) : I.mat σ j k = 0 := by
  rcases (I.nonneg σ j k).lt_or_eq with h | h
  · exact absurd (reach_step I hj [σ] (by rw [eval_single]; exact h)) hk
  · exact h.symm

/-- A word entry from a non-co-reachable to a co-reachable state vanishes. -/
theorem eval_eq_zero_of_coReach (I : MatrixInterp d) {j k : Fin (d + 1)} (hj : ¬ CoReach I j)
    (hk : CoReach I k) (w : List Sym) : I.eval w j k = 0 := by
  rcases (I.eval_nonneg w j k).lt_or_eq with h | h
  · exact absurd (coReach_step I hk w h) hj
  · exact h.symm

/-! ### Zeroing rows -/

/-- Zero the rows of the states outside `P` (which must contain the last state). -/
noncomputable def zeroRows (I : MatrixInterp d) (P : Fin (d + 1) → Prop)
    (hl : P (Fin.last d)) : MatrixInterp d where
  mat σ i j := if P i then I.mat σ i j else 0
  nonneg σ i j := by
    by_cases h : P i
    · simp only [h, if_true]; exact I.nonneg σ i j
    · simp only [h, if_false]; exact le_refl 0
  bottom_row σ j := by simp only [hl, if_true]; exact I.bottom_row σ j

theorem zeroRows_eval (I : MatrixInterp d) (P : Fin (d + 1) → Prop) (hl : P (Fin.last d))
    (hclosed : ∀ σ i k, P i → ¬ P k → I.mat σ i k = 0) :
    ∀ (w : List Sym) (i j : Fin (d + 1)), P i → (zeroRows I P hl).eval w i j = I.eval w i j
  | [], i, j, _ => rfl
  | σ :: w, i, j, hi => by
    show ((zeroRows I P hl).mat σ * (zeroRows I P hl).eval w) i j = (I.mat σ * I.eval w) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (if P i then I.mat σ i k else 0) * _ = _
    rw [if_pos hi]
    by_cases hk : P k
    · rw [zeroRows_eval I P hl hclosed w k j hk]
    · rw [hclosed σ i k hi hk, zero_mul, zero_mul]

theorem zeroRows_eval_cons_out (I : MatrixInterp d) (P : Fin (d + 1) → Prop) (hl : P (Fin.last d))
    (σ : Sym) (w : List Sym) (i j : Fin (d + 1)) (hi : ¬ P i) :
    (zeroRows I P hl).eval (σ :: w) i j = 0 := by
  show ((zeroRows I P hl).mat σ * (zeroRows I P hl).eval w) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  show (if P i then I.mat σ i k else 0) * _ = 0
  rw [if_neg hi, zero_mul]

theorem rule_lhs_cons (r : Rule) : ∃ σ w, r.lhs = σ :: w := by
  cases r <;> exact ⟨_, _, rfl⟩

theorem rule_rhs_cons (r : Rule) : ∃ σ w, r.rhs = σ :: w := by
  cases r <;> exact ⟨_, _, rfl⟩

theorem zeroRows_weak (I : MatrixInterp d) (P : Fin (d + 1) → Prop) (hl : P (Fin.last d))
    (hclosed : ∀ σ i k, P i → ¬ P k → I.mat σ i k = 0) (hw : I.WeaklyOrients) :
    (zeroRows I P hl).WeaklyOrients := by
  intro r i j
  by_cases hi : P i
  · rw [zeroRows_eval I P hl hclosed _ i j hi, zeroRows_eval I P hl hclosed _ i j hi]
    exact hw r i j
  · obtain ⟨σ, w, hσ⟩ := rule_lhs_cons r
    obtain ⟨τ, v, hτ⟩ := rule_rhs_cons r
    rw [hσ, hτ, zeroRows_eval_cons_out I P hl σ w i j hi, zeroRows_eval_cons_out I P hl τ v i j hi]

/-! ### Zeroing columns -/

/-- Zero the columns of the states outside `Q` (which must contain the last state). -/
noncomputable def zeroCols (I : MatrixInterp d) (Q : Fin (d + 1) → Prop)
    (hl : Q (Fin.last d)) : MatrixInterp d where
  mat σ i j := if Q j then I.mat σ i j else 0
  nonneg σ i j := by
    by_cases h : Q j
    · simp only [h, if_true]; exact I.nonneg σ i j
    · simp only [h, if_false]; exact le_refl 0
  bottom_row σ j := by
    by_cases h : Q j
    · simp only [h, if_true]; exact I.bottom_row σ j
    · simp only [h, if_false]
      have : j ≠ Fin.last d := fun e => h (e ▸ hl)
      rw [if_neg this]

theorem zeroCols_eval (I : MatrixInterp d) (Q : Fin (d + 1) → Prop) (hl : Q (Fin.last d))
    (hclosed : ∀ (w : List Sym) k j, ¬ Q k → Q j → I.eval w k j = 0) :
    ∀ (w : List Sym) (i j : Fin (d + 1)), Q j → (zeroCols I Q hl).eval w i j = I.eval w i j
  | [], i, j, _ => rfl
  | σ :: w, i, j, hj => by
    show ((zeroCols I Q hl).mat σ * (zeroCols I Q hl).eval w) i j = (I.mat σ * I.eval w) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (if Q k then I.mat σ i k else 0) * _ = _
    by_cases hk : Q k
    · rw [if_pos hk, zeroCols_eval I Q hl hclosed w k j hj]
    · rw [if_neg hk, hclosed w k j hk hj, zero_mul, mul_zero]

theorem zeroCols_eval_out (I : MatrixInterp d) (Q : Fin (d + 1) → Prop) (hl : Q (Fin.last d)) :
    ∀ (σ : Sym) (w : List Sym) (i j : Fin (d + 1)), ¬ Q j →
      (zeroCols I Q hl).eval (σ :: w) i j = 0
  | σ, [], i, j, hj => by
    show ((zeroCols I Q hl).mat σ * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) i j = 0
    rw [Matrix.mul_one]
    show (if Q j then I.mat σ i j else 0) = 0
    rw [if_neg hj]
  | σ, τ :: w, i, j, hj => by
    show ((zeroCols I Q hl).mat σ * (zeroCols I Q hl).eval (τ :: w)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [zeroCols_eval_out I Q hl τ w k j hj, mul_zero]

theorem zeroCols_weak (I : MatrixInterp d) (Q : Fin (d + 1) → Prop) (hl : Q (Fin.last d))
    (hclosed : ∀ (w : List Sym) k j, ¬ Q k → Q j → I.eval w k j = 0) (hw : I.WeaklyOrients) :
    (zeroCols I Q hl).WeaklyOrients := by
  intro r i j
  by_cases hj : Q j
  · rw [zeroCols_eval I Q hl hclosed _ i j hj, zeroCols_eval I Q hl hclosed _ i j hj]
    exact hw r i j
  · obtain ⟨σ, w, hσ⟩ := rule_lhs_cons r
    obtain ⟨τ, v, hτ⟩ := rule_rhs_cons r
    rw [hσ, hτ, zeroCols_eval_out I Q hl σ w i j hj, zeroCols_eval_out I Q hl τ v i j hj]

/-! ### Both at once -/

/-- Rows of unreachable states zeroed (needs the last state reachable). -/
noncomputable def trimR (I : MatrixInterp d) (hl : Reach I (Fin.last d)) : MatrixInterp d :=
  zeroRows I (Reach I) hl

/-- Then columns of the states not co-reachable (in the row-trimmed interpretation). -/
noncomputable def trimRC (I : MatrixInterp d) (hl : Reach I (Fin.last d)) : MatrixInterp d :=
  zeroCols (trimR I hl) (CoReach (trimR I hl)) (coReach_last _)

theorem trimR_weak (I : MatrixInterp d) (hl : Reach I (Fin.last d)) (hw : I.WeaklyOrients) :
    (trimR I hl).WeaklyOrients :=
  zeroRows_weak I _ hl (fun σ _ _ hi hk => mat_eq_zero_of_reach I hi hk σ) hw

theorem trimRC_weak (I : MatrixInterp d) (hl : Reach I (Fin.last d)) (hw : I.WeaklyOrients) :
    (trimRC I hl).WeaklyOrients :=
  zeroCols_weak _ _ _ (fun w _ _ hk hj => eval_eq_zero_of_coReach _ hk hj w) (trimR_weak I hl hw)

theorem trimR_eval_first (I : MatrixInterp d) (hl : Reach I (Fin.last d)) (w : List Sym)
    (j : Fin (d + 1)) : (trimR I hl).eval w 0 j = I.eval w 0 j :=
  zeroRows_eval I _ hl (fun σ _ _ hi hk => mat_eq_zero_of_reach I hi hk σ) w 0 j (reach_zero I)

/-- The top-right entry of every word is unchanged. -/
theorem trimRC_corner (I : MatrixInterp d) (hl : Reach I (Fin.last d)) (w : List Sym) :
    (trimRC I hl).eval w 0 (Fin.last d) = I.eval w 0 (Fin.last d) := by
  unfold trimRC
  rw [zeroCols_eval _ _ _ (fun w _ _ hk hj => eval_eq_zero_of_coReach _ hk hj w) w 0 _
    (coReach_last _)]
  exact trimR_eval_first I hl w _

theorem trimRC_mat (I : MatrixInterp d) (hl : Reach I (Fin.last d)) (σ : Sym) (i j : Fin (d + 1)) :
    (trimRC I hl).mat σ i j =
      if CoReach (trimR I hl) j then (if Reach I i then I.mat σ i j else 0) else 0 := rfl

theorem coReach_mono_trimR (I : MatrixInterp d) (hl : Reach I (Fin.last d)) {k : Fin (d + 1)}
    (h : CoReach (trimR I hl) k) : CoReach I k := by
  obtain ⟨w, hw⟩ := h
  by_cases hk : Reach I k
  · refine ⟨w, ?_⟩
    rw [← zeroRows_eval I _ hl (fun σ _ _ hi hk => mat_eq_zero_of_reach I hi hk σ) w k _ hk]
    exact hw
  · -- the row of an unreachable state is zero: only the empty word is left
    cases w with
    | nil => exact ⟨[], hw⟩
    | cons σ w =>
      rw [show (trimR I hl).eval (σ :: w) k (Fin.last d) = 0 from
        zeroRows_eval_cons_out I _ hl σ w k _ hk] at hw
      exact absurd hw (lt_irrefl 0)

/-- **Equalize dead states.** For an interpretation with a strict rule there is one of the
same dimension, weakly orienting, with the same first entries and the same strict rule,
upper triangular if the old one is, keeping every equality between diagonal entries at a state, and
vanishing on the diagonal at dead states. -/
theorem equalize_dead (I : MatrixInterp d) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ J : MatrixInterp d, (∀ σ, 1 ≤ J.mat σ 0 0) ∧ J.WeaklyOrients ∧ J.StrictlyOrients r ∧
      (I.IsUpperTriangular → J.IsUpperTriangular) ∧
      (∀ σ τ i, I.mat σ i i = I.mat τ i i → J.mat σ i i = J.mat τ i i) ∧
      (∀ σ i, (¬ Reach I i ∨ ¬ CoReach I i) → J.mat σ i i = 0) := by
  have hl := reach_last_of_strict I hs
  refine ⟨trimRC I hl, ?_, trimRC_weak I hl hw, ?_, ?_, ?_, ?_⟩
  · intro σ
    have hc0 : CoReach (trimR I hl) 0 := by
      refine coReach_zero_of_strict (trimR I hl) (r := r) ?_
      unfold MatrixInterp.StrictlyOrients
      rw [trimR_eval_first, trimR_eval_first]; exact hs
    rw [trimRC_mat, if_pos hc0, if_pos (reach_zero I)]
    exact h00 σ
  · unfold MatrixInterp.StrictlyOrients
    rw [trimRC_corner, trimRC_corner]; exact hs
  · intro hT σ i j hji
    rw [trimRC_mat, hT σ i j hji]
    split_ifs <;> rfl
  · intro σ τ i h
    rw [trimRC_mat, trimRC_mat]
    split_ifs
    · exact h
    · rfl
    · rfl
  · intro σ i hdead
    rw [trimRC_mat]
    split_ifs with h1 h2
    · rcases hdead with h | h
      · exact absurd h2 h
      · exact absurd (coReach_mono_trimR I hl h1) h
    · rfl
    · rfl

/-- **Dead unequal states are harmless.** If no upper triangular interpretation of dimension
`d` with equal diagonals of `f` and `t` has a strict rule, then no upper triangular
interpretation of dimension `d` whose states with `f_i ≠ t_i` are all dead has one. -/
theorem no_strict_of_dead_unequal
    (hEq : ∀ J : MatrixInterp d, J.IsUpperTriangular → (∀ σ, 1 ≤ J.mat σ 0 0) →
      J.WeaklyOrients → (∀ i, J.mat .t i i = J.mat .f i i) → ∀ r, ¬ J.StrictlyOrients r)
    (I : MatrixInterp d) (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients)
    (hdead : ∀ i, I.mat .t i i ≠ I.mat .f i i → ¬ Reach I i ∨ ¬ CoReach I i) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨J, hJ0, hJw, hJs, hJT, hJe, hJd⟩ := equalize_dead I h00 hw hs
  refine hEq J (hJT hT) hJ0 hJw ?_ r hJs
  intro i
  by_cases he : I.mat .t i i = I.mat .f i i
  · exact hJe .t .f i he
  · rw [hJd .t i (hdead i he), hJd .f i (hdead i he)]

end LogicUnity.Lanes.OpusC

#print axioms LogicUnity.Lanes.OpusC.equalize_dead
#print axioms LogicUnity.Lanes.OpusC.no_strict_of_dead_unequal
