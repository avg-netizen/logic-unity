-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSerialCalibration; 230 of 414 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnCompositionalComparison
import LogicUnity.CrossRepo.RnSerialCalibrationEpoch

/-! # RnSerialCalibration

31 of the 40 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSerialCalibration:
`pair_lower`, `not_rows1_succ`, `value_eq`.
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns R1Calculator

open LogicUnity.CrossRepo.RnFirstPairWitness

open LogicUnity.CrossRepo.RnEpsilonLowerBound

open LogicUnity.CrossRepo.RnCompositionalCode

open LogicUnity.CrossRepo.RnCompositionalComparison

open scoped Ordinal

variable {rows : Rows}

/-- Offsets inside one unit block. -/
noncomputable def off (r : ℕ) : Ord := if r = 0 then ε₀ else if r = 1 then ε₀ * ω else P

theorem off_zero : off 0 = ε₀ := rfl

theorem off_one : off 1 = ε₀ * ω := by simp [off]

theorem off_two : off 2 = P := by simp [off]

theorem off_cases {r : ℕ} (hr : r < 3) : r = 0 ∨ r = 1 ∨ r = 2 := by omega

theorem off_lt {r s : ℕ} (hrs : r < s) (hs : s < 3) : off r < off s := by
  rcases off_cases hs with rfl | rfl | rfl
  · omega
  · obtain rfl : r = 0 := by omega
    rw [off_zero, off_one]
    exact e_lt_w
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [off_zero, off_two]
      exact e_lt_w.trans w_lt_P
    · rw [off_one, off_two]
      exact w_lt_P

theorem off_le_P (r : ℕ) : off r ≤ P := by
  unfold off
  split_ifs
  · exact (e_lt_w.trans w_lt_P).le
  · exact w_lt_P.le
  · exact le_rfl

theorem eps_le_off (r : ℕ) : (ε₀ : Ord) ≤ off r := by
  unfold off
  split_ifs
  · exact le_rfl
  · exact e_lt_w.le
  · exact (e_lt_w.trans w_lt_P).le

theorem off_pos (r : ℕ) : 0 < off r := eps_pos.trans_le (eps_le_off r)

theorem R1_off {r s : ℕ} (hrs : r ≤ s) (hs : s < 3) : PureR1.R1 (off r) (off s) := by
  rcases hrs.lt_or_eq with hlt | rfl
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [off_zero]
      exact epsilon_reaches (eps_le_off s)
    · obtain rfl : s = 2 := by omega
      rw [off_one, off_two]
      exact reach_omega le_self_add
  · exact PureR1.R1_refl _

/-- The explicit least cover of `serialCode k n`, as a function of the index. -/
noncomputable def mu (k i : ℕ) : Ord :=
  if i < 3 * k then Bw (i / 3) + off (i % 3) else Bw k + ((i - 3 * k + 1 : ℕ) : Ord)

theorem mu_block {k i : ℕ} (hi : i < 3 * k) : mu k i = Bw (i / 3) + off (i % 3) := if_pos hi

theorem mu_tail {k i : ℕ} (hi : 3 * k ≤ i) : mu k i = Bw k + ((i - 3 * k + 1 : ℕ) : Ord) :=
  if_neg (by omega)

theorem mu_block_le {k i : ℕ} (hi : i < 3 * k) : mu k i ≤ Bw (i / 3 + 1) := by
  rw [mu_block hi, Bw_succ]
  exact (add_le_add_iff_left _).2 (off_le_P _)

theorem mu_block_gt {k i : ℕ} (hi : i < 3 * k) : Bw (i / 3) < mu k i := by
  rw [mu_block hi]
  exact lt_add_pos _ (off_pos _)

theorem mu_tail_gt {k i : ℕ} (hi : 3 * k ≤ i) : Bw k < mu k i := by
  rw [mu_tail hi]
  exact lt_add_pos _ (by exact_mod_cast Nat.succ_pos _)

theorem mu_lt {k i j : ℕ} (hij : i < j) : mu k i < mu k j := by
  by_cases hj : j < 3 * k
  · have hi : i < 3 * k := hij.trans hj
    by_cases hb : i / 3 = j / 3
    · rw [mu_block hi, mu_block hj, hb]
      exact (add_lt_add_iff_left _).2 (off_lt (by omega) (Nat.mod_lt _ (by omega)))
    · exact (mu_block_le hi).trans_lt ((Bw_strictMono.monotone (by omega)).trans_lt
        (mu_block_gt hj))
  · by_cases hi : i < 3 * k
    · exact (mu_block_le hi).trans_lt ((Bw_strictMono.monotone (by omega)).trans_lt
        (mu_tail_gt (by omega)))
    · rw [mu_tail (by omega), mu_tail (by omega)]
      apply (add_lt_add_iff_left _).2
      exact_mod_cast (show i - 3 * k + 1 < j - 3 * k + 1 by omega)

/-! ### Positive cover and pointwise minimality -/

theorem mu_realizes (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    Realizes rows k n (fun i => mu k i.val) := by
  refine ⟨fun i j hij => mu_lt hij, ?_, ?_⟩
  · intro i j h
    rcases h with ⟨hle, heq | ⟨hb, hj⟩⟩
    · change rows 1 (mu k i.val) (mu k j.val)
      rw [heq]
      exact rows_refl hR one_pos (by decide) _
    · have hi : i.val < 3 * k := lt_of_le_of_lt hle hj
      change rows 1 (mu k i.val) (mu k j.val)
      rw [mu_block hi, mu_block hj, hb]
      have hrs : i.val % 3 ≤ j.val % 3 := by omega
      rw [shift_row hR (hardWall_Bw hR _) (Or.inl rfl)
        ((PureR1.R1_le (R1_off hrs (Nat.mod_lt _ (by omega)))))]
      exact (agree_P hR (off_le_P _)).2 (R1_off hrs (Nat.mod_lt _ (by omega)))
  · intro i j h
    rcases h with heq | ⟨hb, hi1, hj2, hj⟩
    · change rows 2 (mu k i.val) (mu k j.val)
      rw [heq]
      exact rows_refl hR (by decide) le_rfl _
    · have hi : i.val < 3 * k := by omega
      change rows 2 (mu k i.val) (mu k j.val)
      rw [mu_block hi, mu_block hj, hb, hi1, hj2, off_one, off_two, ← Bw_succ]
      exact pair_Bw hR _

/-- A proper pair whose target lies above `Bw j` starts at or above the
`j`-th source and ends at or above the `(j+1)`-th wall. -/
theorem pair_lower (hR : presents (· ≤ 2) false rows) {x y : Ord} (hxy : x < y)
    (h : rows 2 x y) {j : ℕ} (hj : Bw j < y) :
    Bw (j + 1) ≤ y ∧ Bw j + ε₀ * ω ≤ x := by
  rcases pair_cases hR hxy h with ⟨m, rfl, rfl⟩ | ⟨hx, hy⟩
  · have hjm : j ≤ m := Nat.lt_succ_iff.1 (Bw_strictMono.lt_iff_lt.1 hj)
    exact ⟨Bw_strictMono.monotone (by omega),
      add_le_add (Bw_strictMono.monotone hjm) le_rfl⟩
  · exact ⟨(Bw_lt_top _).le.trans hy,
      ((Bw_A_lt j).trans (Bw_lt_top _)).le.trans hx⟩

theorem not_rows1_succ (hR : presents (· ≤ 2) false rows) {z y : Ord} (hy : z + 1 < y) :
    ¬ rows 1 (z + 1) y := by
  intro h
  have key := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) _ _).1 h).2 [1] (by simp) 1
    (.le 0 1) (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => z)
    (fun _ _ => lt_add_one z)
  have hy' : sigma rows (· ≤ 2) false y (.le 0 1) [1] (fun _ => z) :=
    ⟨fun _ => z + 1, fun _ => hy, by
      simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
  obtain ⟨a, ha, hna⟩ := key.2 hy'
  simp [sigma, OriginalProblems.Patterns.Matrix.eval] at hna
  exact (not_lt.2 (Order.lt_add_one_iff.1 (ha 0))) hna

section Least

variable {k n : ℕ} {f : Fin (3 * k + n) → Ord}

/-- `f` read on natural indices. -/
noncomputable def F (f : Fin (3 * k + n) → Ord) (i : ℕ) : Ord :=
  if h : i < 3 * k + n then f ⟨i, h⟩ else 0

theorem F_val (f : Fin (3 * k + n) → Ord) (i : Fin (3 * k + n)) : F f i.val = f i := by
  simp [F, i.isLt]

theorem F_lt (hf : Realizes rows k n f) {i j : ℕ} (hij : i < j) (hj : j < 3 * k + n) :
    F f i < F f j := by
  rw [F, F, dif_pos (hij.trans hj), dif_pos hj]
  exact hf.1 (show (⟨i, _⟩ : Fin (3 * k + n)) < ⟨j, hj⟩ from hij)

theorem F_first (hf : Realizes rows k n f) {i j : ℕ} (hij : i ≤ j) (hb : i / 3 = j / 3)
    (hj : j < 3 * k) : rows 1 (F f i) (F f j) := by
  rw [F, F, dif_pos (by omega), dif_pos (by omega)]
  exact hf.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨hij, Or.inr ⟨hb, hj⟩⟩

theorem F_second (hf : Realizes rows k n f) {j : ℕ} (hj : j < k) :
    rows 2 (F f (3 * j + 1)) (F f (3 * j + 2)) := by
  rw [F, F, dif_pos (by omega), dif_pos (by omega)]
  apply hf.2.2 ⟨3 * j + 1, by omega⟩ ⟨3 * j + 2, by omega⟩
  show second k (3 * j + 1) (3 * j + 2)
  unfold second
  omega

theorem block_lower (hR : presents (· ≤ 2) false rows) (hf : Realizes rows k n f) :
    ∀ j, j < k → Bw (j + 1) ≤ F f (3 * j + 2) ∧ Bw j + ε₀ * ω ≤ F f (3 * j + 1) := by
  intro j
  induction j with
  | zero =>
    intro hk
    have hlt := F_lt hf (show 1 < 2 by omega) (by omega)
    exact pair_lower hR hlt (F_second hf hk) ((zero_le : (0 : Ord) ≤ _).trans_lt hlt)
  | succ j ih =>
    intro hk
    have hprev := (ih (by omega)).1
    have hlt := F_lt hf (show 3 * (j + 1) + 1 < 3 * (j + 1) + 2 by omega) (by omega)
    have hgt : Bw (j + 1) < F f (3 * (j + 1) + 2) :=
      hprev.trans_lt (F_lt hf (by omega) (by omega))
    exact pair_lower hR hlt (F_second hf hk) hgt

theorem root_lower (hR : presents (· ≤ 2) false rows) (hf : Realizes rows k n f) {j : ℕ}
    (hj : j < k) : Bw j + ε₀ ≤ F f (3 * j) := by
  have hA := (block_lower hR hf j hj).2
  have h1 : rows 1 (F f (3 * j)) (F f (3 * j + 1)) := F_first hf (by omega) (by omega) (by omega)
  have hBA : Bw j < F f (3 * j + 1) := (lt_add_pos _ eps_mul_omega_pos).trans_le hA
  have hgt : Bw j < F f (3 * j) := by
    by_contra hle
    exact hardWall_Bw hR j _ (not_lt.1 hle) _ hBA h1
  by_contra hlt
  rw [not_le] at hlt
  have hδ : Bw j + (F f (3 * j) - Bw j) = F f (3 * j) := Ordinal.add_sub_cancel_of_le hgt.le
  have hδpos : 0 < F f (3 * j) - Bw j := by
    rcases eq_zero_or_pos (F f (3 * j) - Bw j) with h0 | h0
    · rw [h0, add_zero] at hδ
      exact absurd hδ hgt.ne
    · exact h0
  have hδe : F f (3 * j) - Bw j < ε₀ := by
    rw [← add_lt_add_iff_left (Bw j), hδ]
    exact hlt
  have hbtw := Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) hlt.le
    ((add_le_add_iff_left (Bw j)).2 e_lt_w.le |>.trans hA) h1
  rw [← hδ] at hbtw
  rw [shift_row hR (hardWall_Bw hR j) (Or.inl rfl) hδe.le,
    agree_P hR (e_lt_w.trans w_lt_P).le] at hbtw
  exact no_pureR1_predecessor_epsilon hδe hbtw

theorem tail_lower (hR : presents (· ≤ 2) false rows) (hf : Realizes rows k n f) (hk : 0 < k) :
    ∀ t, t < n → Bw k + ((t + 1 : ℕ) : Ord) ≤ F f (3 * k + t) := by
  intro t
  induction t with
  | zero =>
    intro hn
    have hB := (block_lower hR hf (k - 1) (by omega)).1
    rw [show k - 1 + 1 = k by omega] at hB
    have hlt := hB.trans_lt (F_lt hf (show 3 * (k - 1) + 2 < 3 * k + 0 by omega) (by omega))
    simpa using Order.add_one_le_of_lt hlt
  | succ t ih =>
    intro hn
    have hlt := (ih (by omega)).trans_lt
      (F_lt hf (show 3 * k + t < 3 * k + (t + 1) by omega) (by omega))
    have h := Order.add_one_le_of_lt hlt
    rw [add_assoc] at h
    exact_mod_cast h

/-- **Pointwise minimality** of the explicit vector. -/
theorem mu_least (hR : presents (· ≤ 2) false rows) (hk : 0 < k)
    (hf : Realizes rows k n f) (i : Fin (3 * k + n)) : mu k i.val ≤ f i := by
  rw [← F_val f i]
  by_cases hi : i.val < 3 * k
  · rw [mu_block hi]
    have hj : i.val / 3 < k := by omega
    have hrepr : i.val = 3 * (i.val / 3) + i.val % 3 := (Nat.div_add_mod _ _).symm
    rcases off_cases (Nat.mod_lt i.val (show 3 > 0 by omega)) with h0 | h1 | h2
    · rw [h0, off_zero]
      have := root_lower hR hf hj
      rwa [show 3 * (i.val / 3) = i.val by omega] at this
    · rw [h1, off_one]
      have := (block_lower hR hf _ hj).2
      rwa [show 3 * (i.val / 3) + 1 = i.val by omega] at this
    · rw [h2, off_two, ← Bw_succ]
      have := (block_lower hR hf _ hj).1
      rwa [show 3 * (i.val / 3) + 2 = i.val by omega] at this
  · rw [mu_tail (by omega)]
    have := tail_lower hR hf hk (i.val - 3 * k) (by omega)
    rwa [show 3 * k + (i.val - 3 * k) = i.val by omega] at this

end Least

theorem mu_top {k : ℕ} (hk : 0 < k) (n : ℕ) : mu k (3 * k + n - 1) = Bw k + (n : Ord) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mu_block (by omega), show (3 * k + 0 - 1) / 3 = k - 1 by omega,
      show (3 * k + 0 - 1) % 3 = 2 by omega, off_two, ← Bw_succ, show k - 1 + 1 = k by omega]
    simp
  · rw [mu_tail (by omega), show 3 * k + n - 1 - 3 * k + 1 = n by omega]

/-- **Serial values**: `V(k,n) = Bw k + n`. -/
theorem value_eq (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    value k n = Bw k + (n : Ord) := by
  have hpos : 0 < 3 * k + n := by omega
  apply le_antisymm
  · have h := value_le hR hpos (mu_realizes hR k n)
    rwa [show (top k n hpos).val = 3 * k + n - 1 from rfl, mu_top hk] at h
  · obtain ⟨f, hf, hfv⟩ := value_attained hR hpos
    have h := mu_least hR hk hf (top k n hpos)
    rw [show (top k n hpos).val = 3 * k + n - 1 from rfl, mu_top hk] at h
    rwa [hfv] at h

end LogicUnity.CrossRepo.RnSerialCalibration
