import LogicUnity.CrossRepo.RnSerialCalibrationEpoch
import LogicUnity.CrossRepo.RnCompositionalComparison
import LogicUnity.CrossRepo.RnRow1Exactness

/-!
# Numerical calibration of the serial values: `T_k = ε₀·(ω·k+1)`

Setting: `presents (· ≤ 2) false rows` and nothing else. For the serial
original codes `serialCode k n` of `RnCompositionalCode` (k unit blocks
`c <₁ a <₂ b`, then a free tail of n points), with `k ≥ 1`:

* `mu k` is the explicit vector
  `(Bw j + ε₀, Bw j + ε₀·ω, Bw (j+1))_{j<k}, (Bw k + 1, …, Bw k + n)`,
  i.e. `(ε₀·(ω·j+1)+ε₀, ε₀·ω·(j+1), ε₀·(ω·(j+1)+1))` with `Bw 0 = 0`.
* `mu_realizes`, `mu_least`: it is a positive cover and lies pointwise below
  every positive cover (`muCode_isLeast` on the original carrier).
* `mu_exact`, `muCode_exact`: it is an exact signed realization through row 2.
* `value_eq`: `value k n = Bw k + n`; `T_eq`: `value k 0 = ε₀·(ω·k+1)`;
  `V_eq`: `value k n = ε₀·(ω·k+1) + n`.

This discharges the numerical identification of `T_k`, k ≥ 2, left open in
A-R1032 and the serial correspondence notes. It formalizes the Gemini memo
`2026-12-14-rn-serial-tk-calibration-blueprint.md` §3 (Theorem 4), through the
hard-wall shift theorem (`RnSerialCalibrationShift`) instead of the memo's
epoch-by-epoch re-derivation.
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns R1Calculator
open LogicUnity.CrossRepo.RnFirstPairWitness
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open LogicUnity.CrossRepo.RnCompositionalCode
open LogicUnity.CrossRepo.RnCompositionalComparison
open scoped Ordinal

variable {rows : Rows}

/-! ### The explicit vector -/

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

theorem mu_strictMono (k : ℕ) : StrictMono (mu k) := fun _ _ h => mu_lt h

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

/-! ### The serial values -/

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

/-- **`T_k = ε₀·(ω·k+1)`** for every `k ≥ 1`. -/
theorem T_eq (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    value k 0 = ε₀ * (ω * (k : Ord) + 1) := by
  rw [value_eq hR hk, Nat.cast_zero, add_zero, Bw_eq hk]

/-- **`V(k,n) = ε₀·(ω·k+1) + n`** for every `k ≥ 1`, `n`. -/
theorem V_eq (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    value k n = ε₀ * (ω * (k : Ord) + 1) + (n : Ord) := by
  rw [value_eq hR hk, Bw_eq hk]

/-! ### Exactness -/

theorem first_of_rows1 (hR : presents (· ≤ 2) false rows) {k n : ℕ} (i j : Fin (3 * k + n))
    (h : rows 1 (mu k i.val) (mu k j.val)) : first k i.val j.val := by
  have hij : i.val ≤ j.val := by
    by_contra hlt
    exact (not_le.2 (mu_lt (k := k) (not_le.1 hlt))) (rows_le hR (by decide) h)
  rcases hij.lt_or_eq with hlt | heq
  · by_cases hj : j.val < 3 * k
    · have hi : i.val < 3 * k := hlt.trans hj
      by_cases hb : i.val / 3 = j.val / 3
      · exact ⟨hij, Or.inr ⟨hb, hj⟩⟩
      · exfalso
        exact hardWall_Bw hR (i.val / 3 + 1) _ (mu_block_le hi) _
          ((Bw_strictMono.monotone (by omega)).trans_lt (mu_block_gt hj)) h
    · exfalso
      by_cases hi : i.val < 3 * k
      · exact hardWall_Bw hR k _ ((mu_block_le hi).trans (Bw_strictMono.monotone (by omega)))
          _ (mu_tail_gt (by omega)) h
      · rw [mu_tail (by omega), mu_tail (by omega)] at h
        have hst : ((i.val - 3 * k + 1 : ℕ) : Ord) ≤ ((j.val - 3 * k + 1 : ℕ) : Ord) := by
          exact_mod_cast (show i.val - 3 * k + 1 ≤ j.val - 3 * k + 1 by omega)
        rw [shift_row hR (hardWall_Bw hR k) (Or.inl rfl) hst] at h
        push_cast at h
        exact not_rows1_succ hR (by exact_mod_cast (show i.val - 3 * k + 1 < j.val - 3 * k + 1
          by omega)) h
  · exact ⟨hij, Or.inl heq⟩

theorem second_of_rows2 (hR : presents (· ≤ 2) false rows) {k n : ℕ} (i j : Fin (3 * k + n))
    (h : rows 2 (mu k i.val) (mu k j.val)) : second k i.val j.val := by
  rcases first_of_rows1 hR i j (rows2_rows1 hR h) with ⟨hij, heq | ⟨hb, hj⟩⟩
  · exact Or.inl heq
  · rcases hij.lt_or_eq with hlt | heq
    · have hi : i.val < 3 * k := hlt.trans hj
      rw [mu_block hi, mu_block hj, hb] at h
      have hrs : i.val % 3 < j.val % 3 := by omega
      have hoff := off_lt hrs (Nat.mod_lt _ (by omega))
      rw [shift_row hR (hardWall_Bw hR _) (Or.inr rfl) hoff.le] at h
      by_cases h12 : i.val % 3 = 1 ∧ j.val % 3 = 2
      · exact Or.inr ⟨hb, h12.1, h12.2, hj⟩
      · exfalso
        have hr0 : i.val % 3 = 0 := by omega
        rw [hr0, off_zero] at h hoff
        rcases (show j.val % 3 = 1 ∨ j.val % 3 = 2 by omega) with h1 | h2
        · rw [h1, off_one] at h
          exact e_lt_w.ne ((diag_P hR (e_lt_w.trans w_lt_P) w_lt_P).1 h)
        · rw [h2, off_two] at h hoff
          exact e_lt_w.ne (pair_first_epoch hR hoff le_rfl h).1
    · exact Or.inl heq

/-- **Exactness** of the explicit vector on the explicit carrier. -/
theorem mu_exact (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i j : Fin (3 * k + n)) :
    (first k i.val j.val ↔ rows 1 (mu k i.val) (mu k j.val)) ∧
      (second k i.val j.val ↔ rows 2 (mu k i.val) (mu k j.val)) :=
  ⟨⟨(mu_realizes hR k n).2.1 i j, first_of_rows1 hR i j⟩,
    ⟨(mu_realizes hR k n).2.2 i j, second_of_rows2 hR i j⟩⟩

/-! ### On the original carrier -/

/-- The explicit vector on the original code's carrier. -/
noncomputable def muCode (k n : ℕ) : Fin (size (serialCode k n)) → Ord := fun i => mu k i.val

/-- **The unique pointwise least positive cover** of `serialCode k n`. -/
theorem muCode_isLeast (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (serialCode k n) f} (muCode k n) := by
  refine ⟨covers_of_realizes hR.1 (mu_realizes hR k n), ?_⟩
  intro f hf i
  exact mu_least hR hk (realizes_of_covers hf) (fromCodeIndex k n i)

/-- **The least cover is an exact signed realization** through row 2. -/
theorem muCode_exact (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    RnRow1Exactness.ExactThrough rows 2 (serialCode k n) (muCode k n) := by
  intro r hr i j
  have hi : i.val < 3 * k + n := by rw [← serialCode_size]; exact i.isLt
  have hj : j.val < 3 * k + n := by rw [← serialCode_size]; exact j.isLt
  have hex := mu_exact hR k n ⟨i.val, hi⟩ ⟨j.val, hj⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · rw [RnRow1Exactness.rel_zero_iff, hR.1]
    exact ((mu_strictMono k).le_iff_le).symm
  · rw [serialCode_first hi hj]
    exact hex.1
  · rw [serialCode_second hi hj]
    exact hex.2

end LogicUnity.CrossRepo.RnSerialCalibration

#print axioms LogicUnity.CrossRepo.RnSerialCalibration.mu_least
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.value_eq
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.T_eq
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.V_eq
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.mu_exact
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.muCode_isLeast
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.muCode_exact
