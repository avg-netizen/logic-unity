import LogicUnity.CrossRepo.RnWilkenLandmarksSibling
import LogicUnity.CrossRepo.RnRootKStep

/-!
# `σ = sup_n B(n)`: an improved lower bound and the exactness reduction

Lane: claudep F4 (`lanes/claudep/F4-sigma`).  Setting: `presents (· ≤ 2) false rows` alone.

`B n = RnLimitRowCode.value n`, `σ = RnLimitIterationCode.iterationSup`, `R_k = rootMin rows k`
(the least `X` with `X ≤₁ X + ε₀·(ω·k+1)`), `W(k,0) = R_k + ε₀·(ω·k+1)`.

Lower bound (all unconditional):

* `e_omega_sq_lt_rootMin_two_mul`: `ε₀·ω^(ω²) < R_2·ω`.
* `e_omega_sq_mul_pow_le`: `ε₀·ω^(ω²)·(ω^ω)^j ≤ R_(j+2)·ω`.
* `rootMin_lt_sibling_one`: `R_k < B(1)` for `k ≥ 1`.
* **`e_omega_sq_sq_le_sibling_one`**: `ε₀·ω^(ω²)·ω^(ω²) ≤ B(1)`   (`= ε₀·ω^(ω²·2)`).
* **`e_omega_sq_sq_omega_le_sigma`**: `ε₀·ω^(ω²)·ω^(ω²)·ω^ω ≤ σ`   (`= ε₀·ω^(ω²·2+ω)`).
* `old_bound_lt_new`: the previous bound `ε₀·ω^(ω²+ω)` is strictly below the new one.

Exactness reduction (conditional on explicitly stated landmark hypotheses):

* **`iterationSup_eq_iSup_of_landmarks`**: for any sequence `E n` of positive ordinals, if
  for every `n ≥ 1`
  (U) `E n ≤₁ E n·(ω+1)+n`, `E n·ω <₂ E n·(ω+1)`, `E n·ω ≤₁ E n·(ω+1)+n`,
  (L) every pair `c <₂ b` with `c ≤₁ b+n` (under some `r`) has `E n ≤ b`, and
  (A) `E n·(ω+1)+n < E (n+1)`,
  then `σ = ⨆ n, E (n+1)`.  The intended instance is `E n = ε_(ω^n)`, giving `σ = ε_(ω^ω)`.
  (U) and (L) are not proved here; they are the missing lemmas.  The two halves are
  `iterationSup_le_of_upper` (from U, A) and `iSup_le_iterationSup_of_exclusion` (from L).
-/

namespace LogicUnity.CrossRepo.RnSigmaExact

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnRootK
open LogicUnity.CrossRepo.RnLimitIterationCode
open LogicUnity.CrossRepo.RnWilkenLandmarksSibling
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "B" => RnLimitRowCode.value

/-! ### 1. The lower bound -/

/-- `ε₀·ω^(ω²) < R_2·ω`. -/
theorem e_omega_sq_lt_rootMin_two_mul (hR : presents (· ≤ 2) false rows) :
    eT * ω ^ (ω ^ 2) < rootMin rows 2 * ω := by
  have h := RnSharedCalibration.omega_sq_lt_shared hR (k := 2) le_rfl 0
  rw [RnRootK.value_zero hR (by omega)] at h
  have hB : Bw 2 ≤ rootMin rows 2 := by
    have := (Bw_add_nat_lt 2 0).le.trans (P_omega_le_rootMin hR le_rfl)
    simpa using this
  have h2 : rootMin rows 2 + Bw 2 ≤ rootMin rows 2 * ω := by
    calc rootMin rows 2 + Bw 2 ≤ rootMin rows 2 + rootMin rows 2 := add_le_add le_rfl hB
      _ = rootMin rows 2 * 2 := by
        rw [show (2 : Ordinal) = 1 + 1 by norm_num, mul_add, mul_one]
      _ ≤ rootMin rows 2 * ω := mul_le_mul' le_rfl (natCast_lt_omega0 2).le
  exact h.trans_le h2

/-- `ω·ω^ω = ω^ω`. -/
theorem omega_mul_opow_omega : (ω : Ordinal) * ω ^ ω = ω ^ ω := by
  calc (ω : Ordinal) * ω ^ ω = ω ^ (1 : Ordinal) * ω ^ ω := by rw [opow_one]
    _ = ω ^ ((1 : Ordinal) + ω) := (opow_add _ _ _).symm
    _ = ω ^ ω := by rw [one_add_omega0]

/-- `ε₀·ω^(ω²)·(ω^ω)^j ≤ R_(j+2)·ω`. -/
theorem e_omega_sq_mul_pow_le (hR : presents (· ≤ 2) false rows) : ∀ j : ℕ,
    eT * ω ^ (ω ^ 2) * (ω ^ ω) ^ j ≤ rootMin rows (j + 2) * ω
  | 0 => by simpa using (e_omega_sq_lt_rootMin_two_mul hR).le
  | j + 1 => by
    rw [pow_succ ((ω : Ordinal) ^ (ω : Ordinal)) j, ← mul_assoc]
    calc eT * ω ^ (ω ^ 2) * (ω ^ ω) ^ j * ω ^ ω
        ≤ rootMin rows (j + 2) * ω * ω ^ ω := mul_le_mul' (e_omega_sq_mul_pow_le hR j) le_rfl
      _ = rootMin rows (j + 2) * ω ^ ω := by rw [mul_assoc, omega_mul_opow_omega]
      _ ≤ rootMin rows (j + 2 + 1) := rootMin_succ_ge_omega_pow hR (by omega)
      _ ≤ rootMin rows (j + 1 + 2) * ω := by
        simpa using mul_le_mul' (le_refl (rootMin rows (j + 2 + 1))) one_lt_omega0.le

/-- `R_k < B(1)` for every `k ≥ 1`. -/
theorem rootMin_lt_sibling_one (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    rootMin rows k < B 1 := by
  have h : RnSharedRootCode.value k 0 < B 1 := (RnSharedCalibration.chain hR).2.2.1 k 0 hk
  rw [RnRootK.value_zero hR hk] at h
  exact lt_of_le_of_lt le_self_add h

/-- `ε₀·ω^(ω²)·(ω^ω)^j < B(1)` for every `j`. -/
theorem e_omega_sq_mul_pow_lt_sibling_one (hR : presents (· ≤ 2) false rows) (j : ℕ) :
    eT * ω ^ (ω ^ 2) * (ω ^ ω) ^ j < B 1 :=
  ((e_omega_sq_mul_pow_le hR j).trans (rootMin_succ_ge hR (by omega))).trans_lt
    (rootMin_lt_sibling_one hR (by omega))

/-- `ω^(ω²) = (ω^ω)^ω`. -/
theorem opow_omega_sq : (ω : Ordinal) ^ ((ω : Ordinal) ^ 2) = (ω ^ ω) ^ ω := by
  rw [pow_two, opow_mul]

/-- **`ε₀·ω^(ω²)·ω^(ω²) ≤ B(1)`**, i.e. `ε₀·ω^(ω²·2) ≤ B(1)`. -/
theorem e_omega_sq_sq_le_sibling_one (hR : presents (· ≤ 2) false rows) :
    eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) ≤ B 1 := by
  apply le_of_not_gt
  intro h
  have h1 : (1 : Ordinal) < ω ^ ω := one_lt_omega0.trans_le (left_le_opow _ omega0_pos)
  rw [show (ω : Ordinal) ^ ((ω : Ordinal) ^ 2) = (ω ^ ω) ^ ω from opow_omega_sq] at h
  obtain ⟨c, hc, hlt⟩ := (lt_mul_iff_of_isSuccLimit
    (isSuccLimit_opow h1 isSuccLimit_omega0)).1 h
  obtain ⟨i, hi, hci⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans h1).ne'
    isSuccLimit_omega0).1 hc
  obtain ⟨m, rfl⟩ := lt_omega0.1 hi
  rw [opow_natCast] at hci
  have := (e_omega_sq_mul_pow_lt_sibling_one hR m)
  rw [← opow_omega_sq] at hlt
  exact (not_le.2 hlt) ((mul_le_mul' le_rfl hci.le).trans this.le)

/-- **`ε₀·ω^(ω²)·ω^(ω²)·ω^ω ≤ σ`**, i.e. `ε₀·ω^(ω²·2+ω) ≤ σ`. -/
theorem e_omega_sq_sq_omega_le_sigma (hR : presents (· ≤ 2) false rows) :
    eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) * ω ^ ω ≤ iterationSup :=
  (mul_le_mul' (e_omega_sq_sq_le_sibling_one hR) le_rfl).trans
    (RnSigmaOmegaBound.sibling_one_mul_omega_pow_omega_le_sigma hR)

/-- The previous Lean bound `ε₀·ω^(ω²+ω)` is strictly below the new one. -/
theorem old_bound_lt_new :
    eT * (ω : Ordinal) ^ ((ω : Ordinal) ^ (2 : ℕ) + (ω : Ordinal)) <
      eT * ω ^ (ω ^ 2) * ω ^ (ω ^ 2) * ω ^ ω := by
  have hpos : (0 : Ordinal) < eT * ω ^ (ω ^ 2) :=
    mul_pos RnTopPoint.e_pos (opow_pos _ omega0_pos)
  have hexp : (ω : Ordinal) < (ω : Ordinal) ^ 2 + ω := by
    have h1 : (ω : Ordinal) < ω * ω := by
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left omega0_pos).2 one_lt_omega0
    rw [pow_two]
    exact h1.trans_le le_self_add
  rw [opow_add, ← mul_assoc, mul_assoc (eT * ω ^ (ω ^ 2)), ← opow_add]
  exact (mul_lt_mul_iff_of_pos_left hpos).2
    ((opow_lt_opow_iff_right one_lt_omega0).2 hexp)

/-- The improved bound in one statement: the old bound is strictly below a lower bound of `σ`. -/
theorem old_bound_lt_sigma (hR : presents (· ≤ 2) false rows) :
    eT * (ω : Ordinal) ^ ((ω : Ordinal) ^ (2 : ℕ) + (ω : Ordinal)) < iterationSup :=
  old_bound_lt_new.trans_le (e_omega_sq_sq_omega_le_sigma hR)

/-! ### 2. Exactness, conditional on the landmark hypotheses -/

/-- **Upper half.**  If for every `n ≥ 1` the point `E n` carries the pair
`E n·ω <₂ E n·(ω+1)` with reach `n` past the target (U), and that configuration ends below
`E (n+1)` (A), then `σ ≤ ⨆ n, E (n+1)`. -/
theorem iterationSup_le_of_upper (hR : presents (· ≤ 2) false rows) (E : ℕ → Ordinal)
    (hpos : ∀ n, 0 < E n)
    (hU : ∀ n : ℕ, 1 ≤ n → rows 1 (E n) (E n * (ω + 1) + (n : Ordinal)) ∧
      rows 2 (E n * ω) (E n * (ω + 1)) ∧ rows 1 (E n * ω) (E n * (ω + 1) + (n : Ordinal)))
    (hA : ∀ n : ℕ, 1 ≤ n → E n * (ω + 1) + (n : Ordinal) < E (n + 1)) :
    iterationSup ≤ ⨆ n, E (n + 1) := by
  unfold iterationSup
  apply Ordinal.iSup_le
  intro n
  obtain ⟨h1, h2, h3⟩ := hU (n + 1) (by omega)
  calc B n ≤ B (n + 1) := (RnLimitRowCode.value_strictMono hR).monotone (Nat.le_succ n)
    _ ≤ E (n + 1) * (ω + 1) + ((n + 1 : ℕ) : Ordinal) :=
      value_le_of_epsilon_reach hR (hpos (n + 1)) (n + 1) h1 h2 h3
    _ ≤ E (n + 1 + 1) := (hA (n + 1) (by omega)).le
    _ ≤ ⨆ n, E (n + 1) := Ordinal.le_iSup (fun n => E (n + 1)) (n + 1)

/-- **Lower half (the exclusion).**  If for every `n ≥ 1` no pair `c <₂ b` with `c ≤₁ b + n`
(under some `r`) has its target below `E n` (L), then `⨆ n, E (n+1) ≤ σ`. -/
theorem iSup_le_iterationSup_of_exclusion (hR : presents (· ≤ 2) false rows) (E : ℕ → Ordinal)
    (hL : ∀ n : ℕ, 1 ≤ n → ∀ r c b : Ordinal, r < c → c < b → rows 1 r (b + (n : Ordinal)) →
      rows 1 c (b + (n : Ordinal)) → rows 2 c b → E n ≤ b) :
    (⨆ n, E (n + 1)) ≤ iterationSup := by
  apply Ordinal.iSup_le
  intro n
  obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := value_pair hR (n + 1)
  calc E (n + 1) ≤ b := hL (n + 1) (by omega) r c b hrc hcb hr hc hp
    _ ≤ b + ((n + 1 : ℕ) : Ordinal) := le_self_add
    _ = B (n + 1) := hv.symm
    _ ≤ iterationSup := (value_lt_iterationSup hR (n + 1)).le

/-- **Exactness reduction.**  (U) + (A) + (L) give `σ = ⨆ n, E (n+1)`. -/
theorem iterationSup_eq_iSup_of_landmarks (hR : presents (· ≤ 2) false rows) (E : ℕ → Ordinal)
    (hpos : ∀ n, 0 < E n)
    (hU : ∀ n : ℕ, 1 ≤ n → rows 1 (E n) (E n * (ω + 1) + (n : Ordinal)) ∧
      rows 2 (E n * ω) (E n * (ω + 1)) ∧ rows 1 (E n * ω) (E n * (ω + 1) + (n : Ordinal)))
    (hL : ∀ n : ℕ, 1 ≤ n → ∀ r c b : Ordinal, r < c → c < b → rows 1 r (b + (n : Ordinal)) →
      rows 1 c (b + (n : Ordinal)) → rows 2 c b → E n ≤ b)
    (hA : ∀ n : ℕ, 1 ≤ n → E n * (ω + 1) + (n : Ordinal) < E (n + 1)) :
    iterationSup = ⨆ n, E (n + 1) :=
  le_antisymm (iterationSup_le_of_upper hR E hpos hU hA)
    (iSup_le_iterationSup_of_exclusion hR E hL)

end LogicUnity.CrossRepo.RnSigmaExact

#print axioms LogicUnity.CrossRepo.RnSigmaExact.e_omega_sq_lt_rootMin_two_mul
#print axioms LogicUnity.CrossRepo.RnSigmaExact.e_omega_sq_mul_pow_le
#print axioms LogicUnity.CrossRepo.RnSigmaExact.rootMin_lt_sibling_one
#print axioms LogicUnity.CrossRepo.RnSigmaExact.e_omega_sq_sq_le_sibling_one
#print axioms LogicUnity.CrossRepo.RnSigmaExact.e_omega_sq_sq_omega_le_sigma
#print axioms LogicUnity.CrossRepo.RnSigmaExact.old_bound_lt_new
#print axioms LogicUnity.CrossRepo.RnSigmaExact.old_bound_lt_sigma
#print axioms LogicUnity.CrossRepo.RnSigmaExact.iterationSup_le_of_upper
#print axioms LogicUnity.CrossRepo.RnSigmaExact.iSup_le_iterationSup_of_exclusion
#print axioms LogicUnity.CrossRepo.RnSigmaExact.iterationSup_eq_iSup_of_landmarks
