import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-!
# Epoch walls and the proper row-two pairs below ε₀·ω²

Setting: `presents (· ≤ 2) false rows` and nothing else.

* `hardWall_P`: `P = ε₀·(ω+1) = ε₀·ω + ε₀` is a hard wall. The parameter-free
  Σ₁ sentence "a proper `<₂`-pair exists" is false below any bound `≤ P` (P is
  the least proper target, A-R1032) and true below any bound `> P`.
* `Bw k` (`Bw 0 = 0`, `Bw (k+1) = Bw k + P`) are hard walls (`hardWall_Bw`), by
  closure of walls under addition; `Bw (k+1) = ε₀·(ω·(k+1)+1)` (`Bw_succ_eq`)
  and `Bw k + ε₀·ω = ε₀·(ω·(k+1))` (`A_eq`).
* `pair_Bw`: `rows 2 (Bw k + ε₀·ω) (Bw (k+1))`, the shifted first pair.
* `pair_first_epoch`: the only proper pair with target `≤ P` is `(ε₀·ω, P)`.
  This is the step A-R1033 found unsupported in the memo (case
  `ε₀·ω < a < P`); it is proved here by reached-tail locality and
  `no_pureR1_predecessor_epsilon`.
* `pair_classification`: every proper pair with target below `ε₀·ω²` is
  `(Bw k + ε₀·ω, Bw (k+1)) = (ε₀·ω·(k+1), ε₀·(ω·(k+1)+1))` for some `k`.
* `source_ge_of_rows1`: no row-one edge crosses `ε₀·ω²` (it is a limit of walls).
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns R1Calculator
open LogicUnity.CrossRepo.RnFirstPairWitness
open LogicUnity.CrossRepo.RnEpsilonLowerBound
open scoped Ordinal

variable {rows : Rows}

/-- The first epoch length `ε₀·(ω+1)`. -/
noncomputable def P : Ord := ε₀ * ω + ε₀

theorem P_eq : P = ε₀ * (ω + 1) := by rw [P, mul_add_one]

theorem w_lt_P : (ε₀ : Ord) * ω < P := lt_add_pos _ eps_pos

theorem P_pos : 0 < P := eps_mul_omega_pos.trans w_lt_P

theorem e_lt_w : (ε₀ : Ord) < ε₀ * ω := by
  simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left eps_pos).2 one_lt_omega0

/-- Epoch walls. -/
noncomputable def Bw : ℕ → Ord
  | 0 => 0
  | k + 1 => Bw k + P

theorem Bw_succ (k : ℕ) : Bw (k + 1) = Bw k + P := rfl

theorem Bw_strictMono : StrictMono Bw :=
  strictMono_nat_of_lt_succ fun _ => lt_add_pos _ P_pos

/-- The A-points: `Bw k + ε₀·ω = ε₀·(ω·(k+1))`. -/
theorem A_eq (k : ℕ) : Bw k + ε₀ * ω = ε₀ * (ω * ((k : Ord) + 1)) := by
  cases k with
  | zero => simp [Bw]
  | succ k =>
    have ih := A_eq k
    calc Bw (k + 1) + ε₀ * ω = Bw k + ε₀ * ω + (ε₀ + ε₀ * ω) := by
          rw [Bw_succ, P]; simp only [add_assoc]
      _ = Bw k + ε₀ * ω + ε₀ * ω := by rw [← mul_one_add, one_add_omega0]
      _ = ε₀ * (ω * ((k : Ord) + 1)) + ε₀ * ω := by rw [ih]
      _ = ε₀ * (ω * ((k : Ord) + 1) + ω) := (mul_add _ _ _).symm
      _ = ε₀ * (ω * (((k + 1 : ℕ) : Ord) + 1)) := by
          rw [← mul_add_one ω ((k : Ord) + 1)]; push_cast; rfl

/-- The walls numerically: `Bw (k+1) = ε₀·(ω·(k+1)+1)`. -/
theorem Bw_succ_eq (k : ℕ) : Bw (k + 1) = ε₀ * (ω * ((k : Ord) + 1) + 1) := by
  rw [Bw_succ, P, ← add_assoc, A_eq, ← mul_add_one]

theorem Bw_eq {k : ℕ} (hk : 0 < k) : Bw k = ε₀ * (ω * (k : Ord) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Bw_succ_eq]
  push_cast
  rfl

theorem Bw_A_lt (k : ℕ) : Bw k + ε₀ * ω < Bw (k + 1) := by
  rw [Bw_succ]
  exact (add_lt_add_iff_left _).2 w_lt_P

/-- `ε₀·ω·k ≤ Bw k`. -/
theorem epsW_le_Bw (k : ℕ) : ε₀ * ω * (k : Ord) ≤ Bw k := by
  cases k with
  | zero => simp [Bw]
  | succ k =>
    rw [Bw_succ_eq, mul_assoc]
    push_cast
    exact (mul_le_mul_iff_right₀ eps_pos).2 le_self_add

theorem Bw_lt_top (k : ℕ) : Bw k < ε₀ * ω ^ 2 := by
  have h1 : Bw k < ε₀ * ω * ((k : Ord) + 1) := by
    cases k with
    | zero => simp [Bw]
    | succ k =>
      rw [Bw_succ_eq, mul_assoc]
      push_cast
      apply (mul_lt_mul_iff_of_pos_left eps_pos).2
      rw [mul_add_one ω ((k : Ord) + 1)]
      exact (add_lt_add_iff_left _).2 one_lt_omega0
  apply h1.trans
  rw [pow_two, ← mul_assoc]
  apply (mul_lt_mul_iff_of_pos_left eps_mul_omega_pos).2
  exact_mod_cast natCast_lt_omega0 (k + 1)

theorem exists_Bw_above {y : Ord} (hy : y < ε₀ * ω ^ 2) : ∃ k, y < Bw k := by
  rw [pow_two, ← mul_assoc] at hy
  obtain ⟨q, hq, hyq⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hy
  obtain ⟨n, rfl⟩ := lt_omega0.1 hq
  exact ⟨n, hyq.trans_le (epsW_le_Bw n)⟩

/-! ### Walls -/

/-- **P is a hard wall.** -/
theorem hardWall_P (hR : presents (· ≤ 2) false rows) : HardWall rows P := by
  intro u hu y hy h
  have h2 : (fun k : ℕ => k ≤ 2) 2 := le_rfl
  have key := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) u y).1 h).2 [2] (by simp) 0
    RnCorrespondenceCap.pairMatrix RnCorrespondenceCap.pairMatrix_inScope (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hb := (RnCorrespondenceCap.sigma_pair_iff rows (· ≤ 2) false h2 y (fun _ => 0)).2
    ⟨ε₀ * ω, P, w_lt_P.trans hy, hy, w_lt_P, firstPair_witness_of_presents' hR⟩
  obtain ⟨p', q', _, hq', hpq', h'⟩ :=
    (RnCorrespondenceCap.sigma_pair_iff rows (· ≤ 2) false h2 u (fun _ => 0)).1 (key.2 hb)
  have ht := RnSharpTargetBound.pairTargets_epsilon_mul_omega_succ hR p' q' hpq' h'
  rw [← P_eq] at ht
  exact (not_lt.2 ht) (hq'.trans_le hu)

theorem hardWall_Bw (hR : presents (· ≤ 2) false rows) : ∀ k, HardWall rows (Bw k)
  | 0 => hardWall_zero hR
  | k + 1 => hardWall_add hR (hardWall_Bw hR k) (hardWall_P hR)

/-- **The shifted first pair** `ε₀·ω·(k+1) <₂ ε₀·(ω·(k+1)+1)`. -/
theorem pair_Bw (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    rows 2 (Bw k + ε₀ * ω) (Bw (k + 1)) := by
  rw [Bw_succ]
  exact (shift_row hR (hardWall_Bw hR k) (Or.inr rfl) w_lt_P.le).2
    (firstPair_witness_of_presents' hR)

theorem pair_Bw' (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    rows 2 (ε₀ * (ω * ((k : Ord) + 1))) (ε₀ * (ω * ((k : Ord) + 1) + 1)) := by
  rw [← A_eq, ← Bw_succ_eq]
  exact pair_Bw hR k

/-- **Epoch periodicity.** Each epoch `[Bw k, Bw k + β]` is an exact copy of
`[0, β]` for rows one and two (every `β`, in particular `β = P`). -/
theorem epoch_copy (hR : presents (· ≤ 2) false rows) (k : ℕ) {a c : Ord} (hac : a ≤ c) :
    (rows 1 (Bw k + a) (Bw k + c) ↔ rows 1 a c) ∧ (rows 2 (Bw k + a) (Bw k + c) ↔ rows 2 a c) :=
  shift_iff hR (hardWall_Bw hR k) c a hac

/-! ### The first epoch -/

theorem pairTargets_P (hR : presents (· ≤ 2) false rows) :
    RnCorrespondenceCap.PairTargetsAbove rows P := by
  have h := RnSharpTargetBound.pairTargets_epsilon_mul_omega_succ hR
  rwa [← P_eq] at h

/-- Row one agrees with the semantic pure-R₁ relation at targets `≤ P`. -/
theorem agree_P (hR : presents (· ≤ 2) false rows) {a b : Ord} (hb : b ≤ P) :
    rows 1 a b ↔ PureR1.R1 a b :=
  (RnInitialReduct.first_agreement_canon hR (pairTargets_P hR) b hb a).trans (S1_one a b)

/-- Row two is diagonal below `P`. -/
theorem diag_P (hR : presents (· ≤ 2) false rows) {a b : Ord} (ha : a < P) (hb : b < P) :
    rows 2 a b ↔ a = b :=
  RnInitialReduct.second_diagonal_of_pairTargets hR (pairTargets_P hR) a b ha hb

/-- A point strictly inside `(ε₀·ω, P)` does not reach `P`. -/
theorem not_rows1_interior_P (hR : presents (· ≤ 2) false rows) {a : Ord}
    (h1 : ε₀ * ω < a) (h2 : a < P) : ¬ rows 1 a P := by
  intro h
  rw [agree_P hR le_rfl] at h
  have hw : ε₀ * ω + (a - ε₀ * ω) = a := Ordinal.add_sub_cancel_of_le h1.le
  have hδ : 0 < a - ε₀ * ω := by
    rcases eq_zero_or_pos (a - ε₀ * ω) with h0 | h0
    · rw [h0, add_zero] at hw
      exact absurd hw h1.ne
    · exact h0
  have hδe : a - ε₀ * ω < ε₀ := by
    apply (add_lt_add_iff_left (ε₀ * ω)).1
    rw [hw]
    exact h2
  have hroot : PureR1.R1 (ε₀ * ω) (ε₀ * ω + ε₀) := reach_omega le_self_add
  have hloc := (pure_locality hroot ε₀ le_rfl (a - ε₀ * ω) hδ).1
  rw [hw] at hloc
  exact no_pureR1_predecessor_epsilon hδe (hloc h)

/-- **First-epoch classification.** The only proper pair with target `≤ P`
is `(ε₀·ω, P)`. -/
theorem pair_first_epoch (hR : presents (· ≤ 2) false rows) {a c : Ord} (hac : a < c)
    (hc : c ≤ P) (h : rows 2 a c) : a = ε₀ * ω ∧ c = P := by
  have hcP : c = P := le_antisymm hc (pairTargets_P hR a c hac h)
  subst hcP
  refine ⟨?_, rfl⟩
  have hsrc : ε₀ * ω ≤ a := by
    have := RnFirstPairMinima.firstSource_le hac h
    rwa [firstSource_eq_epsilon_mul_omega hR] at this
  rcases hsrc.lt_or_eq with hlt | heq
  · exact absurd (rows2_rows1 hR h) (not_rows1_interior_P hR hlt hac)
  · exact heq.symm

/-! ### All epochs below ε₀·ω² -/

/-- **Pair classification below ε₀·ω².** -/
theorem pair_classification (hR : presents (· ≤ 2) false rows) {x y : Ord} (hxy : x < y)
    (h : rows 2 x y) (hy : y < ε₀ * ω ^ 2) :
    ∃ k, x = Bw k + ε₀ * ω ∧ y = Bw (k + 1) := by
  have hex : ∃ k, y ≤ Bw k := by
    obtain ⟨k, hk⟩ := exists_Bw_above hy
    exact ⟨k, hk.le⟩
  set K := Nat.find hex with hKdef
  have hK : y ≤ Bw K := Nat.find_spec hex
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0] at hK
    exact (not_lt.2 hK) ((zero_le : (0 : Ord) ≤ x).trans_lt hxy)
  obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hjy : Bw j < y := by
    have := Nat.find_min hex (show j < K by omega)
    exact not_le.1 this
  have hyP : y ≤ Bw j + P := by rw [← Bw_succ, ← hj]; exact hK
  have hxj : Bw j < x := by
    by_contra hle
    exact hardWall_Bw hR j x (not_lt.1 hle) y hjy (rows2_rows1 hR h)
  have hx' : Bw j + (x - Bw j) = x := Ordinal.add_sub_cancel_of_le hxj.le
  have hy' : Bw j + (y - Bw j) = y := Ordinal.add_sub_cancel_of_le hjy.le
  have hac : x - Bw j < y - Bw j := by
    rw [← add_lt_add_iff_left (Bw j), hx', hy']
    exact hxy
  have hcP : y - Bw j ≤ P := by
    rw [← add_le_add_iff_left (Bw j), hy']
    exact hyP
  have h2 : rows 2 (x - Bw j) (y - Bw j) := by
    rw [← hx', ← hy'] at h
    exact (shift_row hR (hardWall_Bw hR j) (Or.inr rfl) hac.le).1 h
  obtain ⟨ha, hc⟩ := pair_first_epoch hR hac hcP h2
  refine ⟨j, ?_, ?_⟩
  · rw [← hx', ha]
  · rw [Bw_succ, ← hy', hc]

/-- **No row-one edge crosses ε₀·ω²**, a limit of hard walls. -/
theorem source_ge_of_rows1 (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (h : rows 1 x y) (hy : ε₀ * ω ^ 2 ≤ y) : ε₀ * ω ^ 2 ≤ x := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_Bw_above (not_le.1 hx)
  exact hardWall_Bw hR k x hk.le y ((Bw_lt_top k).trans_le hy) h

/-- Every proper pair is either an epoch pair or lies entirely at or above ε₀·ω². -/
theorem pair_cases (hR : presents (· ≤ 2) false rows) {x y : Ord} (hxy : x < y)
    (h : rows 2 x y) :
    (∃ k, x = Bw k + ε₀ * ω ∧ y = Bw (k + 1)) ∨ (ε₀ * ω ^ 2 ≤ x ∧ ε₀ * ω ^ 2 ≤ y) := by
  rcases lt_or_ge y (ε₀ * ω ^ 2) with hy | hy
  · exact Or.inl (pair_classification hR hxy h hy)
  · exact Or.inr ⟨source_ge_of_rows1 hR (rows2_rows1 hR h) hy, hy⟩

end LogicUnity.CrossRepo.RnSerialCalibration

#print axioms LogicUnity.CrossRepo.RnSerialCalibration.hardWall_Bw
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.pair_Bw'
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.pair_first_epoch
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.pair_classification
#print axioms LogicUnity.CrossRepo.RnSerialCalibration.pair_cases
