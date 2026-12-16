import LogicUnity.CrossRepo.RnBeyondCoreFirstPair

/-!
# RnBeyondCoreOmegaSq: Global `coreBound * (ω + 1)`-Shift, Iterated Beyond-Core `<₂`-Pairs, and Pure-`R₃` Bound Past `coreBound * ω²` (II-7)

Establishes unconditionally from `presents (· ≤ 2) false rows` a family of exact pairs and barriers through `coreBound * ω ^ 2` (`υ₁ · ω²`, where `υ₁ = coreBound = 1^∞`) and
transfers it to every pure-`R₃` presentation `presents (· ≤ 3) false R` (Lineages II-7):

1. **Uniqueness of `<₂`-target of `coreBound * ω` & `<₁`-maximality of `coreBound * (ω + 1)`:**
   * `unique_rowTwo_target_coreBound_mul_omega`: `coreBound * (ω + 1)` is the unique proper
     `<₂`-target of `coreBound * ω` in all of `Ord`.
   * `not_rowOne_from_coreBound_mul_omega_succ`: `coreBound * (ω + 1)` has no proper
     `<₁`-successors in `Ord`.
   * `no_rowTwo_crossing_coreBound_mul_omega_succ`: no `<₂`-edge crosses or starts at
     `coreBound * (ω + 1)`.
   * `rowOne_const_above_coreBound_mul_omega_succ`: every `u ≤ coreBound * (ω + 1)` has
     constant `rows 1 u ·` behavior above `coreBound * (ω + 1)`.

2. **Global translation isomorphism at `H m = coreBound * (ω * m + 1)` (`m ≥ 1`):**
   * `shift_coreBound_mul_omega_succ` and `shift_H`: for all `m : ℕ` and `0 < a ≤ b`,
     `rows r (H m + a) (H m + b) ↔ rows r a b` for `r = 1, 2`.

3. **Exact iterated beyond-core `<₂`-pairs and `<₂`-barriers through `coreBound * ω ^ 2`:**
   * `coreBound_mul_omega_mul_nat_rowOne_all`: `coreBound * (ω * (m + 1)) <₁ ∞`.
   * `coreBound_mul_omega_mul_nat_rowTwo_succ`:
     `rows 2 (coreBound * (ω * (m + 1))) (coreBound * (ω * (m + 1) + 1))`.
   * `unique_rowTwo_target_coreBound_mul_omega_mul_nat` & `unique_rowTwo_pred_H`:
     unique proper `<₂`-target and unique proper `<₂`-predecessor at every stage `m ≥ 1`.
   * `no_rowTwo_crossing_H` & `no_rowTwo_crossing_coreBound_mul_omega_sq`:
     no `<₂`-edge crosses `H (m + 1)` or `coreBound * ω ^ 2`.

4. **Pure-`R₃` transfer past `coreBound * ω ^ 2` (II-7):**
   * `coreBound_mul_omega_sq_lt_of_cofinal_rowTwo`: every `y > 0` with cofinal
     `<₂`-predecessors in canonical pure `R₂` satisfies `coreBound * ω ^ 2 < y`.
   * `coreBound_mul_omega_sq_lt_third_source`: every proper `<₃`-source in every pure-`R₃`
     presentation satisfies `coreBound * ω ^ 2 < a`.
   * `agreement_through_coreBound_mul_omega_sq`: rows `0, 1, 2` of every pure-`R₃`
     presentation agree with canonical pure `R₂` through `Order.succ (coreBound * ω ^ 2)`.
   * `coreBound_mul_omega_mul_nat_rowTwo_in_R3`: all infinitely many beyond-core pairs
     `R 2 (coreBound * (ω * (m + 1))) (coreBound * (ω * (m + 1) + 1))` hold in pure `R₃`.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaSq

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1 R2 R1_iff_finiteReflection PreservesPattern
  R2_of_finiteExtensionReflection R2_actual_iff Matrix sigma2Truth TupleBelow)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_min1 coreBound_lt_of_cofinal_rowTwo)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_congr mem_canonicalRange_iff
  canonicalRange_two_eq)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  hardWall_zero shift_row not_rows1_succ)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall IsoBelow)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound
  add_lt_coreBound_of_hardWall)
open LogicUnity.CrossRepo.RnNu (Match Clean preserve shift two_between clean_of base_atoms put)
open LogicUnity.CrossRepo.RnSharedExact (ConstAbove iso_of_zeroC)
open scoped Ordinal

open LogicUnity.CrossRepo.RnBeyondCore
open LogicUnity.CrossRepo.RnBeyondCoreFirstPair

variable {rows : Rows}

/-! ### 1. Uniqueness of `<₂`-target of `coreBound * ω` and `<₁`-maximality of `coreBound * (ω + 1)` -/

private def phiTarget : Matrix ((0 + 2) + 1) :=
  .conj (.conj (.neg (.lessEqual 1 0)) (.second 0 1))
    (.disj (.lessEqual 2 1) (.first 0 2))

private theorem phiTarget_realize (x y z : Ord) :
    phiTarget.realize R1 R2 (Fin.append (Fin.append Fin.elim0 ![x, y]) ![z]) ↔
      (x < y ∧ R2 x y ∧ (y < z → R1 x z)) := by
  have h0 : Fin.append (Fin.append Fin.elim0 ![x, y]) ![z] 0 = x := rfl
  have h1 : Fin.append (Fin.append Fin.elim0 ![x, y]) ![z] 1 = y := rfl
  have h2 : Fin.append (Fin.append Fin.elim0 ![x, y]) ![z] 2 = z := rfl
  simp only [phiTarget, Matrix.realize, h0, h1, h2, not_le, or_iff_not_imp_left, and_assoc]

/-- **Unique `<₂`-target of `coreBound * ω`:** in all of `Ord`, `coreBound * (ω + 1)` is the
unique proper `<₂`-target of `coreBound * ω`. -/
theorem unique_rowTwo_target_coreBound_mul_omega (hR : presents (· ≤ 2) false rows)
    {b : Ord} (hb : coreBound * ω < b) :
    rows 2 (coreBound * ω) b ↔ b = coreBound * (ω + 1) := by
  have hag1 := (RnWilken313.agree hR).1
  have hag2 := (RnWilken313.agree hR).2
  constructor
  · intro h2
    rcases lt_trichotomy b (coreBound * (ω + 1)) with hlt | rfl | hgt
    · exact absurd h2 (noShort_coreBound hR hb hlt)
    · rfl
    · exfalso
      have hR2 : R2 (coreBound * ω) b := by rwa [← hag2]
      have hEl := ((R2_actual_iff (coreBound * ω) b).1 hR2).2
      have htrue_b : sigma2Truth R1 R2 b 0 2 1 phiTarget Fin.elim0 := by
        refine ⟨![coreBound * ω, coreBound * (ω + 1)], ?_, ?_⟩
        · intro i
          fin_cases i
          · exact hb
          · exact hgt
        · intro z hz
          rw [show z = ![z 0] by ext i; fin_cases i; rfl, phiTarget_realize]
          refine ⟨(mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one ω),
            by rw [← hag2]; exact coreBound_mul_omega_rowTwo_succ hR, ?_⟩
          intro hltz
          rw [← hag1]
          exact coreBound_mul_omega_rowOne_all hR
            ((mul_le_mul_of_nonneg_left le_self_add zero_le).trans hltz.le)
      have htrue_a : sigma2Truth R1 R2 (coreBound * ω) 0 2 1 phiTarget Fin.elim0 :=
        (hEl 0 2 1 phiTarget Fin.elim0 (fun i => i.elim0)).2 htrue_b
      obtain ⟨w, hw, hall⟩ := htrue_a
      let c := w 0
      let d := w 1
      have hc_lt : c < coreBound * ω := hw 0
      have hd_lt : d < coreBound * ω := hw 1
      obtain ⟨n, hdn⟩ : ∃ n : ℕ, d < coreBound * (n : Ord) := by
        have hmul : coreBound * ω = ⨆ n : ℕ, coreBound * (n : Ord) := by simp
        rw [hmul, Ordinal.lt_iSup_iff] at hd_lt
        exact hd_lt
      have hn_lt : coreBound * (n : Ord) < coreBound * ω :=
        (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 n)
      have hspec := hall ![coreBound * (n : Ord)] (fun i => by fin_cases i; exact hn_lt)
      rw [show w = ![c, d] by ext i; fin_cases i <;> rfl, phiTarget_realize] at hspec
      obtain ⟨hcd, hR2cd, hR1cn⟩ := hspec
      have h2cd : rows 2 c d := by rwa [hag2]
      have h1cn : rows 1 c (coreBound * (n : Ord)) := by rw [hag1]; exact hR1cn hdn
      obtain ⟨j, hjc, hcj⟩ := exists_nat_block_of_lt_mul_omega hc_lt
      rcases hjc.eq_or_lt with hjeq | hjlt
      · rw [← hjeq] at hcd h2cd
        cases j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero] at hcd h2cd
          exact hardWall_zero hR 0 le_rfl d hcd (rows2_rows1 hR h2cd)
        | succ m =>
          exact coreBound_mul_nat_not_rowTwo hR (Nat.succ_pos m) hcd h2cd
      · have hjn : j + 1 ≤ n := by
          by_contra hnot
          have hnj : n ≤ j := by omega
          have hle : coreBound * (n : Ord) ≤ coreBound * (j : Ord) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hnj) zero_le
          exact (hjlt.trans (hcd.trans hdn)).not_ge hle
        have hle1 : coreBound * ((j + 1 : ℕ) : Ord) ≤ coreBound * (n : Ord) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hjn) zero_le
        have h1cj : rows 1 c (coreBound * ((j + 1 : ℕ) : Ord)) :=
          rows1_between hR hcj.le hle1 h1cn
        let a := c - coreBound * (j : Ord)
        have hca : coreBound * (j : Ord) + a = c := Ordinal.add_sub_cancel_of_le hjlt.le
        have hapos : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * (j : Ord)), add_zero, hca]; exact hjlt
        have hac : a < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (j : Ord)), hca]
          simpa [Nat.cast_succ, mul_add_one] using hcj
        have h1a : rows 1 a coreBound := by
          rw [← hca, show coreBound * ((j + 1 : ℕ) : Ord) = coreBound * (j : Ord) + coreBound by
            rw [Nat.cast_succ, mul_add_one]] at h1cj
          exact (coreBound_shift_nat hR j hapos hac.le).1.1 h1cj
        exact coreBound_min1_of hR a hac h1a
  · rintro rfl
    exact coreBound_mul_omega_rowTwo_succ hR

/-- **`coreBound * (ω + 1)` has no proper `<₁`-successors:** for every `y > coreBound * (ω + 1)`,
`¬ rows 1 (coreBound * (ω + 1)) y`. -/
theorem not_rowOne_from_coreBound_mul_omega_succ (hR : presents (· ≤ 2) false rows)
    {y : Ord} (hy : coreBound * (ω + 1) < y) :
    ¬ rows 1 (coreBound * (ω + 1)) y := by
  intro h1
  have hag1 := (RnWilken313.agree hR).1
  have hag2 := (RnWilken313.agree hR).2
  have hRefl := ((R1_iff_finiteReflection (coreBound * (ω + 1)) y).1 (by rwa [← hag1])).2
  let F : Finset Ord := {coreBound * ω, coreBound * (ω + 1)}
  have hcw_lt : coreBound * ω < coreBound * (ω + 1) :=
    (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one ω)
  have hF : ∀ x ∈ F, x < y := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hcw_lt.trans hy
    · exact hy
  obtain ⟨f, hbelow, hfix, hpres⟩ := hRefl F hF
  have hmem0 : coreBound * ω ∈ F := by simp [F]
  have hmem1 : coreBound * (ω + 1) ∈ F := by simp [F]
  have hfix0 : f (coreBound * ω) = coreBound * ω := hfix _ hmem0 hcw_lt
  have hlt_d : coreBound * ω < f (coreBound * (ω + 1)) := by
    rw [← hfix0]
    exact (hpres.2.1 _ hmem0 _ hmem1).2 hcw_lt
  have hd_lt : f (coreBound * (ω + 1)) < coreBound * (ω + 1) := hbelow _ hmem1
  have h2_d : rows 2 (coreBound * ω) (f (coreBound * (ω + 1))) := by
    rw [← hfix0, hag2]
    exact (hpres.2.2.2 _ hmem0 _ hmem1).2 (by rw [← hag2]; exact coreBound_mul_omega_rowTwo_succ hR)
  exact noShort_coreBound hR hlt_d hd_lt h2_d

/-- **No `<₂`-edge crosses or starts at `coreBound * (ω + 1)`:** for every `u ≤ coreBound * (ω + 1)`
and every `y > coreBound * (ω + 1)`, `¬ rows 2 u y`. -/
theorem no_rowTwo_crossing_coreBound_mul_omega_succ (hR : presents (· ≤ 2) false rows)
    {u y : Ord} (hu : u ≤ coreBound * (ω + 1)) (hy : coreBound * (ω + 1) < y) :
    ¬ rows 2 u y := by
  have hcw_lt : coreBound * ω < coreBound * (ω + 1) :=
    (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one ω)
  rcases lt_trichotomy u (coreBound * ω) with hlt | rfl | hgt
  · exact no_rowTwo_crossing_coreBound_mul_omega hR hlt (hcw_lt.le.trans hy.le)
  · intro h2
    have heq := (unique_rowTwo_target_coreBound_mul_omega hR (hcw_lt.trans hy)).1 h2
    exact hy.ne' heq
  · rcases hu.eq_or_lt with rfl | hult
    · intro h2
      exact not_rowOne_from_coreBound_mul_omega_succ hR hy (rows2_rows1 hR h2)
    · intro h2
      have h1 : rows 1 u (coreBound * (ω + 1)) :=
        rows1_between hR hult.le hy.le (rows2_rows1 hR h2)
      let a := u - coreBound * ω
      have hua : coreBound * ω + a = u := Ordinal.add_sub_cancel_of_le hgt.le
      have hapos : 0 < a := by
        rw [← add_lt_add_iff_left (coreBound * ω), add_zero, hua]; exact hgt
      have hac : a < coreBound := sub_lt_of_lt_add' hgt.le (by rwa [← mul_add_one])
      have hsh := shift hR (cleanC_coreBound hR) hapos hac.le (mul_add_one coreBound ω).symm.le
      rw [hua, ← mul_add_one] at hsh
      exact coreBound_min1_of hR a hac (hsh.1.1 h1)

/-- **Constant `rows 1` behavior above `coreBound * (ω + 1)`:** for every `u ≤ coreBound * (ω + 1)`
and any `p, q > coreBound * (ω + 1)`, `rows 1 u p ↔ rows 1 u q`. -/
theorem rowOne_const_above_coreBound_mul_omega_succ (hR : presents (· ≤ 2) false rows)
    {u p q : Ord} (hu : u ≤ coreBound * (ω + 1))
    (hp : coreBound * (ω + 1) < p) (hq : coreBound * (ω + 1) < q) :
    rows 1 u p ↔ rows 1 u q := by
  have hcw_lt : coreBound * ω < coreBound * (ω + 1) :=
    (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one ω)
  rcases lt_trichotomy u (coreBound * ω) with hlt | rfl | hgt
  · obtain ⟨k, hku, huk⟩ := exists_nat_block_of_lt_mul_omega hlt
    rcases hku.eq_or_lt with rfl | hklt
    · cases k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero]
        have hp0 : (0 : Ord) < p := (mul_pos coreBound_pos omega0_pos).trans (hcw_lt.trans hp)
        have hq0 : (0 : Ord) < q := (mul_pos coreBound_pos omega0_pos).trans (hcw_lt.trans hq)
        exact iff_of_false (hardWall_zero hR 0 le_rfl p hp0) (hardWall_zero hR 0 le_rfl q hq0)
      | succ m =>
        have hle_p : coreBound * ((m + 1 : ℕ) : Ord) ≤ p :=
          ((mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 (m + 1))).le.trans
            (hcw_lt.le.trans hp.le)
        have hle_q : coreBound * ((m + 1 : ℕ) : Ord) ≤ q :=
          ((mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 (m + 1))).le.trans
            (hcw_lt.le.trans hq.le)
        exact iff_of_true
          (coreBound_mul_nat_rowOne_all hR (Nat.succ_pos m) hle_p)
          (coreBound_mul_nat_rowOne_all hR (Nat.succ_pos m) hle_q)
    · have hno : ∀ z, coreBound * (ω + 1) < z → ¬ rows 1 u z := by
        intro z hz h1
        have hkz : coreBound * ((k + 1 : ℕ) : Ord) ≤ z :=
          ((mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 (k + 1))).le.trans
            (hcw_lt.le.trans hz.le)
        have h1k : rows 1 u (coreBound * ((k + 1 : ℕ) : Ord)) :=
          rows1_between hR huk.le hkz h1
        let a := u - coreBound * (k : Ord)
        have hua : coreBound * (k : Ord) + a = u := Ordinal.add_sub_cancel_of_le hklt.le
        have hapos : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), add_zero, hua]; exact hklt
        have hac : a < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hua]
          simpa [Nat.cast_succ, mul_add_one] using huk
        rw [← hua, show coreBound * ((k + 1 : ℕ) : Ord) = coreBound * (k : Ord) + coreBound by
          rw [Nat.cast_succ, mul_add_one]] at h1k
        exact coreBound_min1_of hR a hac ((coreBound_shift_nat hR k hapos hac.le).1.1 h1k)
      exact iff_of_false (hno p hp) (hno q hq)
  · exact iff_of_true
      (coreBound_mul_omega_rowOne_all hR (hcw_lt.le.trans hp.le))
      (coreBound_mul_omega_rowOne_all hR (hcw_lt.le.trans hq.le))
  · rcases hu.eq_or_lt with rfl | hult
    · exact iff_of_false
        (not_rowOne_from_coreBound_mul_omega_succ hR hp)
        (not_rowOne_from_coreBound_mul_omega_succ hR hq)
    · have hno : ∀ z, coreBound * (ω + 1) < z → ¬ rows 1 u z := by
        intro z hz h1
        have h1c : rows 1 u (coreBound * (ω + 1)) := rows1_between hR hult.le hz.le h1
        let a := u - coreBound * ω
        have hua : coreBound * ω + a = u := Ordinal.add_sub_cancel_of_le hgt.le
        have hapos : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * ω), add_zero, hua]; exact hgt
        have hac : a < coreBound := sub_lt_of_lt_add' hgt.le (by rwa [← mul_add_one])
        have hsh := shift hR (cleanC_coreBound hR) hapos hac.le (mul_add_one coreBound ω).symm.le
        rw [hua, ← mul_add_one] at hsh
        exact coreBound_min1_of hR a hac (hsh.1.1 h1c)
      exact iff_of_false (hno p hp) (hno q hq)

/-! ### 2. Global `coreBound * (ω + 1)`-translation isomorphism and iterated `H m`-shift -/

/-- General global translation isomorphism above any barrier `x` whose `rows 1` behavior is
constant above `x` and which admits no outgoing or crossing `rows 2` edges. -/
private theorem shift_of_barrier (hR : presents (· ≤ 2) false rows) {x : Ord}
    (h1 : ∀ u ≤ x, ∀ p q, x < p → x < q → (rows 1 u p ↔ rows 1 u q))
    (h2 : ∀ u ≤ x, ∀ z, x < z → ¬ rows 2 u z)
    {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (x + a) (x + b) ↔ rows 1 a b) ∧ (rows 2 (x + a) (x + b) ↔ rows 2 a b) := by
  have a1 : (1 : Ord) ≤ a := Order.one_le_iff_pos.2 ha
  have b1 : (1 : Ord) ≤ b := a1.trans hab
  have ea := Ordinal.add_sub_cancel_of_le a1
  have eb := Ordinal.add_sub_cancel_of_le b1
  have hC : ConstAbove rows (x + 1) (b - 1) := by
    intro u hu p q hp _ hq _
    have hux : u ≤ x := Order.lt_add_one_iff.1 hu
    have hxp : x < p := Order.add_one_le_iff.1 hp
    have hxq : x < q := Order.add_one_le_iff.1 hq
    exact ⟨h1 u hux p q hxp hxq, iff_of_false (h2 u hux p hxp) (h2 u hux q hxq)⟩
  have hO : OpenWall rows 1 := by
    intro u hu z hz
    exact hardWall_zero hR u (Order.lt_one_iff.1 hu).le z (zero_lt_one.trans_le hz)
  have hI : IsoBelow rows (x + 1) 1 (b - 1 + 1) := by
    apply iso_of_zeroC hR hC (RnSharedExact.OpenWall.constAbove hR hO _)
    intro c _ _
    rcases eq_zero_or_pos c with rfl | hc
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have n1 := not_rows1_succ hR (lt_add_pos (x + 1) hc)
      have n2 : ¬ rows 1 1 (1 + c) := by
        simpa using not_rows1_succ hR (lt_add_pos ((0 : Ord) + 1) hc)
      exact ⟨iff_of_false n1 n2,
        iff_of_false (fun r => n1 (rows2_rows1 hR r))
          (fun r => n2 (rows2_rows1 hR r))⟩
  have hh := hI (a - 1) (b - 1)
    (by rw [← add_le_add_iff_left (1 : Ord), ea, eb]; exact hab) (lt_add_one _)
  rwa [add_assoc, add_assoc, ea, eb] at hh

/-- **Global `coreBound * (ω + 1)`-translation isomorphism:** for every `0 < a ≤ b`,
translating by `coreBound * (ω + 1)` preserves and reflects both `rows 1` and `rows 2`. -/
theorem shift_coreBound_mul_omega_succ (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (coreBound * (ω + 1) + a) (coreBound * (ω + 1) + b) ↔ rows 1 a b) ∧
    (rows 2 (coreBound * (ω + 1) + a) (coreBound * (ω + 1) + b) ↔ rows 2 a b) :=
  shift_of_barrier hR
    (fun _ hu _ _ hp hq => rowOne_const_above_coreBound_mul_omega_succ hR hu hp hq)
    (fun _ hu _ hz => no_rowTwo_crossing_coreBound_mul_omega_succ hR hu hz)
    ha hab

/-- The `m`-th beyond-core barrier: `H 0 = 0`, `H (m + 1) = coreBound * (ω * (m + 1) + 1)`. -/
noncomputable def H : ℕ → Ord
  | 0 => 0
  | m + 1 => coreBound * (ω * ((m + 1 : ℕ) : Ord) + 1)

theorem H_zero : H 0 = 0 := rfl

theorem H_one : H 1 = coreBound * (ω + 1) := by
  simp [H]

theorem H_add_H1 (m : ℕ) : H m + coreBound * (ω + 1) = H (m + 1) := by
  cases m with
  | zero => simp [H]
  | succ k =>
    simp only [H]
    rw [← mul_add, add_assoc, show (1 : Ord) + (ω + 1) = ω + 1 by
      rw [← add_assoc, show (1 : Ord) + ω = ω by exact_mod_cast Ordinal.natCast_add_omega0 1]]
    rw [← add_assoc, show ω * ((k + 1 : ℕ) : Ord) + ω = ω * ((k + 2 : ℕ) : Ord) by
      rw [show ((k + 2 : ℕ) : Ord) = ((k + 1 : ℕ) : Ord) + 1 from Nat.cast_succ (k + 1), mul_add_one]]

theorem H_add_mul_omega (m : ℕ) : H m + coreBound * ω = coreBound * (ω * ((m + 1 : ℕ) : Ord)) := by
  cases m with
  | zero => simp [H]
  | succ k =>
    simp only [H]
    rw [← mul_add, add_assoc, show (1 : Ord) + ω = ω by exact_mod_cast Ordinal.natCast_add_omega0 1,
      show ω * ((k + 1 : ℕ) : Ord) + ω = ω * ((k + 2 : ℕ) : Ord) by
        rw [show ((k + 2 : ℕ) : Ord) = ((k + 1 : ℕ) : Ord) + 1 from Nat.cast_succ (k + 1), mul_add_one]]

/-- **Iterated global translation isomorphism at `H m`:** for all `m : ℕ` and `0 < a ≤ b`,
translating by `H m` preserves and reflects both `rows 1` and `rows 2`. -/
theorem shift_H (hR : presents (· ≤ 2) false rows) :
    ∀ (m : ℕ) {a b : Ord}, 0 < a → a ≤ b →
      (rows 1 (H m + a) (H m + b) ↔ rows 1 a b) ∧
      (rows 2 (H m + a) (H m + b) ↔ rows 2 a b)
  | 0, a, b, _, _ => by simp [H]
  | m + 1, a, b, ha, hab => by
    rw [← H_add_H1 m, add_assoc, add_assoc]
    have hpos : 0 < coreBound * (ω + 1) + a :=
      (mul_pos coreBound_pos (omega0_pos.trans (lt_add_one ω))).trans_le le_self_add
    have hle : coreBound * (ω + 1) + a ≤ coreBound * (ω + 1) + b :=
      (add_le_add_iff_left _).2 hab
    have h1 := shift_H hR m hpos hle
    have h2 := shift_coreBound_mul_omega_succ hR ha hab
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ### 3. Exact iterated beyond-core `<₂`-pairs and `<₂`-barriers through `coreBound * ω ^ 2` -/

/-- For every `m : ℕ` and every `y ≥ coreBound * (ω * (m + 1))`,
`rows 1 (coreBound * (ω * (m + 1))) y`. -/
theorem coreBound_mul_omega_mul_nat_rowOne_all (hR : presents (· ≤ 2) false rows) (m : ℕ)
    {y : Ord} (hy : coreBound * (ω * ((m + 1 : ℕ) : Ord)) ≤ y) :
    rows 1 (coreBound * (ω * ((m + 1 : ℕ) : Ord))) y := by
  rw [← H_add_mul_omega m] at hy ⊢
  let b := y - H m
  have hle : H m ≤ y := le_self_add.trans hy
  have hyb : H m + b = y := Ordinal.add_sub_cancel_of_le hle
  have hwb : coreBound * ω ≤ b := by
    rw [← add_le_add_iff_left (H m), hyb]; exact hy
  rw [← hyb]
  exact (shift_H hR m (mul_pos coreBound_pos omega0_pos) hwb).1.2
    (coreBound_mul_omega_rowOne_all hR hwb)

/-- **Iterated exact beyond-core `<₂`-pairs:** for every `m : ℕ`,
`rows 2 (coreBound * (ω * (m + 1))) (coreBound * (ω * (m + 1) + 1))`. -/
theorem coreBound_mul_omega_mul_nat_rowTwo_succ (hR : presents (· ≤ 2) false rows) (m : ℕ) :
    rows 2 (coreBound * (ω * ((m + 1 : ℕ) : Ord)))
      (coreBound * (ω * ((m + 1 : ℕ) : Ord) + 1)) := by
  rw [← H_add_mul_omega m, show coreBound * (ω * ((m + 1 : ℕ) : Ord) + 1) = H (m + 1) from rfl,
    ← H_add_H1 m]
  exact (shift_H hR m (mul_pos coreBound_pos omega0_pos)
    (mul_le_mul_of_nonneg_left le_self_add zero_le)).2.2
    (coreBound_mul_omega_rowTwo_succ hR)

/-- **Unique `<₂`-target at every stage `m ≥ 1`:** for every `m : ℕ` and
`b > coreBound * (ω * (m + 1))`, `rows 2 (coreBound * (ω * (m + 1))) b ↔ b = H (m + 1)`. -/
theorem unique_rowTwo_target_coreBound_mul_omega_mul_nat (hR : presents (· ≤ 2) false rows)
    (m : ℕ) {b : Ord} (hb : coreBound * (ω * ((m + 1 : ℕ) : Ord)) < b) :
    rows 2 (coreBound * (ω * ((m + 1 : ℕ) : Ord))) b ↔ b = H (m + 1) := by
  rw [← H_add_mul_omega m] at hb ⊢
  let d := b - H m
  have hle : H m ≤ b := le_self_add.trans hb.le
  have hbd : H m + d = b := Ordinal.add_sub_cancel_of_le hle
  have hwd : coreBound * ω < d := by
    rw [← add_lt_add_iff_left (H m), hbd]; exact hb
  rw [← hbd, ← H_add_H1 m]
  calc
    rows 2 (H m + coreBound * ω) (H m + d)
      ↔ rows 2 (coreBound * ω) d :=
        (shift_H hR m (mul_pos coreBound_pos omega0_pos) hwd.le).2
    _ ↔ d = coreBound * (ω + 1) := unique_rowTwo_target_coreBound_mul_omega hR hwd
    _ ↔ H m + d = H m + coreBound * (ω + 1) := by
        constructor
        · intro h; rw [h]
        · exact fun h => (add_right_inj (H m)).1 h

/-- **No `<₂`-edge crosses or starts at `H (m + 1)`** for any `m : ℕ`. -/
theorem no_rowTwo_crossing_H (hR : presents (· ≤ 2) false rows) :
    ∀ (m : ℕ) {u y : Ord}, u ≤ H (m + 1) → H (m + 1) < y → ¬ rows 2 u y
  | 0, u, y, hu, hy => by
    rw [H_one] at hu hy
    exact no_rowTwo_crossing_coreBound_mul_omega_succ hR hu hy
  | m + 1, u, y, hu, hy => by
    have hltH : H (m + 1) < H (m + 2) := by
      rw [← H_add_H1 (m + 1)]
      exact lt_add_pos _ (mul_pos coreBound_pos (omega0_pos.trans (lt_add_one ω)))
    rcases le_or_gt u (H (m + 1)) with hle | hgt
    · exact no_rowTwo_crossing_H hR m hle (hltH.trans hy)
    · let a := u - H (m + 1)
      let b := y - H (m + 1)
      have hua : H (m + 1) + a = u := Ordinal.add_sub_cancel_of_le hgt.le
      have hyb : H (m + 1) + b = y := Ordinal.add_sub_cancel_of_le (hltH.le.trans hy.le)
      have hapos : 0 < a := by
        rw [← add_lt_add_iff_left (H (m + 1)), add_zero, hua]; exact hgt
      have ha_le : a ≤ coreBound * (ω + 1) := by
        rw [← add_le_add_iff_left (H (m + 1)), hua, H_add_H1 (m + 1)]; exact hu
      have hb_gt : coreBound * (ω + 1) < b := by
        rw [← add_lt_add_iff_left (H (m + 1)), hyb, H_add_H1 (m + 1)]; exact hy
      intro h2
      rw [← hua, ← hyb] at h2
      exact no_rowTwo_crossing_coreBound_mul_omega_succ hR ha_le hb_gt
        ((shift_H hR (m + 1) hapos (ha_le.trans hb_gt.le)).2.1 h2)

/-- **Unique `<₂`-predecessor of `H (m + 1)`:** for every `m : ℕ` and `x < H (m + 1)`,
`rows 2 x (H (m + 1)) ↔ x = coreBound * (ω * (m + 1))`. -/
theorem unique_rowTwo_pred_H (hR : presents (· ≤ 2) false rows) (m : ℕ)
    {x : Ord} (hx : x < H (m + 1)) :
    rows 2 x (H (m + 1)) ↔ x = coreBound * (ω * ((m + 1 : ℕ) : Ord)) := by
  constructor
  · intro h2
    cases m with
    | zero =>
      rw [H_one] at hx h2
      simpa using (unique_rowTwo_pred_coreBound_mul_omega_succ hR hx).1 h2
    | succ k =>
      have hltH : H (k + 1) < H (k + 2) := by
        rw [← H_add_H1 (k + 1)]
        exact lt_add_pos _ (mul_pos coreBound_pos (omega0_pos.trans (lt_add_one ω)))
      have hgt : H (k + 1) < x := by
        by_contra hle
        exact no_rowTwo_crossing_H hR k (not_lt.1 hle) hltH h2
      let a := x - H (k + 1)
      have hxa : H (k + 1) + a = x := Ordinal.add_sub_cancel_of_le hgt.le
      have hapos : 0 < a := by
        rw [← add_lt_add_iff_left (H (k + 1)), add_zero, hxa]; exact hgt
      have ha_lt : a < coreBound * (ω + 1) := by
        rw [← add_lt_add_iff_left (H (k + 1)), hxa, H_add_H1 (k + 1)]; exact hx
      rw [← hxa, ← H_add_H1 (k + 1)] at h2
      have ha_eq : a = coreBound * ω :=
        (unique_rowTwo_pred_coreBound_mul_omega_succ hR ha_lt).1
          ((shift_H hR (k + 1) hapos ha_lt.le).2.1 h2)
      rw [← hxa, ha_eq, H_add_mul_omega (k + 1)]
  · rintro rfl
    exact coreBound_mul_omega_mul_nat_rowTwo_succ hR m

private theorem H_lt_mul_omega_sq (m : ℕ) : H m < coreBound * ω ^ 2 := by
  cases m with
  | zero =>
    rw [H_zero, sq]
    exact mul_pos coreBound_pos (mul_pos omega0_pos omega0_pos)
  | succ k =>
    simp only [H]
    refine (mul_lt_mul_iff_of_pos_left coreBound_pos).2 ?_
    have h1 : ω * ((k + 1 : ℕ) : Ord) + 1 < ω * ((k + 2 : ℕ) : Ord) := by
      rw [show ((k + 2 : ℕ) : Ord) = ((k + 1 : ℕ) : Ord) + 1 from Nat.cast_succ (k + 1), mul_add_one]
      exact (add_lt_add_iff_left _).2 one_lt_omega0
    have h2 : ω * ((k + 2 : ℕ) : Ord) < ω ^ 2 := by
      rw [sq]
      exact (mul_lt_mul_iff_of_pos_left omega0_pos).2 (natCast_lt_omega0 (k + 2))
    exact h1.trans h2

private theorem exists_H_block_of_lt_mul_omega_sq {x : Ord} (hx : x < coreBound * ω ^ 2) :
    ∃ m : ℕ, H m ≤ x ∧ x < H (m + 1) := by
  have hsq : coreBound * ω ^ 2 = ⨆ n : ℕ, coreBound * (ω * (n : Ord)) := by
    have h1 : (coreBound * ω) * ω = ⨆ n : ℕ, (coreBound * ω) * (n : Ord) := by simp
    simpa [sq, mul_assoc] using h1
  have hex0 : ∃ n : ℕ, x < coreBound * (ω * (n : Ord)) := by
    rw [hsq, Ordinal.lt_iSup_iff] at hx
    exact hx
  have hex : ∃ n : ℕ, x < H n := by
    obtain ⟨n, hn⟩ := hex0
    cases n with
    | zero =>
      simp at hn
    | succ k =>
      refine ⟨k + 1, hn.trans ?_⟩
      simp only [H]
      exact (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one _)
  let n := Nat.find hex
  have hn : x < H n := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h0
    have heq : n = 0 := by omega
    rw [heq, H_zero] at hn
    exact (not_lt.2 zero_le) hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  refine ⟨m, not_lt.1 (Nat.find_min hex (by omega)), by simpa [hm] using hn⟩

/-- **No `<₂`-edge crosses `coreBound * ω ^ 2`:** for every `x < coreBound * ω ^ 2` and every
`y ≥ coreBound * ω ^ 2`, `¬ rows 2 x y`. -/
theorem no_rowTwo_crossing_coreBound_mul_omega_sq (hR : presents (· ≤ 2) false rows)
    {x y : Ord} (hx : x < coreBound * ω ^ 2) (hy : coreBound * ω ^ 2 ≤ y) :
    ¬ rows 2 x y := by
  obtain ⟨m, -, hxm⟩ := exists_H_block_of_lt_mul_omega_sq hx
  exact no_rowTwo_crossing_H hR m hxm.le ((H_lt_mul_omega_sq (m + 1)).trans_le hy)

/-- `coreBound * ω ^ 2` has no proper `<₂`-predecessors in pure `R₂`. -/
theorem not_rowTwo_coreBound_mul_omega_sq (hR : presents (· ≤ 2) false rows)
    {x : Ord} (hx : x < coreBound * ω ^ 2) :
    ¬ rows 2 x (coreBound * ω ^ 2) :=
  no_rowTwo_crossing_coreBound_mul_omega_sq hR hx le_rfl

/-! ### 4. Pure-`R₃` transfer past `coreBound * ω ^ 2` (II-7) -/

/-- **Pure-`R₂` bound past `coreBound * ω ^ 2`:** every `y > 0` with cofinal `<₂`-predecessors
in canonical pure `R₂` satisfies `coreBound * ω ^ 2 < y`. -/
theorem coreBound_mul_omega_sq_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound * ω ^ 2 < y := by
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
  · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 hy0
    exact not_rowTwo_coreBound_mul_omega_sq S2_presents hxlt hx2
  · obtain ⟨m, hmy, hym⟩ := exists_H_block_of_lt_mul_omega_sq hlt
    cases m with
    | zero =>
      rw [H_one] at hym
      exact (coreBound_mul_omega_succ_lt_of_cofinal_rowTwo hy0 hcof).not_gt hym
    | succ k =>
      rcases hmy.eq_or_lt with rfl | hmlt
      · have hcw_lt : coreBound * (ω * ((k + 1 : ℕ) : Ord)) < H (k + 1) := by
          simp only [H]
          exact (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (lt_add_one _)
        obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (coreBound * (ω * ((k + 1 : ℕ) : Ord))) hcw_lt
        have heq := (unique_rowTwo_pred_H S2_presents k hxlt).1 hx2
        exact hxgt.ne' heq
      · let b := y - H (k + 1)
        have hyb : H (k + 1) + b = y := Ordinal.add_sub_cancel_of_le hmlt.le
        have hb0 : 0 < b := by
          rw [← add_lt_add_iff_left (H (k + 1)), add_zero, hyb]; exact hmlt
        have hb_lt : b < coreBound * (ω + 1) := by
          rw [← add_lt_add_iff_left (H (k + 1)), hyb, H_add_H1 (k + 1)]; exact hym
        have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
          intro q hqb
          have hqlt : H (k + 1) + q < y := by
            rw [← hyb]; exact (add_lt_add_iff_left _).2 hqb
          obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (H (k + 1) + q) hqlt
          let a := x - H (k + 1)
          have hxa : H (k + 1) + a = x :=
            Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
          have hqa : q < a := by
            rw [← add_lt_add_iff_left (H (k + 1)), hxa]; exact hxgt
          have hab : a < b := by
            rw [← add_lt_add_iff_left (H (k + 1)), hxa, hyb]; exact hxlt
          have hapos : 0 < a := lt_of_le_of_lt zero_le hqa
          rw [← hxa, ← hyb] at hx2
          exact ⟨a, hqa, hab, (shift_H S2_presents (k + 1) hapos hab.le).2.1 hx2⟩
        exact (coreBound_mul_omega_succ_lt_of_cofinal_rowTwo hb0 hbcof).not_gt hb_lt

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * ω ^ 2` (II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * ω ^ 2 < a`. -/
theorem coreBound_mul_omega_sq_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * ω ^ 2 < a := by
  have hge : Order.succ (coreBound * ω ^ 2) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt
      ((coreBound_mul_omega_sq_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact Order.succ_le_iff.1 hge

/-- No `<₃`-target lies at or below `Order.succ (coreBound * ω ^ 2)`. -/
theorem rowTargets3_above_coreBound_mul_omega_sq {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (coreBound * ω ^ 2)) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_mul_omega_sq_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * ω ^ 2)` (II-7):**
in every pure-`R₃` presentation `R`, rows `0, 1, 2` agree with canonical pure `R₂` at every
target `b ≤ Order.succ (coreBound * ω ^ 2)`. -/
theorem agreement_through_coreBound_mul_omega_sq {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (coreBound * ω ^ 2) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound_mul_omega_sq hR)

/-- **Iterated exact beyond-core `<₂`-pairs in pure `R₃` (II-7):**
in every pure-`R₃` presentation `R` and for every `m : ℕ`,
`R 2 (coreBound * (ω * (m + 1))) (coreBound * (ω * (m + 1) + 1))` holds. -/
theorem coreBound_mul_omega_mul_nat_rowTwo_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R)
    (m : ℕ) :
    R 2 (coreBound * (ω * ((m + 1 : ℕ) : Ord)))
      (coreBound * (ω * ((m + 1 : ℕ) : Ord) + 1)) :=
  (agreement_through_coreBound_mul_omega_sq hR _
    ((H_lt_mul_omega_sq (m + 1)).le.trans (Order.le_succ _)) 2 le_rfl _).2
    (coreBound_mul_omega_mul_nat_rowTwo_succ S2_presents m)

end LogicUnity.CrossRepo.RnBeyondCoreOmegaSq

#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.unique_rowTwo_target_coreBound_mul_omega
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.not_rowOne_from_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.no_rowTwo_crossing_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.rowOne_const_above_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.shift_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.shift_H
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.coreBound_mul_omega_mul_nat_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.coreBound_mul_omega_mul_nat_rowTwo_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.unique_rowTwo_target_coreBound_mul_omega_mul_nat
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.no_rowTwo_crossing_H
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.unique_rowTwo_pred_H
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.no_rowTwo_crossing_coreBound_mul_omega_sq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.not_rowTwo_coreBound_mul_omega_sq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.coreBound_mul_omega_sq_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.coreBound_mul_omega_sq_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.agreement_through_coreBound_mul_omega_sq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaSq.coreBound_mul_omega_mul_nat_rowTwo_in_R3
