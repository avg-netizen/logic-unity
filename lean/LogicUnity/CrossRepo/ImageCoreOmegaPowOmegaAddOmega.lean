import LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
import R1Calculator.Correctness

/-! # `ImageCore` (`I`-Side) — Complete `ω^ω` & `ω^ω + ω` Classification, First Shared-Head Roof (`ω^ω + ω + 3`), and Unconditional ZFC `Covers (ω^ω + ω + 4) S_I`

Addresses `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses), resolving the open
`ω^ω + ω` frontier left by `2026-12-18-0938-imagecore-omega-pow-omega-covers.md`:

1. **No shared target below `ω^ω` (`no_shared_target_below_omega_pow_omega`)**:
   Every nontrivial `Fact zs l` starting strictly below `ω^ω` satisfies `zs.getLast < zs[0] + ω`,
   so no two distinct heads below `ω^ω` can ever share a target (or even overlap).

2. **Exact `ω^ω + ω` exclusion & first limit-offset `Fact` (`[ω^ω, ω^ω + ω, ω^ω + ω + 1]`)**:
   - `not_fact_omega_pow_omega_last_eq_add_omega`: no nontrivial `Fact` has `zs[0] = ω^ω` and
     `zs.getLast = ω^ω + ω`.
   - `fact_omega_pow_omega_add_omega_valid` / `fact_omega_pow_omega_add_omega_triple`:
     `Fact [ω^ω, ω^ω + ω, ω^ω + ω + 1] 1` (and every `r + 2`-length strictly increasing list with
     head `ω^ω`, pin `ω^ω + ω`, last `ω^ω + ω + 1`) holds unconditionally in ZFC.

3. **The `+2` gap and the exact first shared-head roof `ω^ω + ω + 3`**:
   - `not_fact_omega_pow_omega_last_add_omega_add_two` and `not_fact_add_omega_last_add_omega_add_two`:
     neither `ω^ω` nor `ω^ω + ω` has any nontrivial `Fact` ending at `ω^ω + ω + 2`.
   - `fact_omega_pow_omega_add_omega_three_triple` and `fact_add_omega_three_triple`:
     BOTH `Fact [ω^ω, ω^ω + ω + 2, ω^ω + ω + 3] 1` and
     `Fact [ω^ω + ω, ω^ω + ω + 2, ω^ω + ω + 3] 1` hold unconditionally in ZFC.
   - `first_shared_head_roof`: `ω^ω + ω + 3` is the exact least ordinal `c` in `Ordinal.{0}`
     realizing two nontrivial `Fact`s with distinct heads `u < v` and common last element `c`.

4. **Complete classification of ALL nontrivial `Fact`s starting at `ω^ω` or `ω^ω + ω`, and
   `NoCrossing (ω^ω + ω + 4)`**:
   - `fact_omega_pow_omega_complete_classify`, `fact_add_omega_complete_classify`,
   - `noCrossing_omega_pow_omega_add_omega_four`.

5. **Stage-1 invariance pushed strictly past `ω^ω` to `ω^ω + ω + 4`**:
   - `omega_pow_omega_add_three_le_copy_zero`, `omega_pow_omega_add_three_lt_stageOneI`,
   - `covers_omega_pow_omega_add_four_stageOneI`,
   - `next_eq_stageOneI_of_le_omega_pow_omega_add_four`,
   - `exists_omega_pow_omega_add_four_le_failing_threshold`.

6. **`R1Calculator` kernel checks (`by decide`)** at `ω^ω` and `ω^ω + ω`.
-/

namespace LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

private noncomputable abbrev A : O := (ω : O) ^ (ω : O)
private noncomputable abbrev B : O := A + ω

/-! ### 1. Basic ordinal helpers and no-shared-target law below `ω^ω` -/

section Helpers

private lemma add_nat_pos_lt (a : O) {n : ℕ} (hn : 0 < n) : a < a + (n : O) := by
  have hpos : (0 : O) < (n : O) := by simpa using (Nat.cast_lt (α := O).mpr hn)
  simpa using (add_lt_add_right hpos a)

private lemma pairwise_triple_lt {x y z : O} (h1 : x < y) (h2 : y < z) :
    ([x, y, z] : List O).Pairwise (· < ·) := by
  simp [h1, h2, h1.trans h2]

private lemma no_isSuccLimit_between_omega_add (x : O) {y : O}
    (h1 : x < y) (h2 : y < x + ω) : ¬ Order.IsSuccLimit y := by
  intro hlim
  have hsub_lt : y - x < ω := by
    have hadd := Ordinal.add_sub_cancel_of_le h1.le
    rw [← hadd] at h2
    exact (add_lt_add_iff_left x).mp h2
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub_lt
  cases k with
  | zero =>
    have hyx : y = x := by
      have hadd := Ordinal.add_sub_cancel_of_le h1.le
      rw [hk, Nat.cast_zero, add_zero] at hadd
      exact hadd.symm
    exact lt_irrefl x (hyx ▸ h1)
  | succ m =>
    have hy : y = Order.succ (x + (m : O)) := by
      rw [← Ordinal.add_sub_cancel_of_le h1.le, hk, Nat.cast_succ, ← add_assoc,
        ← Order.succ_eq_add_one]
    exact hlim.2 (x + (m : O)) (by rw [hy]; exact Order.covBy_succ _)

private lemma add_omega_le_of_lt_isSuccLimit {x y : O} (hxy : x < y) (hy : Order.IsSuccLimit y) :
    x + ω ≤ y := by
  by_contra hlt
  exact no_isSuccLimit_between_omega_add x hxy (not_le.mp hlt) hy

private lemma isSuccLimit_B : Order.IsSuccLimit B :=
  Ordinal.isSuccLimit_add A Ordinal.isSuccLimit_omega0

private lemma lt_omega_pow_omega_iff {x : O} :
    x < A ↔ ∃ n : ℕ, 1 ≤ n ∧ x < (ω : O) ^ (n : O) := by
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ :=
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).lt_iff_exists_lt
        Ordinal.isSuccLimit_omega0).mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
    refine ⟨n + 1, by omega, hxb.trans ?_⟩
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr (by omega))
  · rintro ⟨n, _, hn⟩
    exact hn.trans
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n))

private lemma omega_pow_add_nat_lt_A (n k : ℕ) : (ω : O) ^ (n : O) + (k : O) < A := by
  have h1 : (ω : O) ^ (n : O) < A :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n)
  have h2 : (k : O) < A :=
    (Ordinal.natCast_lt_omega0 k).trans
      (by simpa [Ordinal.opow_one] using
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0)
  exact Ordinal.isPrincipal_add_omega0_opow (ω : O) h1 h2

/-- Every nontrivial `Fact zs l` starting strictly below `ω^ω` satisfies `zs.getLast < zs[0] + ω`. -/
theorem nontrivial_fact_lt_omega_pow_omega_lt_add_omega
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < A) :
    zs.getLast (by intro h; simp [h] at hlen) < zs[0]'(by omega) + ω := by
  obtain ⟨n, hn, hlt⟩ := lt_omega_pow_omega_iff.mp h0
  have hle := nontrivial_fact_lt_omega_pow_bound hn hf hlen hlt
  exact hle.trans_lt (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * (n - 1))) _)

/-- **No shared target (or overlap) below `ω^ω`:** if two nontrivial `Fact`s have heads
`zs₁[0] < zs₂[0] < ω^ω`, then `zs₁.getLast < zs₂[0]` (hence `zs₁.getLast ≠ zs₂.getLast`). -/
theorem no_shared_target_below_omega_pow_omega
    {zs₁ zs₂ : List O} {l₁ l₂ : ℕ}
    (hf₁ : SubtleOmega.Fact zs₁ l₁) (hlen₁ : l₁ + 2 ≤ zs₁.length)
    (hf₂ : SubtleOmega.Fact zs₂ l₂) (hlen₂ : l₂ + 2 ≤ zs₂.length)
    (h12 : zs₁[0]'(by omega) < zs₂[0]'(by omega))
    (h2A : zs₂[0]'(by omega) < A) :
    zs₁.getLast (by intro h; simp [h] at hlen₁) < zs₂[0]'(by omega) := by
  have h1A : zs₁[0]'(by omega) < A := h12.trans h2A
  have hlt1 := nontrivial_fact_lt_omega_pow_omega_lt_add_omega hf₁ hlen₁ h1A
  have hlim2 := fact_head_isSuccLimit_of_nontrivial hf₂ hlen₂
  exact hlt1.trans_le (add_omega_le_of_lt_isSuccLimit h12 hlim2)

end Helpers

/-! ### 2. Impossibility at `ω^ω + ω` and the first limit-offset `Fact` `[ω^ω, ω^ω + ω, ω^ω + ω + 1]` -/

section AddOmegaOne

/-- **No nontrivial `Fact` starting at `ω^ω` ends at `ω^ω + ω`.** -/
theorem not_fact_omega_pow_omega_last_eq_add_omega
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A) :
    zs.getLast (by intro h; simp [h] at hlen) ≠ B := by
  intro hlast
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have ha_lt_zl : A < zs[l]'(by omega) := by
    rw [← h0]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hzl_lt_B : zs[l]'(by omega) < B := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  have hsub_lt : zs[l]'(by omega) - A < ω := by
    have hadd := Ordinal.add_sub_cancel_of_le ha_lt_zl.le
    rw [← hadd] at hzl_lt_B
    exact (add_lt_add_iff_left A).mp hzl_lt_B
  obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp hsub_lt
  have hzl_eq : zs[l]'(by omega) = A + (d : O) := by
    rw [← hd, Ordinal.add_sub_cancel_of_le ha_lt_zl.le]
  have htr := fact_omega_pow_omega_triple_odd d
  have htr_lt : ([A, A + ((2 * d + 1 : ℕ) : O), A + ((2 * d + 2 : ℕ) : O)] : List O).getLast
      (by simp) < zs.getLast hne := by
    rw [hlast]
    simp only [List.getLast_cons_cons, List.getLast_singleton]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * d + 2)) A
  have hpin_gt := lt_pin_of_noCrossing_fact noCrossing_omega_pow_omega hf hlen h0 htr (by simp) rfl htr_lt
  simp only [List.getLast_cons_cons, List.getLast_singleton] at hpin_gt
  rw [hzl_eq] at hpin_gt
  have hnat : 2 * d + 2 < d := Nat.cast_lt.mp ((add_lt_add_iff_left A).mp hpin_gt)
  omega

/-- Every nontrivial `Fact zs l` with `zs[0] = ω^ω` and `zs.getLast = ω^ω + ω + 1` has
`zs.length = l + 2` and `zs[l] = ω^ω + ω`. -/
theorem fact_omega_pow_omega_last_add_omega_add_one_classify
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A)
    (hlast : zs.getLast (by intro h; simp [h] at hlen) = B + 1) :
    zs.length = l + 2 ∧ zs[l]'(by omega) = B := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hzl_lt : zs[l]'(by omega) < B + 1 := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  have hB_le : B ≤ zs[l]'(by omega) := by
    by_contra hlt
    have hzl_lt_B : zs[l]'(by omega) < B := not_le.mp hlt
    have ha_lt_zl : A < zs[l]'(by omega) := by
      rw [← h0]
      exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
    have hsub_lt : zs[l]'(by omega) - A < ω := by
      have hadd := Ordinal.add_sub_cancel_of_le ha_lt_zl.le
      rw [← hadd] at hzl_lt_B
      exact (add_lt_add_iff_left A).mp hzl_lt_B
    obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp hsub_lt
    have hzl_eq : zs[l]'(by omega) = A + (d : O) := by
      rw [← hd, Ordinal.add_sub_cancel_of_le ha_lt_zl.le]
    have htr := fact_omega_pow_omega_triple_odd d
    have htr_lt : ([A, A + ((2 * d + 1 : ℕ) : O), A + ((2 * d + 2 : ℕ) : O)] : List O).getLast
        (by simp) < zs.getLast hne := by
      rw [hlast]
      simp only [List.getLast_cons_cons, List.getLast_singleton]
      exact (add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * d + 2)) A).trans
        (lt_add_of_pos_right B zero_lt_one)
    have hpin_gt := lt_pin_of_noCrossing_fact noCrossing_omega_pow_omega hf hlen h0 htr (by simp) rfl htr_lt
    simp only [List.getLast_cons_cons, List.getLast_singleton] at hpin_gt
    rw [hzl_eq] at hpin_gt
    have hnat : 2 * d + 2 < d := Nat.cast_lt.mp ((add_lt_add_iff_left A).mp hpin_gt)
    omega
  have hzl_eq : zs[l]'(by omega) = B := by
    have hle : zs[l]'(by omega) ≤ B := by
      rw [← Order.succ_eq_add_one] at hzl_lt
      exact Order.le_of_lt_succ hzl_lt
    exact le_antisymm hle hB_le
  refine ⟨?_, hzl_eq⟩
  by_contra hlen_ne
  have hgt : l + 2 < zs.length := by omega
  have hlt1 : B < zs[l + 1]'(by omega) := by
    rw [← hzl_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (l + 1) (by omega) (by omega) (by omega)
  have hlt2 : zs[l + 1]'(by omega) < B + 1 := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 (l + 1) (zs.length - 1) (by omega) (by omega) (by omega)
  rw [← Order.succ_eq_add_one B] at hlt2
  exact not_lt_of_ge (Order.succ_le_of_lt hlt1) hlt2

private lemma finset_bound_lt_A (F : Finset O) :
    ∃ M : ℕ, ∀ x ∈ F, x < A → x < (ω : O) ^ (M : O) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases ha : a < A
    · obtain ⟨n, _, hn⟩ := lt_omega_pow_omega_iff.mp ha
      refine ⟨max M n, fun x hx hxA => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hn.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr (le_max_right M n)))
      · exact (hM x hxs hxA).trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr (le_max_left M n)))
    · refine ⟨M, fun x hx hxA => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd hxA ha
      · exact hM x hxs hxA

private lemma finset_bound_A_to_B (F : Finset O) :
    ∃ K : ℕ, ∀ x ∈ F, A ≤ x → x < B → x < A + (K : O) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases ha : A ≤ a ∧ a < B
    · have hsub_lt : a - A < ω := by
        have hadd := Ordinal.add_sub_cancel_of_le ha.1
        have hlt := ha.2
        rw [← hadd] at hlt
        exact (add_lt_add_iff_left A).mp hlt
      obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp hsub_lt
      refine ⟨max K (d + 1), fun x hx hxA hxB => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rw [← Ordinal.add_sub_cancel_of_le ha.1, hd]
        exact add_lt_add_right (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right K (d + 1)))) A
      · exact (hK x hxs hxA hxB).trans_le (add_le_add_right (Nat.cast_le.mpr (le_max_left K (d + 1))) A)
    · refine ⟨K, fun x hx hxA hxB => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd ⟨hxA, hxB⟩ ha
      · exact hK x hxs hxA hxB

/-- **First limit-offset `Fact` at `ω^ω`:** for every `r > 0` and strictly increasing `ys`
of length `r + 2` with `ys[0] = ω^ω`, `ys[r] = ω^ω + ω`, `ys.getLast = ω^ω + ω + 1`,
`SubtleOmega.Fact ys r` holds unconditionally in ZFC. -/
theorem fact_omega_pow_omega_add_omega_valid {r : ℕ} {ys : List O}
    (hpw : ys.Pairwise (· < ·)) (hr : 0 < r) (hlen : ys.length = r + 2)
    (h0 : ys[0]'(by omega) = A)
    (hpin : ys[r]'(by omega) = B)
    (hlast : ys.getLast (by intro h; simp [h] at hlen) = B + 1) :
    SubtleOmega.Fact ys r := by
  classical
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let c : O := B + 1
  have hc : ys.getLast? = some c := by
    rw [List.getLast?_eq_some_getLast hne, hlast]
  refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨M, hM⟩ := finset_bound_lt_A F
    obtain ⟨K, hK⟩ := finset_bound_A_to_B F
    let N : ℕ := max (max M 1) (K + 1)
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right M 1) (le_max_left _ _)
    have hM_le_N : M ≤ N := le_trans (le_max_left M 1) (le_max_left _ _)
    have hK_lt_N : K < N := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_right _ _)
    let wN : O := (ω : O) ^ (N : O)
    let h : O → O := fun x =>
      if x < A then x
      else if x < B then wN + (x - A)
      else A
    have hAB_lt : ∀ x ∈ F, A ≤ x → x < B → wN + (x - A) < A := by
      intro x hx hxA hxB
      have hltK := hK x hx hxA hxB
      have hsub : x - A < (K : O) := by
        have hadd := Ordinal.add_sub_cancel_of_le hxA
        rw [← hadd] at hltK
        exact (add_lt_add_iff_left A).mp hltK
      exact (add_lt_add_right hsub wN).trans (omega_pow_add_nat_lt_A N K)
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      by_cases hxA : x < A
      · by_cases hyA : y < A
        · simp [h, hxA, hyA, hxy]
        · by_cases hyB : y < B
          · simp only [h, hxA, hyA, hyB, ↓reduceIte]
            have hxM := hM x hx hxA
            have hxN : x < wN :=
              hxM.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr hM_le_N))
            exact hxN.trans_le le_self_add
          · simp only [h, if_pos hxA, if_neg hyA, if_neg hyB]; exact hxA
      · have hyA : ¬ y < A := fun hlt => hxA (hxy.trans hlt)
        by_cases hxB : x < B
        · by_cases hyB : y < B
          · simp only [h, hxA, hyA, hxB, hyB, ↓reduceIte]
            have hsub : x - A < y - A := by
              have h1 := Ordinal.add_sub_cancel_of_le (not_lt.mp hxA)
              have h2 := Ordinal.add_sub_cancel_of_le (not_lt.mp hyA)
              rw [← h1, ← h2] at hxy
              exact (add_lt_add_iff_left A).mp hxy
            exact add_lt_add_right hsub wN
          · simp only [h, hxA, hyA, hxB, hyB, ↓reduceIte]
            exact hAB_lt x hx (not_lt.mp hxA) hxB
        · have hB_le_x : B ≤ x := not_lt.mp hxB
          have hy_lt : y < B + 1 := hlow y hy
          rw [← Order.succ_eq_add_one] at hy_lt
          exact absurd (hB_le_x.trans_lt hxy) (not_lt_of_ge (Order.le_of_lt_succ hy_lt))
    have hlt_c : ∀ y ∈ F, h y < c := by
      intro y hy
      have hAc : A < c :=
        (lt_add_of_pos_right A Ordinal.omega0_pos).trans
          (lt_add_of_pos_right B zero_lt_one)
      by_cases hyA : y < A
      · simp only [h, hyA, ↓reduceIte]; exact hyA.trans hAc
      · by_cases hyB : y < B
        · simp only [h, hyA, hyB, ↓reduceIte]
          exact (hAB_lt y hy (not_lt.mp hyA) hyB).trans hAc
        · simp only [h, hyA, hyB, ↓reduceIte]; exact hAc
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hxall
      have hxA : x < A := by
        rw [← h0]
        exact hxall (ys[0]'(by omega)) (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp [hlen], by simp⟩)
      simp [h, hxA]
    · intro i u v hu hv hvF
      have hlen_dl : ys.dropLast.length = r + 1 := by simp [hlen]
      have hvi := (List.getElem?_eq_some_iff.mp hv).1
      rw [hlen_dl] at hvi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0] at hu
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin] at hv
      cases hu; cases hv
      simp [h, not_lt_of_ge (le_of_lt (lt_add_of_pos_right A Ordinal.omega0_pos))]
    · intro ts m hts hsub
      have htf := hts.1
      have htsh := fact_shape htf
      by_cases htlen : ts.length = m + 1
      · refine ⟨fact_of_len_eq_succ
          (List.pairwise_map.mpr (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy))
          htsh.2.1 (by simp [htlen]), ?_⟩
        intro d hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
        exact hlt_c y (hsub y hy)
      · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
        have htne : ts ≠ [] := by intro he; simp [he] at htlen2
        rcases lt_trichotomy (ts[0]'(by omega)) A with ht0_lt | ht0_eq | ht0_gt
        · have hall : ∀ z ∈ ts, z < A := noCrossing_omega_pow_omega ts m htf htlen2 ht0_lt
          have hmap : ts.map h = ts := by
            conv_rhs => rw [← List.map_id ts]
            exact List.map_congr_left fun z hz => by simp [h, hall z hz]
          rw [hmap]
          exact hts
        · have hlast_lt_c : ts.getLast htne < B + 1 :=
            hts.2 _ (List.getLast?_eq_some_getLast htne)
          have hlast_le_B : ts.getLast htne ≤ B := by
            rw [← Order.succ_eq_add_one] at hlast_lt_c
            exact Order.le_of_lt_succ hlast_lt_c
          have hlast_lt_B : ts.getLast htne < B :=
            lt_of_le_of_ne hlast_le_B (not_fact_omega_pow_omega_last_eq_add_omega htf htlen2 ht0_eq)
          obtain ⟨j, hts_len, hts_pin, hts_last⟩ :=
            fact_omega_pow_omega_lt_add_omega_classify htf htlen2 ht0_eq hlast_lt_B
          have hj_lt_K : j < K := by
            have hmem : ts.getLast htne ∈ F := hsub _ (List.getLast_mem htne)
            have hge : A ≤ ts.getLast htne := by rw [hts_last]; exact le_self_add
            have hlt := hK _ hmem hge hlast_lt_B
            rw [hts_last] at hlt
            have hnat : 2 * j + 2 < K := Nat.cast_lt.mp ((add_lt_add_iff_left A).mp hlt)
            omega
          have hmap_val : ∀ y ∈ ts, h y = wN + (y - A) := by
            intro y hy
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
            have hy_ge : A ≤ ts[idx] := by
              rw [← ht0_eq]
              rcases Nat.eq_zero_or_pos idx with rfl | hpos
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp htsh.1 0 idx (by omega) hidx hpos).le
            have hy_le_last : ts[idx] ≤ ts.getLast htne := by
              rw [List.getLast_eq_getElem htne]
              rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
              · simp [heq]
              · exact (List.pairwise_iff_getElem.mp htsh.1 idx (ts.length - 1) hidx (by omega) hlt).le
            have hy_lt_B : ts[idx] < B := hy_le_last.trans_lt hlast_lt_B
            simp only [h, if_neg (not_lt_of_ge hy_ge), if_pos hy_lt_B]
          have hpw_img : (ts.map h).Pairwise (· < ·) :=
            List.pairwise_map.mpr
              (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
          have h0_img : (ts.map h)[0]'(by simp; omega) = wN := by
            rw [List.getElem_map, hmap_val _ (List.getElem_mem _), ht0_eq, Ordinal.sub_self, add_zero]
          have hpin_img : (ts.map h)[m]'(by simp; omega) = wN + ((2 * j + 1 : ℕ) : O) := by
            rw [List.getElem_map, hmap_val _ (List.getElem_mem _), hts_pin, Ordinal.add_sub_cancel]
          have hlast_img : (ts.map h).getLast (by simp [htne]) = wN + ((2 * j + 2 : ℕ) : O) := by
            rw [List.getLast_map, hmap_val _ (List.getLast_mem htne), hts_last, Ordinal.add_sub_cancel]
          refine ⟨fact_omega_pow_valid (lt_trans hj_lt_K hK_lt_N) hpw_img htsh.2.1
            (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
          intro d hd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
          exact hlt_c y (hsub y hy)
        · have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
          have hts0_lt : ts[0]'(by omega) < B := by
            have hlast_lt_c : ts.getLast htne < B + 1 :=
              hts.2 _ (List.getLast?_eq_some_getLast htne)
            have hlast_le_B : ts.getLast htne ≤ B := by
              rw [← Order.succ_eq_add_one] at hlast_lt_c
              exact Order.le_of_lt_succ hlast_lt_c
            have h0_lt_last : ts[0]'(by omega) < ts.getLast htne := by
              rw [List.getLast_eq_getElem htne]
              exact List.pairwise_iff_getElem.mp htsh.1 0 (ts.length - 1) (by omega) (by omega) (by omega)
            exact h0_lt_last.trans_le hlast_le_B
          exact absurd hlim (no_isSuccLimit_between_omega_add A ht0_gt hts0_lt)
  · intro _ _; omega
  · rintro ⟨_, _⟩; omega

/-- **First limit-offset triple at `ω^ω`:** `Fact [ω^ω, ω^ω + ω, ω^ω + ω + 1] 1`. -/
theorem fact_omega_pow_omega_add_omega_triple :
    SubtleOmega.Fact [A, B, B + 1] 1 := by
  have h1 : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have h2 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
  exact fact_omega_pow_omega_add_omega_valid (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl

end AddOmegaOne

/-! ### 3. The `+2` gap and the first shared-head roof `ω^ω + ω + 3` -/

section SharedHeadRoof

/-- No nontrivial `Fact` starting at `ω^ω` ends at `ω^ω + ω + 2`. -/
theorem not_fact_omega_pow_omega_last_add_omega_add_two
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A) :
    zs.getLast (by intro h; simp [h] at hlen) ≠ B + 2 := by
  intro hlast
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have htr := fact_omega_pow_omega_add_omega_triple
  have htr_lt : ([A, B, B + 1] : List O).getLast (by simp) < zs.getLast hne := by
    rw [hlast]
    simp only [List.getLast_cons_cons, List.getLast_singleton]
    exact add_lt_add_right (by norm_num : (1 : O) < 2) B
  have hpin_gt := lt_pin_of_noCrossing_fact noCrossing_omega_pow_omega hf hlen h0 htr (by simp) rfl htr_lt
  simp only [List.getLast_cons_cons, List.getLast_singleton] at hpin_gt
  have hpin_lt : zs[l]'(by omega) < B + 2 := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  have hsucc : B + 2 = Order.succ (B + 1) := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
  rw [hsucc] at hpin_lt
  exact not_lt_of_ge (Order.le_of_lt_succ hpin_lt) hpin_gt

/-- No nontrivial `Fact` starting at `ω^ω + ω` ends at `ω^ω + ω + 2`. -/
theorem not_fact_add_omega_last_add_omega_add_two
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = B) :
    zs.getLast (by intro h; simp [h] at hlen) ≠ B + 2 := by
  classical
  intro hlast
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hzl_eq : zs[l]'(by omega) = B + 1 := by
    have h1 : B < zs[l]'(by omega) := by
      rw [← h0]
      exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
    have h2 : zs[l]'(by omega) < B + 2 := by
      rw [← hlast, List.getLast_eq_getElem hne]
      exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
    have hge : B + 1 ≤ zs[l]'(by omega) := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h1
    have hle : zs[l]'(by omega) ≤ B + 1 := by
      rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at h2
      exact Order.le_of_lt_succ h2
    exact le_antisymm hle hge
  have hc : zs.getLast? = some (B + 2) := by
    rw [List.getLast?_eq_some_getLast hne, hlast]
  have hrefl := (fact_unfold hc hf).1.2.1
  let F : Finset O := {A, B, B + 1}
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
  have h12 : B + 1 < B + 2 := add_lt_add_right (by norm_num : (1 : O) < 2) B
  have hlow : ∀ y ∈ F, y < B + 2 := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hAB.trans (hB1.trans h12)
    · exact hB1.trans h12
    · exact h12
  obtain ⟨h, hmono, hfix, hpin, hpres⟩ := hrefl F hlow
  have hA_fix : h A = A := by
    apply hfix A (by simp [F])
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [h0]; exact hAB
    · exact hAB.trans (by
        rw [← h0]
        exact List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
  have hdrop0 : zs.dropLast[0]? = some B := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
  have hdropl : zs.dropLast[0 + l]? = some (B + 1) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hzl_eq]
  have hB1_map : h (B + 1) = B := hpin 0 B (B + 1) hdrop0 hdropl (by simp [F])
  have htr_below : BelowR SubtleOmega.Fact (B + 2) [A, B, B + 1] 1 :=
    ⟨fact_omega_pow_omega_add_omega_triple, fun d hd => by simp at hd; rw [← hd]; exact h12⟩
  have htr_img : SubtleOmega.Fact ([A, B, B + 1].map h) 1 :=
    (hpres [A, B, B + 1] 1 htr_below (by intro y hy; simp [F] at hy ⊢; exact hy)).1
  have h0_img : ([A, B, B + 1].map h)[0]'(by simp) = A := by simp [hA_fix]
  have hlast_img : ([A, B, B + 1].map h).getLast (by simp) = B := by simp [hB1_map]
  exact not_fact_omega_pow_omega_last_eq_add_omega htr_img (by simp) h0_img hlast_img

/-- **Shared-head `Fact` from `ω^ω` to `ω^ω + ω + 3`:** for every `r > 0` and strictly increasing
`ys` of length `r + 2` with `ys[0] = ω^ω`, `ys[r] = ω^ω + ω + 2`, `ys.getLast = ω^ω + ω + 3`,
`SubtleOmega.Fact ys r` holds unconditionally in ZFC. -/
theorem fact_omega_pow_omega_add_omega_three_valid {r : ℕ} {ys : List O}
    (hpw : ys.Pairwise (· < ·)) (hr : 0 < r) (hlen : ys.length = r + 2)
    (h0 : ys[0]'(by omega) = A)
    (hpin : ys[r]'(by omega) = B + 2)
    (hlast : ys.getLast (by intro h; simp [h] at hlen) = B + 3) :
    SubtleOmega.Fact ys r := by
  classical
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let c : O := B + 3
  have hc : ys.getLast? = some c := by
    rw [List.getLast?_eq_some_getLast hne, hlast]
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
  have h12 : B + 1 < B + 2 := add_lt_add_right (by norm_num : (1 : O) < 2) B
  have h23 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨M, hM⟩ := finset_bound_lt_A F
    obtain ⟨K, hK⟩ := finset_bound_A_to_B F
    let N : ℕ := max (max M 1) (K + 2)
    have hM_le_N : M ≤ N := le_trans (le_max_left M 1) (le_max_left _ _)
    have hK_lt_N : K < N := lt_of_lt_of_le (by omega) (le_max_right _ _)
    let wN : O := (ω : O) ^ (N : O)
    let h : O → O := fun x =>
      if x < A then x
      else if x < B then wN + (x - A)
      else if x = B then wN + ((2 * K + 1 : ℕ) : O)
      else if x = B + 1 then wN + ((2 * K + 2 : ℕ) : O)
      else A
    have hsub_lt_2K : ∀ x ∈ F, A ≤ x → x < B → x - A < ((2 * K + 1 : ℕ) : O) := by
      intro x hx hxA hxB
      have hltK := hK x hx hxA hxB
      have hsub : x - A < (K : O) := by
        have hadd := Ordinal.add_sub_cancel_of_le hxA
        rw [← hadd] at hltK
        exact (add_lt_add_iff_left A).mp hltK
      exact hsub.trans (Nat.cast_lt.mpr (by omega))
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      by_cases hxA : x < A
      · by_cases hyA : y < A
        · simp [h, hxA, hyA, hxy]
        · have hxN : x < wN :=
            (hM x hx hxA).trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr hM_le_N))
          by_cases hyB : y < B
          · simp only [h, if_pos hxA, if_neg hyA, if_pos hyB]
            exact hxN.trans_le le_self_add
          · by_cases hyEqB : y = B
            · simp only [h, if_pos hxA, if_neg hyA, if_neg hyB, if_pos hyEqB]
              exact hxN.trans (add_nat_pos_lt wN (by omega))
            · by_cases hyEqB1 : y = B + 1
              · simp only [h, if_pos hxA, if_neg hyA, if_neg hyB, if_neg hyEqB, if_pos hyEqB1]
                exact hxN.trans (add_nat_pos_lt wN (by omega))
              · simp only [h, if_pos hxA, if_neg hyA, if_neg hyB, if_neg hyEqB, if_neg hyEqB1]
                exact hxA
      · have hyA : ¬ y < A := fun hlt => hxA (hxy.trans hlt)
        by_cases hxB : x < B
        · by_cases hyB : y < B
          · simp only [h, if_neg hxA, if_neg hyA, if_pos hxB, if_pos hyB]
            have hsub : x - A < y - A := by
              have h1 := Ordinal.add_sub_cancel_of_le (not_lt.mp hxA)
              have h2 := Ordinal.add_sub_cancel_of_le (not_lt.mp hyA)
              rw [← h1, ← h2] at hxy
              exact (add_lt_add_iff_left A).mp hxy
            exact add_lt_add_right hsub wN
          · have hlt2K := hsub_lt_2K x hx (not_lt.mp hxA) hxB
            by_cases hyEqB : y = B
            · simp only [h, if_neg hxA, if_neg hyA, if_pos hxB, if_neg hyB, if_pos hyEqB]
              exact add_lt_add_right hlt2K wN
            · by_cases hyEqB1 : y = B + 1
              · simp only [h, if_neg hxA, if_neg hyA, if_pos hxB, if_neg hyB, if_neg hyEqB, if_pos hyEqB1]
                exact add_lt_add_right (hlt2K.trans (Nat.cast_lt.mpr (by omega))) wN
              · simp only [h, if_neg hxA, if_neg hyA, if_pos hxB, if_neg hyB, if_neg hyEqB, if_neg hyEqB1]
                exact (add_lt_add_right hlt2K wN).trans (omega_pow_add_nat_lt_A N (2 * K + 1))
        · have hyB : ¬ y < B := fun hlt => hxB (hxy.trans hlt)
          by_cases hxEqB : x = B
          · have hyEqB : y ≠ B := ne_of_gt (hxEqB ▸ hxy)
            by_cases hyEqB1 : y = B + 1
            · simp only [h, if_neg hxA, if_neg hyA, if_neg hxB, if_neg hyB, if_pos hxEqB, if_neg hyEqB, if_pos hyEqB1]
              exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) wN
            · simp only [h, if_neg hxA, if_neg hyA, if_neg hxB, if_neg hyB, if_pos hxEqB, if_neg hyEqB, if_neg hyEqB1]
              exact omega_pow_add_nat_lt_A N (2 * K + 1)
          · by_cases hxEqB1 : x = B + 1
            · have hyEqB : y ≠ B := ne_of_gt (hB1.trans (hxEqB1 ▸ hxy))
              have hyEqB1 : y ≠ B + 1 := ne_of_gt (hxEqB1 ▸ hxy)
              simp only [h, if_neg hxA, if_neg hyA, if_neg hxB, if_neg hyB, if_neg hxEqB, if_pos hxEqB1, if_neg hyEqB, if_neg hyEqB1]
              exact omega_pow_add_nat_lt_A N (2 * K + 2)
            · have hB2_le_x : B + 2 ≤ x := by
                have hgtB : B < x := lt_of_le_of_ne (not_lt.mp hxB) (Ne.symm hxEqB)
                have hgeB1 : B + 1 ≤ x := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgtB
                have hgtB1 : B + 1 < x := lt_of_le_of_ne hgeB1 (Ne.symm hxEqB1)
                rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
                exact Order.succ_le_of_lt hgtB1
              have hy_lt : y < B + 3 := hlow y hy
              rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hy_lt
              exact absurd (hB2_le_x.trans_lt hxy) (not_lt_of_ge (Order.le_of_lt_succ hy_lt))
    have hlt_c : ∀ y ∈ F, h y < c := by
      intro y hy
      have hAc : A < c := hAB.trans (hB1.trans (h12.trans h23))
      by_cases hyA : y < A
      · simp only [h, if_pos hyA]; exact hyA.trans hAc
      · by_cases hyB : y < B
        · simp only [h, if_neg hyA, if_pos hyB]
          exact ((add_lt_add_right (hsub_lt_2K y hy (not_lt.mp hyA) hyB) wN).trans
            (omega_pow_add_nat_lt_A N (2 * K + 1))).trans hAc
        · by_cases hyEqB : y = B
          · simp only [h, if_neg hyA, if_neg hyB, if_pos hyEqB]
            exact (omega_pow_add_nat_lt_A N (2 * K + 1)).trans hAc
          · by_cases hyEqB1 : y = B + 1
            · simp only [h, if_neg hyA, if_neg hyB, if_neg hyEqB, if_pos hyEqB1]
              exact (omega_pow_add_nat_lt_A N (2 * K + 2)).trans hAc
            · simp only [h, if_neg hyA, if_neg hyB, if_neg hyEqB, if_neg hyEqB1]; exact hAc
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hxall
      have hxA : x < A := by
        rw [← h0]
        exact hxall (ys[0]'(by omega)) (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp [hlen], by simp⟩)
      simp [h, hxA]
    · intro i u v hu hv hvF
      have hlen_dl : ys.dropLast.length = r + 1 := by simp [hlen]
      have hvi := (List.getElem?_eq_some_iff.mp hv).1
      rw [hlen_dl] at hvi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0] at hu
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin] at hv
      cases hu; cases hv
      have hneA : ¬ B + 2 < A := not_lt_of_ge (hAB.trans (hB1.trans h12)).le
      have hneB : ¬ B + 2 < B := not_lt_of_ge (hB1.trans h12).le
      have hneEqB : B + 2 ≠ B := ne_of_gt (hB1.trans h12)
      have hneEqB1 : B + 2 ≠ B + 1 := ne_of_gt h12
      simp [h, hneA, hneB, hneEqB, hneEqB1]
    · intro ts m hts hsub
      have htf := hts.1
      have htsh := fact_shape htf
      by_cases htlen : ts.length = m + 1
      · refine ⟨fact_of_len_eq_succ
          (List.pairwise_map.mpr (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy))
          htsh.2.1 (by simp [htlen]), ?_⟩
        intro d hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
        exact hlt_c y (hsub y hy)
      · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
        have htne : ts ≠ [] := by intro he; simp [he] at htlen2
        have hlast_lt_c : ts.getLast htne < B + 3 :=
          hts.2 _ (List.getLast?_eq_some_getLast htne)
        have hlast_le_B2 : ts.getLast htne ≤ B + 2 := by
          rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hlast_lt_c
          exact Order.le_of_lt_succ hlast_lt_c
        rcases lt_trichotomy (ts[0]'(by omega)) A with ht0_lt | ht0_eq | ht0_gt
        · have hall : ∀ z ∈ ts, z < A := noCrossing_omega_pow_omega ts m htf htlen2 ht0_lt
          have hmap : ts.map h = ts := by
            conv_rhs => rw [← List.map_id ts]
            exact List.map_congr_left fun z hz => by simp [h, hall z hz]
          rw [hmap]
          exact hts
        · rcases lt_trichotomy (ts.getLast htne) B with hlast_lt_B | hlast_eq_B | hlast_gt_B
          · obtain ⟨j, hts_len, hts_pin, hts_last⟩ :=
              fact_omega_pow_omega_lt_add_omega_classify htf htlen2 ht0_eq hlast_lt_B
            have hj_lt_K : j < K := by
              have hmem : ts.getLast htne ∈ F := hsub _ (List.getLast_mem htne)
              have hge : A ≤ ts.getLast htne := by rw [hts_last]; exact le_self_add
              have hlt := hK _ hmem hge hlast_lt_B
              rw [hts_last] at hlt
              have hnat : 2 * j + 2 < K := Nat.cast_lt.mp ((add_lt_add_iff_left A).mp hlt)
              omega
            have hmap_val : ∀ y ∈ ts, h y = wN + (y - A) := by
              intro y hy
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
              have hy_ge : A ≤ ts[idx] := by
                rw [← ht0_eq]
                rcases Nat.eq_zero_or_pos idx with rfl | hpos
                · exact le_rfl
                · exact (List.pairwise_iff_getElem.mp htsh.1 0 idx (by omega) hidx hpos).le
              have hy_le_last : ts[idx] ≤ ts.getLast htne := by
                rw [List.getLast_eq_getElem htne]
                rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
                · simp [heq]
                · exact (List.pairwise_iff_getElem.mp htsh.1 idx (ts.length - 1) hidx (by omega) hlt).le
              have hy_lt_B : ts[idx] < B := hy_le_last.trans_lt hlast_lt_B
              simp only [h, if_neg (not_lt_of_ge hy_ge), if_pos hy_lt_B]
            have hpw_img : (ts.map h).Pairwise (· < ·) :=
              List.pairwise_map.mpr
                (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
            have h0_img : (ts.map h)[0]'(by simp; omega) = wN := by
              rw [List.getElem_map, hmap_val _ (List.getElem_mem _), ht0_eq, Ordinal.sub_self, add_zero]
            have hpin_img : (ts.map h)[m]'(by simp; omega) = wN + ((2 * j + 1 : ℕ) : O) := by
              rw [List.getElem_map, hmap_val _ (List.getElem_mem _), hts_pin, Ordinal.add_sub_cancel]
            have hlast_img : (ts.map h).getLast (by simp [htne]) = wN + ((2 * j + 2 : ℕ) : O) := by
              rw [List.getLast_map, hmap_val _ (List.getLast_mem htne), hts_last, Ordinal.add_sub_cancel]
            refine ⟨fact_omega_pow_valid (lt_trans hj_lt_K hK_lt_N) hpw_img htsh.2.1
              (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
            intro d hd
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
            exact hlt_c y (hsub y hy)
          · exact absurd hlast_eq_B (not_fact_omega_pow_omega_last_eq_add_omega htf htlen2 ht0_eq)
          · have hge_B1 : B + 1 ≤ ts.getLast htne := by
              rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlast_gt_B
            have hlast_eq_B1 : ts.getLast htne = B + 1 := by
              rcases hge_B1.eq_or_lt with heq | hgt
              · exact heq.symm
              · have hge_B2 : B + 2 ≤ ts.getLast htne := by
                  rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
                  exact Order.succ_le_of_lt hgt
                exact absurd (le_antisymm hlast_le_B2 hge_B2)
                  (not_fact_omega_pow_omega_last_add_omega_add_two htf htlen2 ht0_eq)
            obtain ⟨hts_len, hts_pin⟩ :=
              fact_omega_pow_omega_last_add_omega_add_one_classify htf htlen2 ht0_eq hlast_eq_B1
            have hpw_img : (ts.map h).Pairwise (· < ·) :=
              List.pairwise_map.mpr
                (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
            have h0_img : (ts.map h)[0]'(by simp; omega) = wN := by
              rw [List.getElem_map, ht0_eq]
              simp [h, hAB, Ordinal.sub_self]
            have hpin_img : (ts.map h)[m]'(by simp; omega) = wN + ((2 * K + 1 : ℕ) : O) := by
              rw [List.getElem_map, hts_pin]
              simp [h, not_lt_of_ge hAB.le]
            have hlast_img : (ts.map h).getLast (by simp [htne]) = wN + ((2 * K + 2 : ℕ) : O) := by
              rw [List.getLast_map, hlast_eq_B1]
              simp [h, not_lt_of_ge (hAB.trans hB1).le, not_lt_of_ge hB1.le, ne_of_gt hB1]
            refine ⟨fact_omega_pow_valid hK_lt_N hpw_img htsh.2.1
              (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
            intro d hd
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
            exact hlt_c y (hsub y hy)
        · have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
          rcases lt_trichotomy (ts[0]'(by omega)) B with ht0_lt_B | ht0_eq_B | ht0_gt_B
          · exact absurd hlim (no_isSuccLimit_between_omega_add A ht0_gt ht0_lt_B)
          · have hge_B2 : B + 2 ≤ ts.getLast htne := by
              have h01 : B < ts[m]'(by omega) := by
                rw [← ht0_eq_B]
                exact List.pairwise_iff_getElem.mp htsh.1 0 m (by omega) (by omega) htsh.2.1
              have h12' : ts[m]'(by omega) < ts.getLast htne := by
                rw [List.getLast_eq_getElem htne]
                exact List.pairwise_iff_getElem.mp htsh.1 m (ts.length - 1) (by omega) (by omega) (by omega)
              have hge1 : B + 1 ≤ ts[m]'(by omega) := by
                rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h01
              rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
              exact Order.succ_le_of_lt (hge1.trans_lt h12')
            exact absurd (le_antisymm hlast_le_B2 hge_B2)
              (not_fact_add_omega_last_add_omega_add_two htf htlen2 ht0_eq_B)
          · have hts0_lt : ts[0]'(by omega) < B + ω := by
              have h0_lt_last : ts[0]'(by omega) < ts.getLast htne := by
                rw [List.getLast_eq_getElem htne]
                exact List.pairwise_iff_getElem.mp htsh.1 0 (ts.length - 1) (by omega) (by omega) (by omega)
              exact (h0_lt_last.trans_le hlast_le_B2).trans
                (add_lt_add_right (Ordinal.natCast_lt_omega0 2) B)
            exact absurd hlim (no_isSuccLimit_between_omega_add B ht0_gt_B hts0_lt)
  · intro _ _; omega
  · rintro ⟨_, _⟩; omega

/-- **Shared-head triple from `ω^ω`:** `Fact [ω^ω, ω^ω + ω + 2, ω^ω + ω + 3] 1`. -/
theorem fact_omega_pow_omega_add_omega_three_triple :
    SubtleOmega.Fact [A, B + 2, B + 3] 1 := by
  have h1 : A < B + 2 :=
    (lt_add_of_pos_right A Ordinal.omega0_pos).trans
      (lt_add_of_pos_right B (by norm_num : (0 : O) < 2))
  have h2 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  exact fact_omega_pow_omega_add_omega_three_valid (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl

/-- **Shared-head `Fact` from `ω^ω + ω` to `ω^ω + ω + 3`:** for every `r > 0` and strictly
increasing `ys` of length `r + 2` with `ys[0] = ω^ω + ω`, `ys[r] = ω^ω + ω + 2`,
`ys.getLast = ω^ω + ω + 3`, `SubtleOmega.Fact ys r` holds unconditionally in ZFC. -/
theorem fact_add_omega_three_valid {r : ℕ} {ys : List O}
    (hpw : ys.Pairwise (· < ·)) (hr : 0 < r) (hlen : ys.length = r + 2)
    (h0 : ys[0]'(by omega) = B)
    (hpin : ys[r]'(by omega) = B + 2)
    (hlast : ys.getLast (by intro h; simp [h] at hlen) = B + 3) :
    SubtleOmega.Fact ys r := by
  classical
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let c : O := B + 3
  have hc : ys.getLast? = some c := by
    rw [List.getLast?_eq_some_getLast hne, hlast]
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
  have h12 : B + 1 < B + 2 := add_lt_add_right (by norm_num : (1 : O) < 2) B
  have h23 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  refine fact_of_basic hc ⟨⟨hpw, hr, by omega⟩, ?_, ?_⟩ ?_
  · intro F hlow
    obtain ⟨K, hK⟩ := finset_bound_A_to_B F
    let h : O → O := fun x =>
      if x < B then x
      else if x = B then A + ((2 * K + 1 : ℕ) : O)
      else if x = B + 1 then A + ((2 * K + 2 : ℕ) : O)
      else B
    have hlt_A2K1 : ∀ x ∈ F, x < B → x < A + ((2 * K + 1 : ℕ) : O) := by
      intro x hx hxB
      by_cases hxA : x < A
      · exact hxA.trans (add_nat_pos_lt A (by omega))
      · exact (hK x hx (not_lt.mp hxA) hxB).trans
          (add_lt_add_right (Nat.cast_lt.mpr (by omega)) A)
    have hA2K1_lt_B : A + ((2 * K + 1 : ℕ) : O) < B :=
      add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * K + 1)) A
    have hA2K2_lt_B : A + ((2 * K + 2 : ℕ) : O) < B :=
      add_lt_add_right (Ordinal.natCast_lt_omega0 (2 * K + 2)) A
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      by_cases hxB : x < B
      · by_cases hyB : y < B
        · simp [h, hxB, hyB, hxy]
        · have hx2K1 := hlt_A2K1 x hx hxB
          by_cases hyEqB : y = B
          · simp only [h, if_pos hxB, if_neg hyB, if_pos hyEqB]; exact hx2K1
          · by_cases hyEqB1 : y = B + 1
            · simp only [h, if_pos hxB, if_neg hyB, if_neg hyEqB, if_pos hyEqB1]
              exact hx2K1.trans (add_lt_add_right (Nat.cast_lt.mpr (by omega)) A)
            · simp only [h, if_pos hxB, if_neg hyB, if_neg hyEqB, if_neg hyEqB1]; exact hxB
      · have hyB : ¬ y < B := fun hlt => hxB (hxy.trans hlt)
        by_cases hxEqB : x = B
        · have hyEqB : y ≠ B := ne_of_gt (hxEqB ▸ hxy)
          by_cases hyEqB1 : y = B + 1
          · simp only [h, if_neg hxB, if_neg hyB, if_pos hxEqB, if_neg hyEqB, if_pos hyEqB1]
            exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) A
          · simp only [h, if_neg hxB, if_neg hyB, if_pos hxEqB, if_neg hyEqB, if_neg hyEqB1]
            exact hA2K1_lt_B
        · by_cases hxEqB1 : x = B + 1
          · have hyEqB : y ≠ B := ne_of_gt (hB1.trans (hxEqB1 ▸ hxy))
            have hyEqB1 : y ≠ B + 1 := ne_of_gt (hxEqB1 ▸ hxy)
            simp only [h, if_neg hxB, if_neg hyB, if_neg hxEqB, if_pos hxEqB1, if_neg hyEqB, if_neg hyEqB1]
            exact hA2K2_lt_B
          · have hB2_le_x : B + 2 ≤ x := by
              have hgtB : B < x := lt_of_le_of_ne (not_lt.mp hxB) (Ne.symm hxEqB)
              have hgeB1 : B + 1 ≤ x := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgtB
              have hgtB1 : B + 1 < x := lt_of_le_of_ne hgeB1 (Ne.symm hxEqB1)
              rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
              exact Order.succ_le_of_lt hgtB1
            have hy_lt : y < B + 3 := hlow y hy
            rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hy_lt
            exact absurd (hB2_le_x.trans_lt hxy) (not_lt_of_ge (Order.le_of_lt_succ hy_lt))
    have hlt_c : ∀ y ∈ F, h y < c := by
      intro y hy
      have hBc : B < c := hB1.trans (h12.trans h23)
      by_cases hyB : y < B
      · simp only [h, if_pos hyB]; exact hyB.trans hBc
      · by_cases hyEqB : y = B
        · simp only [h, if_neg hyB, if_pos hyEqB]; exact hA2K1_lt_B.trans hBc
        · by_cases hyEqB1 : y = B + 1
          · simp only [h, if_neg hyB, if_neg hyEqB, if_pos hyEqB1]; exact hA2K2_lt_B.trans hBc
          · simp only [h, if_neg hyB, if_neg hyEqB, if_neg hyEqB1]; exact hBc
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x _ hxall
      have hxB : x < B := by
        rw [← h0]
        exact hxall (ys[0]'(by omega)) (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp [hlen], by simp⟩)
      simp [h, hxB]
    · intro i u v hu hv hvF
      have hlen_dl : ys.dropLast.length = r + 1 := by simp [hlen]
      have hvi := (List.getElem?_eq_some_iff.mp hv).1
      rw [hlen_dl] at hvi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0] at hu
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), hpin] at hv
      cases hu; cases hv
      simp [h, not_lt_of_ge (hB1.trans h12).le, ne_of_gt (hB1.trans h12), ne_of_gt h12]
    · intro ts m hts hsub
      have htf := hts.1
      have htsh := fact_shape htf
      by_cases htlen : ts.length = m + 1
      · refine ⟨fact_of_len_eq_succ
          (List.pairwise_map.mpr (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy))
          htsh.2.1 (by simp [htlen]), ?_⟩
        intro d hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
        exact hlt_c y (hsub y hy)
      · have htlen2 : m + 2 ≤ ts.length := by have := htsh.2.2; omega
        have htne : ts ≠ [] := by intro he; simp [he] at htlen2
        have hlast_lt_c : ts.getLast htne < B + 3 :=
          hts.2 _ (List.getLast?_eq_some_getLast htne)
        have hlast_le_B2 : ts.getLast htne ≤ B + 2 := by
          rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hlast_lt_c
          exact Order.le_of_lt_succ hlast_lt_c
        by_cases hlast_lt_B : ts.getLast htne < B
        · have hall : ∀ z ∈ ts, z < B := by
            intro z hz
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
            have hle : ts[idx] ≤ ts.getLast htne := by
              rw [List.getLast_eq_getElem htne]
              rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
              · simp [heq]
              · exact (List.pairwise_iff_getElem.mp htsh.1 idx (ts.length - 1) hidx (by omega) hlt).le
            exact hle.trans_lt hlast_lt_B
          have hmap : ts.map h = ts := by
            conv_rhs => rw [← List.map_id ts]
            exact List.map_congr_left fun z hz => by simp [h, hall z hz]
          rw [hmap]
          exact hts
        · have hB_le_last : B ≤ ts.getLast htne := not_lt.mp hlast_lt_B
          rcases lt_trichotomy (ts[0]'(by omega)) A with ht0_lt | ht0_eq | ht0_gt
          · exact absurd (noCrossing_getLast noCrossing_omega_pow_omega htf htlen2 ht0_lt)
              (not_lt_of_ge (hAB.le.trans hB_le_last))
          · rcases hB_le_last.eq_or_lt with hlast_eq_B | hlast_gt_B
            · exact absurd hlast_eq_B.symm
                (not_fact_omega_pow_omega_last_eq_add_omega htf htlen2 ht0_eq)
            · have hge_B1 : B + 1 ≤ ts.getLast htne := by
                rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlast_gt_B
              have hlast_eq_B1 : ts.getLast htne = B + 1 := by
                rcases hge_B1.eq_or_lt with heq | hgt
                · exact heq.symm
                · have hge_B2 : B + 2 ≤ ts.getLast htne := by
                    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
                    exact Order.succ_le_of_lt hgt
                  exact absurd (le_antisymm hlast_le_B2 hge_B2)
                    (not_fact_omega_pow_omega_last_add_omega_add_two htf htlen2 ht0_eq)
              obtain ⟨hts_len, hts_pin⟩ :=
                fact_omega_pow_omega_last_add_omega_add_one_classify htf htlen2 ht0_eq hlast_eq_B1
              have hpw_img : (ts.map h).Pairwise (· < ·) :=
                List.pairwise_map.mpr
                  (htsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hsub x hx) y (hsub y hy) hxy)
              have h0_img : (ts.map h)[0]'(by simp; omega) = A := by
                rw [List.getElem_map, ht0_eq]; simp [h, hAB]
              have hpin_img : (ts.map h)[m]'(by simp; omega) = A + ((2 * K + 1 : ℕ) : O) := by
                rw [List.getElem_map, hts_pin]; simp [h]
              have hlast_img : (ts.map h).getLast (by simp [htne]) = A + ((2 * K + 2 : ℕ) : O) := by
                rw [List.getLast_map, hlast_eq_B1]; simp [h, not_lt_of_ge hB1.le, ne_of_gt hB1]
              refine ⟨fact_omega_pow_omega_valid K hpw_img htsh.2.1
                (by simp [hts_len]) h0_img hpin_img hlast_img, ?_⟩
              intro d hd
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
              exact hlt_c y (hsub y hy)
          · have hlim := fact_head_isSuccLimit_of_nontrivial htf htlen2
            rcases lt_trichotomy (ts[0]'(by omega)) B with ht0_lt_B | ht0_eq_B | ht0_gt_B
            · exact absurd hlim (no_isSuccLimit_between_omega_add A ht0_gt ht0_lt_B)
            · have hge_B2 : B + 2 ≤ ts.getLast htne := by
                have h01 : B < ts[m]'(by omega) := by
                  rw [← ht0_eq_B]
                  exact List.pairwise_iff_getElem.mp htsh.1 0 m (by omega) (by omega) htsh.2.1
                have h12' : ts[m]'(by omega) < ts.getLast htne := by
                  rw [List.getLast_eq_getElem htne]
                  exact List.pairwise_iff_getElem.mp htsh.1 m (ts.length - 1) (by omega) (by omega) (by omega)
                have hge1 : B + 1 ≤ ts[m]'(by omega) := by
                  rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h01
                rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
                exact Order.succ_le_of_lt (hge1.trans_lt h12')
              exact absurd (le_antisymm hlast_le_B2 hge_B2)
                (not_fact_add_omega_last_add_omega_add_two htf htlen2 ht0_eq_B)
            · have hts0_lt : ts[0]'(by omega) < B + ω := by
                have h0_lt_last : ts[0]'(by omega) < ts.getLast htne := by
                  rw [List.getLast_eq_getElem htne]
                  exact List.pairwise_iff_getElem.mp htsh.1 0 (ts.length - 1) (by omega) (by omega) (by omega)
                exact (h0_lt_last.trans_le hlast_le_B2).trans
                  (add_lt_add_right (Ordinal.natCast_lt_omega0 2) B)
              exact absurd hlim (no_isSuccLimit_between_omega_add B ht0_gt_B hts0_lt)
  · intro _ _; omega
  · rintro ⟨_, _⟩; omega

/-- **Shared-head triple from `ω^ω + ω`:** `Fact [ω^ω + ω, ω^ω + ω + 2, ω^ω + ω + 3] 1`. -/
theorem fact_add_omega_three_triple :
    SubtleOmega.Fact [B, B + 2, B + 3] 1 := by
  have h1 : B < B + 2 := lt_add_of_pos_right B (by norm_num : (0 : O) < 2)
  have h2 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  exact fact_add_omega_three_valid (pairwise_triple_lt h1 h2) Nat.zero_lt_one rfl rfl rfl rfl

end SharedHeadRoof


/-! ### 4. Upper bounds at `ω^ω + ω + 3`, complete classifications, `NoCrossing (ω^ω + ω + 4)`, and minimality of the shared-head roof -/

section UpperBoundsAndNoCrossing

/-- **Sharp upper bound at `ω^ω`:** every nontrivial `Fact zs l` starting at `ω^ω` has
`zs.getLast ≤ ω^ω + ω + 3`. -/
theorem fact_omega_pow_omega_last_le_add_omega_three
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ B + 3 := by
  by_contra hgt
  have hB3_lt : B + 3 < zs.getLast (by intro h; simp [h] at hlen) := not_le.mp hgt
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  set c := zs.getLast hne
  have hlast_opt : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hlast_opt hf).1.2.1
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB2 : B < B + 2 := lt_add_of_pos_right B (by norm_num : (0 : O) < 2)
  have h23 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  have hzl_lt_c : zs[l]'(by omega) < c := by
    rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  let F : Finset O := {A, B, B + 2, B + 3, zs[l]'(by omega)}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hAB.trans (hB2.trans (h23.trans hB3_lt))
    · exact hB2.trans (h23.trans hB3_lt)
    · exact h23.trans hB3_lt
    · exact hB3_lt
    · exact hzl_lt_c
  obtain ⟨h, hmono, _, hpin, hpres⟩ := hrefl F hlow
  have hdrop0 : zs.dropLast[0]? = some A := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hzl_eq : h (zs[l]'(by omega)) = A :=
    hpin 0 A (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have hA_lt_zl : A < zs[l]'(by omega) := by
    rw [← h0]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hhA_lt_A : h A < A :=
    calc h A < h (zs[l]'(by omega)) := hmono A (by simp [F]) (zs[l]'(by omega)) (by simp [F]) hA_lt_zl
      _ = A := hzl_eq
  have hmapA : SubtleOmega.Fact ([A, B + 2, B + 3].map h) 1 :=
    (hpres [A, B + 2, B + 3] 1
      ⟨fact_omega_pow_omega_add_omega_three_triple, fun d hd => by
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
        exact hd ▸ hB3_lt⟩
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [F])).1
  have hhB3_lt_A : h (B + 3) < A := by
    have hlt := noCrossing_getLast noCrossing_omega_pow_omega hmapA (by simp) (by simpa using hhA_lt_A)
    simpa using hlt
  have hhB_lt_A : h B < A :=
    (hmono B (by simp [F]) (B + 3) (by simp [F]) (hB2.trans h23)).trans hhB3_lt_A
  have hhA_lt_hB : h A < h B := hmono A (by simp [F]) B (by simp [F]) hAB
  have hmapB : SubtleOmega.Fact ([B, B + 2, B + 3].map h) 1 :=
    (hpres [B, B + 2, B + 3] 1
      ⟨fact_add_omega_three_triple, fun d hd => by
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
        exact hd ▸ hB3_lt⟩
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [F])).1
  have hcontra := no_shared_target_below_omega_pow_omega hmapA (by simp) hmapB (by simp)
    (by simpa using hhA_lt_hB) (by simpa using hhB_lt_A)
  simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton] at hcontra
  exact not_lt_of_gt (hmono B (by simp [F]) (B + 3) (by simp [F]) (hB2.trans h23)) hcontra

/-- **Sharp upper bound at `ω^ω + ω`:** every nontrivial `Fact zs l` starting at `ω^ω + ω` has
`zs.getLast ≤ ω^ω + ω + 3`. -/
theorem fact_add_omega_last_le_add_omega_three
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = B) :
    zs.getLast (by intro h; simp [h] at hlen) ≤ B + 3 := by
  by_contra hgt
  have hB3_lt : B + 3 < zs.getLast (by intro h; simp [h] at hlen) := not_le.mp hgt
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  set c := zs.getLast hne
  have hlast_opt : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hlast_opt hf).1.2.1
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB2 : B < B + 2 := lt_add_of_pos_right B (by norm_num : (0 : O) < 2)
  have h23 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  have hzl_lt_c : zs[l]'(by omega) < c := by
    rw [show c = zs[zs.length - 1]'(by omega) from List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  let F : Finset O := {A, B, B + 2, B + 3, zs[l]'(by omega)}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hAB.trans (hB2.trans (h23.trans hB3_lt))
    · exact hB2.trans (h23.trans hB3_lt)
    · exact h23.trans hB3_lt
    · exact hB3_lt
    · exact hzl_lt_c
  obtain ⟨h, hmono, hfix, hpin, hpres⟩ := hrefl F hlow
  have hA_lt_all : ∀ z ∈ zs.dropLast, A < z := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [h0]; exact hAB
    · exact hAB.trans (by
        rw [← h0]
        exact List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
  have hhA : h A = A := hfix A (by simp [F]) hA_lt_all
  have hdrop0 : zs.dropLast[0]? = some B := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
  have hzl_eq : h (zs[l]'(by omega)) = B :=
    hpin 0 B (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
  have hB_lt_zl : B < zs[l]'(by omega) := by
    rw [← h0]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hA_lt_hB : A < h B := by
    rw [← hhA]
    exact hmono A (by simp [F]) B (by simp [F]) hAB
  have hhB_lt_B : h B < B :=
    calc h B < h (zs[l]'(by omega)) := hmono B (by simp [F]) (zs[l]'(by omega)) (by simp [F]) hB_lt_zl
      _ = B := hzl_eq
  have hmapB : SubtleOmega.Fact ([B, B + 2, B + 3].map h) 1 :=
    (hpres [B, B + 2, B + 3] 1
      ⟨fact_add_omega_three_triple, fun d hd => by
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
        exact hd ▸ hB3_lt⟩
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [F])).1
  have hlim : Order.IsSuccLimit (h B) := by
    have hlim' := fact_head_isSuccLimit_of_nontrivial hmapB (by simp)
    simpa using hlim'
  exact no_isSuccLimit_between_omega_add A hA_lt_hB hhB_lt_B hlim

/-- Any nontrivial `Fact zs l` with `zs[0] = ω^ω` and `zs.getLast = ω^ω + ω + 3` has
`zs.length = l + 2` and `zs[l] = ω^ω + ω + 2`. -/
theorem fact_omega_pow_omega_last_add_omega_add_three_classify
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A)
    (hlast : zs.getLast (by intro h; simp [h] at hlen) = B + 3) :
    zs.length = l + 2 ∧ zs[l]'(by omega) = B + 2 := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hzl_lt : zs[l]'(by omega) < B + 3 := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  have hB2_le : B + 2 ≤ zs[l]'(by omega) := by
    by_contra hlt
    have hzl_le_B1 : zs[l]'(by omega) ≤ B + 1 := by
      have hlt' : zs[l]'(by omega) < B + 2 := not_le.mp hlt
      rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hlt'
      exact Order.le_of_lt_succ hlt'
    have hrefl := (fact_unfold (by rw [List.getLast?_eq_some_getLast hne, hlast]) hf).1.2.1
    have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
    have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
    have h13 : B + 1 < B + 3 := add_lt_add_right (by norm_num : (1 : O) < 3) B
    let F : Finset O := {A, B, B + 1, zs[l]'(by omega)}
    have hlow : ∀ y ∈ F, y < B + 3 := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hAB.trans (hB1.trans h13)
      · exact hB1.trans h13
      · exact h13
      · exact hzl_lt
    obtain ⟨h, hmono, _, hpin, hpres⟩ := hrefl F hlow
    have hdrop0 : zs.dropLast[0]? = some A := by
      rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
    have hdropl : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
      rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
    have hzl_eq : h (zs[l]'(by omega)) = A :=
      hpin 0 A (zs[l]'(by omega)) hdrop0 hdropl (by simp [F])
    have hA_lt_zl : A < zs[l]'(by omega) := by
      rw [← h0]
      exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
    have hhA_lt_A : h A < A :=
      calc h A < h (zs[l]'(by omega)) := hmono A (by simp [F]) (zs[l]'(by omega)) (by simp [F]) hA_lt_zl
        _ = A := hzl_eq
    have hmap : SubtleOmega.Fact ([A, B, B + 1].map h) 1 :=
      (hpres [A, B, B + 1] 1
        ⟨fact_omega_pow_omega_add_omega_triple, fun d hd => by
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
          exact hd ▸ h13⟩
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp [F])).1
    have hhB1_lt_A : h (B + 1) < A := by
      have hlt' := noCrossing_getLast noCrossing_omega_pow_omega hmap (by simp) (by simpa using hhA_lt_A)
      simpa using hlt'
    have hA_le_hB1 : A ≤ h (B + 1) := by
      rw [← hzl_eq]
      rcases hzl_le_B1.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (hmono (zs[l]'(by omega)) (by simp [F]) (B + 1) (by simp [F]) hlt').le
    exact not_lt_of_ge hA_le_hB1 hhB1_lt_A
  have hzl_eq : zs[l]'(by omega) = B + 2 := by
    have hle : zs[l]'(by omega) ≤ B + 2 := by
      rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hzl_lt
      exact Order.le_of_lt_succ hzl_lt
    exact le_antisymm hle hB2_le
  refine ⟨?_, hzl_eq⟩
  by_contra hlen_ne
  have hgt : l + 2 < zs.length := by omega
  have hlt1 : B + 2 < zs[l + 1]'(by omega) := by
    rw [← hzl_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (l + 1) (by omega) (by omega) (by omega)
  have hlt2 : zs[l + 1]'(by omega) < B + 3 := by
    rw [← hlast, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 (l + 1) (zs.length - 1) (by omega) (by omega) (by omega)
  rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one (B + 2)] at hlt2
  exact not_lt_of_ge (Order.succ_le_of_lt hlt1) hlt2

/-- **Complete classification of ALL nontrivial `Fact`s starting at `ω^ω`:**
every nontrivial `Fact zs l` with `zs[0] = ω^ω` has `zs.length = l + 2` and falls into one of
exactly three regimes:
1. the infinite finite-offset odd ladder `zs[l] = ω^ω + (2k + 1)`, `zs.getLast = ω^ω + (2k + 2)`;
2. the limit-step witness `zs[l] = ω^ω + ω`, `zs.getLast = ω^ω + ω + 1`;
3. the shared-head roof `zs[l] = ω^ω + ω + 2`, `zs.getLast = ω^ω + ω + 3`. -/
theorem fact_omega_pow_omega_complete_classify
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = A) :
    (∃ k : ℕ, zs.length = l + 2 ∧
      zs[l]'(by omega) = A + ((2 * k + 1 : ℕ) : O) ∧
      zs.getLast (by intro h; simp [h] at hlen) = A + ((2 * k + 2 : ℕ) : O)) ∨
    (zs.length = l + 2 ∧ zs[l]'(by omega) = B ∧
      zs.getLast (by intro h; simp [h] at hlen) = B + 1) ∨
    (zs.length = l + 2 ∧ zs[l]'(by omega) = B + 2 ∧
      zs.getLast (by intro h; simp [h] at hlen) = B + 3) := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hle3 := fact_omega_pow_omega_last_le_add_omega_three hf hlen h0
  by_cases hltB : zs.getLast hne < B
  · exact Or.inl (fact_omega_pow_omega_lt_add_omega_classify hf hlen h0 hltB)
  · have hB_le : B ≤ zs.getLast hne := not_lt.mp hltB
    rcases hB_le.eq_or_lt with hEqB | hgtB
    · exact absurd hEqB.symm (not_fact_omega_pow_omega_last_eq_add_omega hf hlen h0)
    · have hB1_le : B + 1 ≤ zs.getLast hne := by
        rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgtB
      rcases hB1_le.eq_or_lt with hEqB1 | hgtB1
      · obtain ⟨h1, h2⟩ := fact_omega_pow_omega_last_add_omega_add_one_classify hf hlen h0 hEqB1.symm
        exact Or.inr (Or.inl ⟨h1, h2, hEqB1.symm⟩)
      · have hB2_le : B + 2 ≤ zs.getLast hne := by
          rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hgtB1
        rcases hB2_le.eq_or_lt with hEqB2 | hgtB2
        · exact absurd hEqB2.symm (not_fact_omega_pow_omega_last_add_omega_add_two hf hlen h0)
        · have hB3_le : B + 3 ≤ zs.getLast hne := by
            rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hgtB2
          have hEqB3 : zs.getLast hne = B + 3 := le_antisymm hle3 hB3_le
          obtain ⟨h1, h2⟩ := fact_omega_pow_omega_last_add_omega_add_three_classify hf hlen h0 hEqB3
          exact Or.inr (Or.inr ⟨h1, h2, hEqB3⟩)

/-- **Complete classification of ALL nontrivial `Fact`s starting at `ω^ω + ω`:**
every nontrivial `Fact zs l` with `zs[0] = ω^ω + ω` has
`zs.length = l + 2 ∧ zs[l] = ω^ω + ω + 2 ∧ zs.getLast = ω^ω + ω + 3`. -/
theorem fact_add_omega_complete_classify
    {zs : List O} {l : ℕ} (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) = B) :
    zs.length = l + 2 ∧ zs[l]'(by omega) = B + 2 ∧
      zs.getLast (by intro h; simp [h] at hlen) = B + 3 := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hle3 := fact_add_omega_last_le_add_omega_three hf hlen h0
  have h01 : B < zs[l]'(by omega) := by
    rw [← h0]; exact List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have h12 : zs[l]'(by omega) < zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  have hB1_le_zl : B + 1 ≤ zs[l]'(by omega) := by
    rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h01
  have hB2_le_last : B + 2 ≤ zs.getLast hne := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (hB1_le_zl.trans_lt h12)
  have hlast_eq : zs.getLast hne = B + 3 := by
    rcases hB2_le_last.eq_or_lt with hEq2 | hgt2
    · exact absurd hEq2.symm (not_fact_add_omega_last_add_omega_add_two hf hlen h0)
    · have hB3_le : B + 3 ≤ zs.getLast hne := by
        rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt hgt2
      exact le_antisymm hle3 hB3_le
  have hzl_eq : zs[l]'(by omega) = B + 2 := by
    have hzl_le_B2 : zs[l]'(by omega) ≤ B + 2 := by
      have hlt3 : zs[l]'(by omega) < B + 3 := hlast_eq ▸ h12
      rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one] at hlt3
      exact Order.le_of_lt_succ hlt3
    rcases hB1_le_zl.eq_or_lt with hEq1 | hgt1
    · exfalso
      have hrefl := (fact_unfold (by rw [List.getLast?_eq_some_getLast hne, hlast_eq]) hf).1.2.1
      have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
      have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
      have h13 : B + 1 < B + 3 := add_lt_add_right (by norm_num : (1 : O) < 3) B
      let F : Finset O := {A, B, B + 1}
      have hlow : ∀ y ∈ F, y < B + 3 := by
        intro y hy
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hAB.trans (hB1.trans h13)
        · exact hB1.trans h13
        · exact h13
      obtain ⟨h, _, hfix, hpin, hpres⟩ := hrefl F hlow
      have hA_lt_all : ∀ z ∈ zs.dropLast, A < z := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        rw [List.getElem_dropLast]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [h0]; exact hAB
        · exact hAB.trans (by
            rw [← h0]
            exact List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) (by simp at hj; omega) hjpos)
      have hhA : h A = A := hfix A (by simp [F]) hA_lt_all
      have hdrop0 : zs.dropLast[0]? = some B := by
        rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem (by omega), h0]
      have hdropl : zs.dropLast[0 + l]? = some (B + 1) := by
        rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega),
          List.getElem?_eq_getElem (by omega), ← hEq1]
      have hhB1 : h (B + 1) = B := hpin 0 B (B + 1) hdrop0 hdropl (by simp [F])
      have hmap : SubtleOmega.Fact ([A, B, B + 1].map h) 1 :=
        (hpres [A, B, B + 1] 1
          ⟨fact_omega_pow_omega_add_omega_triple, fun d hd => by
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hd
            exact hd ▸ h13⟩
          (fun y hy => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> simp [F])).1
      exact not_fact_omega_pow_omega_last_eq_add_omega hmap (by simp) (by simpa using hhA)
        (by simpa using hhB1)
    · have hB2_le : B + 2 ≤ zs[l]'(by omega) := by
        rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt hgt1
      exact le_antisymm hzl_le_B2 hB2_le
  refine ⟨?_, hzl_eq, hlast_eq⟩
  by_contra hlen_ne
  have hgt : l + 2 < zs.length := by omega
  have hlt1 : B + 2 < zs[l + 1]'(by omega) := by
    rw [← hzl_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (l + 1) (by omega) (by omega) (by omega)
  have hlt2 : zs[l + 1]'(by omega) < B + 3 := by
    rw [← hlast_eq, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 (l + 1) (zs.length - 1) (by omega) (by omega) (by omega)
  rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one (B + 2)] at hlt2
  exact not_lt_of_ge (Order.succ_le_of_lt hlt1) hlt2

/-- **No-crossing at `ω^ω + ω + 4`:** no nontrivial `SubtleOmega.Fact` crosses `ω^ω + ω + 4`. -/
theorem noCrossing_omega_pow_omega_add_omega_four : NoCrossing (B + 4) := by
  intro zs l hf hlen h0 z hz
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hlast_lt : zs.getLast hne < B + 4 := by
    have h34 : B + 3 < B + 4 := add_lt_add_right (by norm_num : (3 : O) < 4) B
    rcases lt_trichotomy (zs[0]'(by omega)) A with hltA | hEqA | hgtA
    · exact (noCrossing_getLast noCrossing_omega_pow_omega hf hlen hltA).trans
        ((lt_add_of_pos_right A Ordinal.omega0_pos).trans
          (lt_add_of_pos_right B (by norm_num : (0 : O) < 4)))
    · exact (fact_omega_pow_omega_last_le_add_omega_three hf hlen hEqA).trans_lt h34
    · have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
      rcases lt_trichotomy (zs[0]'(by omega)) B with hltB | hEqB | hgtB
      · exact absurd hlim (no_isSuccLimit_between_omega_add A hgtA hltB)
      · exact (fact_add_omega_last_le_add_omega_three hf hlen hEqB).trans_lt h34
      · exact absurd hlim
          (no_isSuccLimit_between_omega_add B hgtB
            (h0.trans (add_lt_add_right (Ordinal.natCast_lt_omega0 4) B)))
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
  have hle : zs[idx] ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 idx (zs.length - 1) hidx (by omega) hlt).le
  exact hle.trans_lt hlast_lt

/-- **First shared-head `Fact` roof in `Ordinal.{0}`:**
1. `ω^ω + ω + 3` is a shared roof of distinct heads `ω^ω < ω^ω + ω`;
2. Every shared roof of two nontrivial `Fact`s with distinct heads satisfies `ω^ω + ω + 3 ≤ roof`. -/
theorem first_shared_head_roof :
    (SubtleOmega.Fact [A, B + 2, B + 3] 1 ∧ SubtleOmega.Fact [B, B + 2, B + 3] 1) ∧
    (∀ (zs₁ zs₂ : List O) (l₁ l₂ : ℕ),
      SubtleOmega.Fact zs₁ l₁ → SubtleOmega.Fact zs₂ l₂ →
      (h1 : l₁ + 2 ≤ zs₁.length) → (h2 : l₂ + 2 ≤ zs₂.length) →
      zs₁[0]'(by omega) < zs₂[0]'(by omega) →
      zs₁.getLast (by intro h; simp [h] at h1) = zs₂.getLast (by intro h; simp [h] at h2) →
      B + 3 ≤ zs₁.getLast (by intro h; simp [h] at h1)) := by
  refine ⟨⟨fact_omega_pow_omega_add_omega_three_triple, fact_add_omega_three_triple⟩, ?_⟩
  intro zs₁ zs₂ l₁ l₂ hf₁ hf₂ h1 h2 hlt hEq
  have hsh₂ := fact_shape hf₂
  have hne₂ : zs₂ ≠ [] := by intro h; simp [h] at h2
  have h0_lt_last₂ : zs₂[0]'(by omega) < zs₂.getLast hne₂ := by
    rw [List.getLast_eq_getElem hne₂]
    exact List.pairwise_iff_getElem.mp hsh₂.1 0 (zs₂.length - 1) (by omega) (by omega) (by omega)
  rw [hEq]
  rcases lt_trichotomy (zs₂[0]'(by omega)) A with h2ltA | h2EqA | h2gtA
  · have hcontra := no_shared_target_below_omega_pow_omega hf₁ h1 hf₂ h2 hlt h2ltA
    rw [hEq] at hcontra
    exact absurd hcontra (not_lt_of_gt h0_lt_last₂)
  · have h1ltA : zs₁[0]'(by omega) < A := h2EqA ▸ hlt
    have hlast1_lt : zs₁.getLast (by intro h; simp [h] at h1) < A :=
      noCrossing_getLast noCrossing_omega_pow_omega hf₁ h1 h1ltA
    rw [hEq] at hlast1_lt
    exact absurd (h2EqA ▸ h0_lt_last₂) (not_lt_of_gt hlast1_lt)
  · have hlim₂ := fact_head_isSuccLimit_of_nontrivial hf₂ h2
    rcases lt_trichotomy (zs₂[0]'(by omega)) B with h2ltB | h2EqB | h2gtB
    · exact absurd hlim₂ (no_isSuccLimit_between_omega_add A h2gtA h2ltB)
    · exact (fact_add_omega_complete_classify hf₂ h2 h2EqB).2.2.ge
    · have hBw_le : B + ω ≤ zs₂[0]'(by omega) := add_omega_le_of_lt_isSuccLimit h2gtB hlim₂
      have hB3_lt_Bw : B + 3 < B + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 3) B
      exact (hB3_lt_Bw.trans_le hBw_le).le.trans h0_lt_last₂.le

end UpperBoundsAndNoCrossing

/-! ### 5. Stage-1 pinning block `{ω^ω, ω^ω + ω, ω^ω + ω + 1, ω^ω + ω + 2, ω^ω + ω + 3}` and `Covers (ω^ω + ω + 4) S_I` -/

section StageOneCoverage

/-- The 5-element pinning block `{ω^ω, ω^ω + ω, ω^ω + ω + 1, ω^ω + ω + 2, ω^ω + ω + 3}`. -/
noncomputable def omegaPowOmegaBlock : Finset O :=
  {A, B, B + 1, B + 2, B + 3}

/-- Any `Copy 0` of a finite set containing `omegaPowOmegaBlock` satisfies
`ω^ω ≤ g (ω^ω)`, `ω^ω + ω ≤ g (ω^ω + ω)`, and `ω^ω + ω + 3 ≤ g (ω^ω + ω + 3)`. -/
theorem omega_pow_omega_add_three_le_copy_zero {F : Finset O} {g : O → O}
    (hsub : omegaPowOmegaBlock ⊆ F) (cg : ImageCore.Copy (0 : O) F g) :
    A ≤ g A ∧ B ≤ g B ∧ B + 3 ≤ g (B + 3) := by
  have hmemA : A ∈ F := hsub (by simp [omegaPowOmegaBlock])
  have hmemB : B ∈ F := hsub (by simp [omegaPowOmegaBlock])
  have hmemB1 : B + 1 ∈ F := hsub (by simp [omegaPowOmegaBlock])
  have hmemB2 : B + 2 ∈ F := hsub (by simp [omegaPowOmegaBlock])
  have hmemB3 : B + 3 ∈ F := hsub (by simp [omegaPowOmegaBlock])
  have hAB : A < B := lt_add_of_pos_right A Ordinal.omega0_pos
  have hB1 : B < B + 1 := lt_add_of_pos_right B zero_lt_one
  have h12 : B + 1 < B + 2 := add_lt_add_right (by norm_num : (1 : O) < 2) B
  have h23 : B + 2 < B + 3 := add_lt_add_right (by norm_num : (2 : O) < 3) B
  have hmapA : SubtleOmega.Fact ([A, B + 2, B + 3].map g) 1 :=
    (cg.2.2 [A, B + 2, B + 3] 1 (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hmemA
      · exact hmemB2
      · exact hmemB3)).mp fact_omega_pow_omega_add_omega_three_triple
  have hmapB : SubtleOmega.Fact ([B, B + 2, B + 3].map g) 1 :=
    (cg.2.2 [B, B + 2, B + 3] 1 (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hmemB
      · exact hmemB2
      · exact hmemB3)).mp fact_add_omega_three_triple
  have hgA_lt_gB : g A < g B := cg.1 A hmemA B hmemB hAB
  have hgB_lt_gB3 : g B < g (B + 3) := cg.1 B hmemB (B + 3) hmemB3 (hB1.trans (h12.trans h23))
  have hA_le_gB : A ≤ g B := by
    by_contra hlt
    have hcontra := no_shared_target_below_omega_pow_omega hmapA (by simp) hmapB (by simp)
      (by simpa using hgA_lt_gB) (by simpa using not_le.mp hlt)
    simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton] at hcontra
    exact not_lt_of_gt hgB_lt_gB3 hcontra
  have hA_le_gA : A ≤ g A := by
    by_contra hlt
    have hlast_lt : ([A, B + 2, B + 3].map g).getLast (by simp) < A :=
      noCrossing_getLast noCrossing_omega_pow_omega hmapA (by simp) (by simpa using not_le.mp hlt)
    simp only [List.map_cons, List.map_nil, List.getLast_cons_cons, List.getLast_singleton] at hlast_lt
    exact not_lt_of_ge hA_le_gB (hgB_lt_gB3.trans hlast_lt)
  have hB_le_gB : B ≤ g B := by
    have hlim : Order.IsSuccLimit (g B) := by
      have hlim' := fact_head_isSuccLimit_of_nontrivial hmapB (by simp)
      simpa using hlim'
    exact add_omega_le_of_lt_isSuccLimit (hA_le_gA.trans_lt hgA_lt_gB) hlim
  have hB1_le_gB1 : B + 1 ≤ g (B + 1) := by
    rw [← Order.succ_eq_add_one B]
    exact Order.succ_le_of_lt (hB_le_gB.trans_lt (cg.1 B hmemB (B + 1) hmemB1 hB1))
  have hB2_le_gB2 : B + 2 ≤ g (B + 2) := by
    have h := Order.succ_le_of_lt (hB1_le_gB1.trans_lt (cg.1 (B + 1) hmemB1 (B + 2) hmemB2 h12))
    rw [Order.succ_eq_add_one, add_assoc] at h
    exact (show (1 : O) + 1 = 2 by norm_num) ▸ h
  have hB3_le_gB3 : B + 3 ≤ g (B + 3) := by
    have h := Order.succ_le_of_lt (hB2_le_gB2.trans_lt (cg.1 (B + 2) hmemB2 (B + 3) hmemB3 h23))
    rw [Order.succ_eq_add_one, add_assoc] at h
    exact (show (2 : O) + 1 = 3 by norm_num) ▸ h
  exact ⟨hA_le_gA, hB_le_gB, hB3_le_gB3⟩

private lemma countable_Iio_zero : (Set.Iio (0 : O)).Countable := by
  simp

/-- **Unconditional ZFC lower bound:** `ω^ω + ω + 3 < S_I`. -/
theorem omega_pow_omega_add_three_lt_stageOneI : B + 3 < stageOneI := by
  have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.1
  obtain ⟨g, cg, hglt⟩ := hcov0 omegaPowOmegaBlock
  have h3 := (omega_pow_omega_add_three_le_copy_zero (Finset.Subset.refl _) cg).2.2
  exact h3.trans_lt (hglt (B + 3) (by simp [omegaPowOmegaBlock]))

/-- **Unconditional ZFC lower bound:** `ω^ω + ω + 4 ≤ S_I`. -/
theorem omega_pow_omega_add_four_le_stageOneI : B + 4 ≤ stageOneI := by
  rw [show (4 : O) = 3 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt omega_pow_omega_add_three_lt_stageOneI

/-- **Stage-1 Coverage beyond `ω^ω`:** `Covers (ω^ω + ω + 4) S_I`. -/
theorem covers_omega_pow_omega_add_four_stageOneI :
    ImageCore.Covers (B + 4) stageOneI := by
  refine covers_stageOneI_of_noCrossing_pinnedBlock
    omega_pow_omega_add_four_le_stageOneI
    noCrossing_omega_pow_omega_add_omega_four
    omegaPowOmegaBlock ?_
  intro F g hsub cg q hq hqge
  have h3 := (omega_pow_omega_add_three_le_copy_zero hsub cg).2.2
  have h34 : B + 3 < B + 4 := add_lt_add_right (by norm_num : (3 : O) < 4) B
  have hlt : B + 3 < g q :=
    h3.trans_lt (cg.1 (B + 3) (hsub (by simp [omegaPowOmegaBlock])) q hq (h34.trans_le hqge))
  rw [show (4 : O) = 3 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt hlt

/-- **Stage-1 Constancy up to `ω^ω + ω + 4`:** `ImageCore.next p = S_I` for all `p ≤ ω^ω + ω + 4`. -/
theorem next_eq_stageOneI_of_le_omega_pow_omega_add_four {p : O} (hp : p ≤ B + 4) :
    ImageCore.next p = stageOneI := by
  have hle_p : p ≤ stageOneI := hp.trans omega_pow_omega_add_four_le_stageOneI
  have hcp : (Set.Iio p).Countable :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) hle_p
  have h1 : ImageCore.next p ≤ stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.2.2 stageOneI hle_p
      (ImageCore.Covers.mono_left covers_omega_pow_omega_add_four_stageOneI hp)
  have h2 : stageOneI ≤ ImageCore.next p :=
    (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero).2.2.2 (ImageCore.next p)
      zero_le (ImageCore.Covers.mono_left (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.1 zero_le)
  exact le_antisymm h1 h2

/-- **Sharpened Least Failing Successor-Threshold on `I`:** if `S_I < C_I` (i.e. `¬ Covers S_I S_I`),
then there is a threshold `q` with `ω^ω + ω + 4 ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_omega_pow_omega_add_four_le_failing_threshold_of_not_covers_stageOneI
    (hfail : ¬ ImageCore.Covers stageOneI stageOneI) :
    ∃ q : O, B + 4 ≤ q ∧ q < stageOneI ∧
      ImageCore.Covers q stageOneI ∧ ¬ ImageCore.Covers (q + 1) stageOneI := by
  obtain ⟨q, _, hq_lt, hq_cov, hq_not⟩ :=
    exists_omega_pow_omega_le_failing_threshold_of_not_covers_stageOneI hfail
  have hle : B + 4 ≤ q := by
    by_contra hlt
    have hsucc_le : q + 1 ≤ B + 4 := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (not_le.mp hlt)
    exact hq_not (ImageCore.Covers.mono_left covers_omega_pow_omega_add_four_stageOneI hsucc_le)
  exact ⟨q, hle, hq_lt, hq_cov, hq_not⟩

end StageOneCoverage

/-! ### 6. `R1Calculator` kernel checks at `ω^ω` and `ω^ω + ω` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaAdd4 : ONote := ONote.oadd oOne 1 oFour
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaAddOmega : ONote := ONote.oadd oOmega 1 oOmega
private def oOmegaPowOmegaAddOmegaAdd1 : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaAddOmegaAdd2 : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaAddOmegaAdd3 : ONote := ONote.oadd oOmega 1 oOmegaAdd3
private def oOmegaPowOmegaAddOmegaAdd4 : ONote := ONote.oadd oOmega 1 oOmegaAdd4

/-- Kernel-verified `R1Calculator` checks at `ω^ω` and `ω^ω + ω`:
- pure `R₁` has `endpoint (ω^ω) = ω^ω + ω + 1` (`intervalCheck` true at `+ω+1`, false at `+ω+2`, `+ω+3`, `+ω+4`),
  whereas `SubtleOmega.Fact` skips `+ω+2` and reaches `+ω+3` via `[ω^ω, ω^ω + ω + 2, ω^ω + ω + 3]`;
- pure `R₁` has `endpoint (ω^ω + ω) = ω^ω + ω + 1` (`intervalCheck` true at `+ω+1`, false at `+ω+2`, `+ω+3`, `+ω+4`),
  whereas `SubtleOmega.Fact` skips `+ω+1` and `+ω+2` and reaches `+ω+3` via `[ω^ω + ω, ω^ω + ω + 2, ω^ω + ω + 3]`. -/
theorem r1check_omegaPowOmega_and_addOmega :
    endpoint oOmegaPowOmega = oOmegaPowOmegaAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd3, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd4, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaAddOmega = oOmegaPowOmegaAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmegaAddOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAddOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmegaAddOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd3, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmegaAddOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd4, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega

#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.nontrivial_fact_lt_omega_pow_omega_lt_add_omega
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.no_shared_target_below_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.not_fact_omega_pow_omega_last_eq_add_omega
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_last_add_omega_add_one_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_add_omega_valid
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_add_omega_triple
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.not_fact_omega_pow_omega_last_add_omega_add_two
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.not_fact_add_omega_last_add_omega_add_two
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_add_omega_three_valid
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_add_omega_three_triple
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_add_omega_three_valid
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_add_omega_three_triple
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_last_le_add_omega_three
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_add_omega_last_le_add_omega_three
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_last_add_omega_add_three_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_omega_pow_omega_complete_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.fact_add_omega_complete_classify
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.noCrossing_omega_pow_omega_add_omega_four
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.first_shared_head_roof
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.omega_pow_omega_add_three_le_copy_zero
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.omega_pow_omega_add_three_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.omega_pow_omega_add_four_le_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.covers_omega_pow_omega_add_four_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.next_eq_stageOneI_of_le_omega_pow_omega_add_four
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.exists_omega_pow_omega_add_four_le_failing_threshold_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega.r1check_omegaPowOmega_and_addOmega
