import LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
import LogicUnity.CrossRepo.Walls3CaseBElimination
import R1Calculator.Correctness

/-!
# Universal `ω^ω` Exponential Closure of `PosMinSet`, `MaxIsoCoreN`, `IsoCoreN`, `prevWallSup`, and Branch-1 `IsLeastOutsideIsoCore` (`WALLS3`)

Target: `ROADMAP.md` Queue 2 (`WALLS3`: `HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only; compiles directly against repo HEAD):

1. **General Cofinal Limit-Reach Theorem (`rows1_limit_of_isLimitOfHardWalls_min1_reach`):**
   For every `1 ≤ level`, every pure presentation `presents (· ≤ level) false rows`, and EVERY
   limit of hard walls `M` (`IsLimitOfHardWalls rows M`), if `Min1 (rows 1)` ordinals `κ` with
   `κ + ρ < M` and `rows 1 κ (κ + ρ)` occur cofinally below `M`, then `∀ d ≤ ρ + 1, rows 1 M (M + d)`.
   This strictly generalizes `Walls3MulOmegaPowOmega.rows1_limit_of_min1_reach_N` from `M = H * ω`
   to arbitrary limits of hard walls `M`.
   Immediate corollary (`omega_succ_mem_maxIsoCoreN`): in every pure `R_level` (`1 ≤ level`),
   `rows 1 ω (ω + 1)`, `IsominimalN rows level {ω, ω + 1}`, `ω ∈ IsoCoreN rows level`,
   `ω + 1 ∈ MaxIsoCoreN rows level`, and `ω + 1 ∈ PosMinSet rows level`.

2. **Universal `H · ω^(k + 1)` Exponential Tower for Any Positive Root-Absorbing Hard Wall `H`
   (`root_absorb_omega_pow_tower`, `root_absorb_omega_pow_maxIsoCoreN`):**
   For every `1 ≤ level` and every positive root-absorbing hard wall `H ∈ PosMinSet rows level`
   (`0 < H`, `root (rows 1) H + H = H`), setting `M_k := H * ω^(k + 1)` and `r_k := H + (k + 1)`:
   for every `k : ℕ`:
   - `IsLimitOfHardWalls rows M_k` and `Min1 (rows 1) M_k`,
   - `rows 1 M_k (M_k + r_k)`,
   - `M_k` is the **exact least** `Min1 (rows 1)` ordinal satisfying `rows 1 M (M + r_k)`,
   - `M_k + r_k ∈ PosMinSet rows level`, `HardWall rows (M_k + r_k)`, and `IsLh (rows 1) M_k (M_k + r_k)`.
   If moreover `H ∈ MaxIsoCoreN rows level`, then for every `k : ℕ`:
   - `M_k ∈ IsoCoreN rows level`, `M_k + r_k ∈ MaxIsoCoreN rows level`, and
     `∀ u ∈ IsoCoreN rows level, M_k + u ∈ IsoCoreN rows level`.

3. **Universal `H · ω^ω` Limit Closure (`mul_omega_pow_omega_lift_posMinSet`,
   `mul_omega_pow_omega_lift_maxIsoCoreN`):**
   Under the same hypotheses, at the limit `M_ω := H * ω^ω`:
   - `IsLimitOfHardWalls rows M_ω`, `Min1 (rows 1) M_ω`, and `rows 1 M_ω (M_ω + H + ω + 1)`,
   - `M_ω` is the **exact least** `Min1 (rows 1)` ordinal satisfying `rows 1 M (M + H + ω + 1)`,
   - `M_ω + H + ω + 1 ∈ PosMinSet rows level`, `HardWall rows (M_ω + H + ω + 1)`, and
     `IsLh (rows 1) M_ω (M_ω + H + ω + 1)`.
   If moreover `H ∈ MaxIsoCoreN rows level`, then:
   - `M_ω ∈ IsoCoreN rows level`, `M_ω + H + ω + 1 ∈ MaxIsoCoreN rows level`, and
     `∀ u ∈ IsoCoreN rows level, M_ω + u ∈ IsoCoreN rows level`.

4. **Universal `H · ω^ω` Strict Closure of `prevWallSup rows H₀` and Branch-1 `IsLeastOutsideIsoCore`:**
   - `leastNonPosWall_root_closed_mul_omega_pow_omega`: for every `IsLeastNonPosWall rows level H₀`
     (`1 ≤ level`) with `δ := prevWallSup rows H₀`, every positive root-absorbing hard wall `H < δ`
     satisfies **`H * ω^ω < δ`** and **`H * ω^ω + H + ω + 1 < δ`** (strictly ruling out `δ = H * ω^ω`).
   - `leastOutside_closed_mul_omega_pow_omega_of_min1`: for every `IsLeastOutsideIsoCore rows level α₀`
     with `Min1 (rows 1) α₀`, every positive root-absorbing `H ∈ MaxIsoCoreN rows level` with `H < α₀`
     satisfies **`H * ω^ω < α₀`** and **`H * ω^ω + H + ω + 1 < α₀`**.

5. **Concrete 5-Point `3`-Isominimal Limit Witness at `T · ω^ω` in Pure `R₃`:**
   For the first proper `R 3`-pair `(a₀, T)` (`RowTargetsAbove R 3 T`, `a₀` least for `T`), the
   explicit 5-point set `{T * ω^ω, T * ω^ω + a₀, T * ω^ω + T, T * ω^ω + T + ω, T * ω^ω + T + ω + 1}`
   is `3`-isominimal, placing `T * ω^ω ∈ IsoCoreN R 3`, `T * ω^ω + T + ω + 1 ∈ MaxIsoCoreN R 3`, and
   `∀ u ∈ IsoCoreN R 3, T * ω^ω + u ∈ IsoCoreN R 3`.

6. **`R1Calculator` `< ε₀` Verification (`by decide`)** at `ω`, `ω²`, `ω³`, `ω^ω`, and `ω^ω + ω + 1`.
-/

namespace LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open LogicUnity.CrossRepo.Walls3MaxIsoCoreLift
open LogicUnity.CrossRepo.Walls3CaseBElimination
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_trans_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hkl : k ≤ level)
    {a b c : O} (h1 : rows k a b) (h2 : rows k b c) : rows k a c :=
  Proofs.N61.presented_row_trans hR hkl h1 h2

private lemma rows_down_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ level)
    {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma rows_between1_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR hl hab hbc hac

private lemma hardWall_not_rows_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_p hR hk1 hkl h)

private lemma posMinSet_subset_hardWall {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : H ∈ PosMinSet rows level) : HardWall rows H :=
  signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet rows level hH)

private lemma min1_of_isLimitOfHardWalls {rows : Rows} {M : O}
    (hM : IsLimitOfHardWalls rows M) : Min1 (rows 1) M := by
  intro u hu hr
  obtain ⟨W, huW, hWM, hW⟩ := hM.2 u hu
  exact hW u huW.le M hWM hr

private lemma sub_lt_of_lt_add_p {a b c : O} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  have h : a + (b - a) < a + c := by rwa [Ordinal.add_sub_cancel_of_le hab]
  exact (add_lt_add_iff_left a).1 h

private lemma lt_add_pos_p (a : O) {b : O} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb

/-! ### Section 1: General Cofinal Limit-Reach Theorem and `ω + 1 ∈ MaxIsoCoreN` -/

section GeneralCofinalLimitReach

variable {level : ℕ} {rows : Rows}

/-- **General Cofinal Limit-Reach Theorem (`rows1_limit_of_isLimitOfHardWalls_min1_reach`):**
In any pure `presents (· ≤ level) false rows` (`1 ≤ level`), for ANY limit of hard walls `M`
(`IsLimitOfHardWalls rows M`) and any `ρ : O`: if above every `B < M` there exists a `Min1 (rows 1)`
ordinal `κ` with `B < κ`, `κ + ρ < M`, and `rows 1 κ (κ + ρ)`, then
`∀ d ≤ ρ + 1, rows 1 M (M + d)`. -/
theorem rows1_limit_of_isLimitOfHardWalls_min1_reach
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {M ρ : O} (hM_lim : IsLimitOfHardWalls rows M)
    (hκ : ∀ B < M, ∃ κ : O,
      B < κ ∧ κ + ρ < M ∧ Min1 (rows 1) κ ∧ rows 1 κ (κ + ρ)) :
    ∀ d : O, d ≤ ρ + 1 → rows 1 M (M + d) := by
  have L := rowOneLaws_N hR hl
  have hM_min1 : Min1 (rows 1) M := min1_of_isLimitOfHardWalls hM_lim
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
  intro hd
  rcases eq_zero_or_pos d with rfl | hdpos
  · simpa using L.refl M
  · by_cases hsucc : ∃ c : O, d = c + 1
    · rcases hsucc with ⟨c, rfl⟩
      have hc_le_ρ : c ≤ ρ := by
        have h1 : c + 1 ≤ ρ + 1 := hd
        exact Order.succ_le_succ_iff.1 (by simpa [Order.succ_eq_add_one] using h1)
      have hIH : ∀ b : O, b ≤ c → rows 1 M (M + b) := fun b hb =>
        ih b (hb.trans_lt (lt_add_pos_p c zero_lt_one)) (hb.trans (hc_le_ρ.trans le_self_add))
      rw [hR.2 1 (by decide : 0 < 1) hl]
      refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
      cases blocks with
      | nil => simp [sigma]
      | cons m rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          constructor
          · rintro ⟨x, hx, hnot⟩
            exact ⟨x, fun t => (hx t).trans_le le_self_add, hnot⟩
          · rintro ⟨x, hx, hnot⟩
            let S : Finset O :=
              (Finset.univ.image (fun i : Fin n => v i.val)) ∪
              ((Finset.univ.filter (fun t : Fin m => x t < M)).image x)
            have hS_lt : ∀ y ∈ S, y < M := by
              intro y hy
              rcases Finset.mem_union.1 hy with hy1 | hy2
              · rcases Finset.mem_image.1 hy1 with ⟨i, _, rfl⟩
                exact hv i.val i.isLt
              · rcases Finset.mem_image.1 hy2 with ⟨t, ht, rfl⟩
                exact (Finset.mem_filter.1 ht).2
            let B : O := if hne : S.Nonempty then S.max' hne else 0
            have hB_lt : B < M := by
              by_cases hne : S.Nonempty
              · simp only [B, hne, ↓reduceDIte]
                exact (Finset.max'_lt_iff S hne).2 hS_lt
              · simp only [B, hne, ↓reduceDIte]
                exact hM_lim.1
            have hS_le_B : ∀ y ∈ S, y ≤ B := by
              intro y hy
              have hne : S.Nonempty := ⟨y, hy⟩
              simp only [B, hne, ↓reduceDIte]
              exact Finset.le_max' S y hy
            obtain ⟨W, hBW, hWM, hW_hw⟩ := hM_lim.2 B hB_lt
            have hv_lt_W : ∀ i < n, v i < W := fun i hi =>
              (hS_le_B (v i) (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin n))))).trans_lt hBW
            have hx_lt_W : ∀ t : Fin m, x t < M → x t < W := fun t hlt =>
              (hS_le_B (x t) (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ t, hlt⟩)))).trans_lt hBW
            obtain ⟨κ, hW_lt_κ, hκρ_lt_M, hκ_min1, hκ_reach⟩ := hκ W hWM
            let x' : Fin m → O := fun t => if x t < M then x t else κ + (x t - M)
            have hx'_lt : ∀ t : Fin m, x' t < M := fun t => by
              by_cases hlt : x t < M
              · simp [x', hlt]
              · simp only [x', hlt, if_false]
                have hge : M ≤ x t := not_lt.1 hlt
                have hsub_lt : x t - M < c + 1 := sub_lt_of_lt_add_p hge (hx t)
                have hsub_le : x t - M ≤ ρ :=
                  (Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hsub_lt)).trans hc_le_ρ
                exact ((add_le_add_iff_left κ).2 hsub_le).trans_lt hκρ_lt_M
            refine ⟨x', hx'_lt, fun hev' => hnot ?_⟩
            have hST : SameTypeN rows level (m + n) (push m x v) (push m x' v) := by
              let w := push m x v
              let w' := push m x' v
              have hw_low : ∀ i < m + n, w i < M → w i < W ∧ w' i = w i := by
                intro i hi hlt
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hlt ⊢
                  exact ⟨hx_lt_W ⟨i, hm⟩ hlt, by simp [x', hlt]⟩
                · simp only [w, w', push, hm, ↓reduceDIte]
                  exact ⟨hv_lt_W (i - m) (by omega), trivial⟩
              have hw_high : ∀ i < m + n, M ≤ w i →
                  w i - M ≤ c ∧ w' i = κ + (w i - M) := by
                intro i hi hge
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hge ⊢
                  have hsub_lt : x ⟨i, hm⟩ - M < c + 1 := sub_lt_of_lt_add_p hge (hx ⟨i, hm⟩)
                  exact ⟨Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hsub_lt),
                    by simp [x', not_lt_of_ge hge]⟩
                · exfalso
                  simp only [w, push, hm, ↓reduceDIte] at hge
                  exact not_lt_of_ge hge (hv (i - m) (by omega))
              intro i hi j hj
              change (w i ≤ w j ↔ w' i ≤ w' j) ∧
                ∀ k, 1 ≤ k → k ≤ level → (rows k (w i) (w j) ↔ rows k (w' i) (w' j))
              by_cases hLi : w i < M <;> by_cases hLj : w j < M
              · obtain ⟨_, hwi'⟩ := hw_low i hi hLi
                obtain ⟨_, hwj'⟩ := hw_low j hj hLj
                rw [hwi', hwj']; exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
              · obtain ⟨hwiW, hwi'⟩ := hw_low i hi hLi
                obtain ⟨_, hwj'⟩ := hw_high j hj (not_lt.1 hLj)
                have hlt_ij : w i < w j := hLi.trans_le (not_lt.1 hLj)
                have hW_lt_wj' : W < w' j := by
                  rw [hwj']; exact hW_lt_κ.trans_le le_self_add
                have hlt_ij' : w' i < w' j := (hwi'.symm ▸ hwiW).trans hW_lt_wj'
                refine ⟨iff_of_true hlt_ij.le hlt_ij'.le, fun r hr1 hrl => ?_⟩
                exact iff_of_false
                  (hardWall_not_rows_p hR hl hW_hw hr1 hrl hwiW.le (hWM.trans_le (not_lt.1 hLj)))
                  (hardWall_not_rows_p hR hl hW_hw hr1 hrl (hwi'.symm ▸ hwiW.le) hW_lt_wj')
              · obtain ⟨_, hwi'⟩ := hw_high i hi (not_lt.1 hLi)
                obtain ⟨hwjW, hwj'⟩ := hw_low j hj hLj
                have hlt_ji : w j < w i := hLj.trans_le (not_lt.1 hLi)
                have hlt_ji' : w' j < w' i :=
                  (hwj'.symm ▸ hwjW).trans (hwi'.symm ▸ hW_lt_κ.trans_le le_self_add)
                exact ⟨iff_of_false (not_le_of_gt hlt_ji) (not_le_of_gt hlt_ji'),
                  fun r hr1 hrl => iff_of_false
                    (fun h => not_le_of_gt hlt_ji (rows_le_p hR hrl h))
                    (fun h => not_le_of_gt hlt_ji' (rows_le_p hR hrl h))⟩
              · have hgei : M ≤ w i := not_lt.1 hLi
                have hgej : M ≤ w j := not_lt.1 hLj
                obtain ⟨hai_le, hwi'⟩ := hw_high i hi hgei
                obtain ⟨haj_le, hwj'⟩ := hw_high j hj hgej
                let ai := w i - M
                let aj := w j - M
                have hwi_eq : w i = M + ai := (Ordinal.add_sub_cancel_of_le hgei).symm
                have hwj_eq : w j = M + aj := (Ordinal.add_sub_cancel_of_le hgej).symm
                rw [hwi_eq, hwj_eq, hwi', hwj']
                refine ⟨by rw [add_le_add_iff_left, add_le_add_iff_left], fun r hr1 hrl => ?_⟩
                rcases lt_trichotomy ai aj with hlt | heq | hgt
                · rcases eq_zero_or_pos ai with hai0 | hai_pos
                  · change rows r (M + ai) (M + aj) ↔ rows r (κ + ai) (κ + aj)
                    rw [hai0, add_zero, add_zero]
                    rcases eq_or_lt_of_le hr1 with rfl | hr2
                    · have h1_left : rows 1 M (M + aj) := hIH aj haj_le
                      have h1_right : rows 1 κ (κ + aj) :=
                        L.between hκ_reach le_self_add
                          ((add_le_add_iff_left κ).2 (haj_le.trans hc_le_ρ))
                      exact iff_of_true h1_left h1_right
                    · exact iff_of_false
                        (min1_not_rows_ge_two_N hR hl hM_min1 hr2 hrl (lt_add_pos_p M (hai0 ▸ hlt)))
                        (min1_not_rows_ge_two_N hR hl hκ_min1 hr2 hrl (lt_add_pos_p κ (hai0 ▸ hlt)))
                  · rw [min1_shift_iff_N hR hl hM_min1 aj ai hai_pos hlt.le r hr1 hrl,
                        min1_shift_iff_N hR hl hκ_min1 aj ai hai_pos hlt.le r hr1 hrl]
                · change rows r (M + ai) (M + aj) ↔ rows r (κ + ai) (κ + aj)
                  rw [heq]
                  exact iff_of_true (rows_refl_p hR hr1 hrl _) (rows_refl_p hR hr1 hrl _)
                · exact iff_of_false
                    (fun h => not_lt_of_ge (rows_le_p hR hrl h) ((add_lt_add_iff_left M).2 hgt))
                    (fun h => not_lt_of_ge (rows_le_p hR hrl h) ((add_lt_add_iff_left κ).2 hgt))
            exact (eval_congrN hR p (m + n) (push m x v) (push m x' v)
              (by simpa [List.sum_cons, List.sum_nil] using hs) hST).2 hev'
    · refine rowOne_right_at_limit hR hl (lt_add_pos_p M hdpos) ?_ fun z hz1 hz2 => ?_
      · intro p hp
        by_cases hp0 : p < M
        · exact ⟨M, lt_add_pos_p M hdpos, hp0⟩
        · have hp_ge : M ≤ p := not_lt.1 hp0
          have hsub_lt : p - M < d := sub_lt_of_lt_add_p hp_ge hp
          have hsucc_lt : (p - M) + 1 < d := by
            have hle : (p - M) + 1 ≤ d := by
              simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hsub_lt
            exact lt_of_le_of_ne hle fun heq => hsucc ⟨p - M, heq.symm⟩
          refine ⟨M + ((p - M) + 1), (add_lt_add_iff_left M).2 hsucc_lt, ?_⟩
          calc p = M + (p - M) := (Ordinal.add_sub_cancel_of_le hp_ge).symm
            _ < M + ((p - M) + 1) := (add_lt_add_iff_left M).2 (lt_add_pos_p (p - M) zero_lt_one)
      · have hsub_lt : z - M < d := sub_lt_of_lt_add_p hz1 hz2
        rw [← Ordinal.add_sub_cancel_of_le hz1]
        exact ih (z - M) hsub_lt (hsub_lt.le.trans hd)

/-- Every natural number `k : ℕ` is a hard wall in every pure `presents (· ≤ level) false rows` (`1 ≤ level`). -/
theorem hardWall_nat_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) (k : ℕ) :
    HardWall rows (k : O) := by
  have h1 := hardWall_mul_nat hR hl (hardWall_one_N hR hl) k
  simpa [one_mul] using h1

/-- `ω` is a limit of hard walls in every pure `presents (· ≤ level) false rows` (`1 ≤ level`). -/
theorem isLimitOfHardWalls_omega_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    IsLimitOfHardWalls rows ω := by
  refine ⟨Ordinal.omega0_pos, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hy
  refine ⟨((k + 1 : ℕ) : O), ?_, Ordinal.natCast_lt_omega0 (k + 1), hardWall_nat_N hR hl (k + 1)⟩
  rw [hk]; exact_mod_cast Nat.lt_succ_self k

/-- In every pure `presents (· ≤ level) false rows` (`1 ≤ level`), `rows 1 ω (ω + 1)`,
`{ω, ω + 1}` is `level`-isominimal, `ω ∈ IsoCoreN rows level`, `ω + 1 ∈ MaxIsoCoreN rows level`,
`ω + 1 ∈ PosMinSet rows level`, and `HardWall rows (ω + 1)`. -/
theorem omega_succ_mem_maxIsoCoreN (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    rows 1 ω (ω + 1) ∧
    IsominimalN rows level {ω, ω + 1} ∧
    ω ∈ IsoCoreN rows level ∧
    ω + 1 ∈ MaxIsoCoreN rows level ∧
    ω + 1 ∈ PosMinSet rows level ∧
    HardWall rows (ω + 1) := by
  have hω_lim : IsLimitOfHardWalls rows ω := isLimitOfHardWalls_omega_N hR hl
  have hω_min1 : Min1 (rows 1) ω := min1_of_isLimitOfHardWalls hω_lim
  have hR1 : rows 1 ω (ω + 1) := by
    have h := rows1_limit_of_isLimitOfHardWalls_min1_reach hR hl hω_lim (ρ := 0) (fun B hB => by
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hB
      refine ⟨((k + 1 : ℕ) : O), ?_, ?_, ?_, ?_⟩
      · rw [hk]; exact_mod_cast Nat.lt_succ_self k
      · simpa using Ordinal.natCast_lt_omega0 (k + 1)
      · intro u hu hr
        have hu_le : u ≤ (k : O) := by
          have h1 : u < ((k : O) + 1) := by simpa [Nat.cast_succ] using hu
          exact Order.lt_add_one_iff.1 h1
        exact hardWall_nat_N hR hl k u hu_le ((k + 1 : ℕ) : O) (by exact_mod_cast Nat.lt_succ_self k) hr
      · simpa using rows_refl_p hR le_rfl hl ((k + 1 : ℕ) : O)) 1 (by simp)
    simpa using h
  have hleast : ∀ M' < ω, Min1 (rows 1) M' → ¬ rows 1 M' (M' + 1) := by
    intro M' hM' _ hr
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hM'
    rw [hk] at hr
    exact hardWall_nat_N hR hl k (k : O) le_rfl ((k : O) + 1) (lt_add_one _) hr
  have h1_max : (1 : O) ∈ MaxIsoCoreN rows level := by
    simpa using add_one_mem_maxIsoCoreN (zero_mem_maxIsoCoreN (rows := rows) (n := level))
  rcases h1_max with ⟨U, hU_ne, hU_iso, hU_max⟩
  have hLift := least_min1_reach_isominimalN hR hl hU_ne hU_iso hω_min1
    (hU_max ▸ zero_lt_one) (hU_max ▸ hR1) (hU_max ▸ hleast)
  have hW_iso : IsominimalN rows level {ω, ω + 1} := by
    intro f hf x hx
    have hR1f : rows 1 (f ω) (f (ω + 1)) :=
      hf.2 ω (by simp) (ω + 1) (by simp) 1 le_rfl hl hR1
    have hltf : f ω < f (ω + 1) := hf.1 ω (by simp) (ω + 1) (by simp) (lt_add_one ω)
    have hω_le_f : ω ≤ f ω := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hlt
      rw [hk] at hR1f hltf
      exact hardWall_nat_N hR hl k (k : O) le_rfl (f (ω + 1)) hltf hR1f
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hω_le_f
    · exact Order.add_one_le_of_lt (hω_le_f.trans_lt hltf)
  have hne2 : ({ω, ω + 1} : Finset O).Nonempty := Finset.insert_nonempty _ _
  have hmax2 : ({ω, ω + 1} : Finset O).max' hne2 = ω + 1 := by
    apply le_antisymm
    · refine Finset.max'_le _ hne2 _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (lt_add_one ω).le
      · exact le_rfl
    · exact Finset.le_max' _ _ (by simp)
  have hmax_mem : ω + 1 ∈ MaxIsoCoreN rows level := ⟨{ω, ω + 1}, hne2, hW_iso, hmax2⟩
  exact ⟨hR1, hW_iso, ⟨{ω, ω + 1}, by simp, hW_iso⟩, hmax_mem,
    maxIsoCoreN_subset_posMinSet hmax_mem,
    maxIsoCoreN_subset_hardWall hR hl hmax_mem⟩

end GeneralCofinalLimitReach

/-! ### Section 2: Universal `H · ω^(k + 1)` Exponential Tower for Positive Root-Absorbing Hard Walls -/

section OmegaPowTower

variable {level : ℕ} {rows : Rows}

private lemma mul_omega_eq_iSup_p {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩

private lemma ord_mul_two_p (x : O) : x * (2 : O) = x + x := by
  rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]

/-- Ordinal helper for EVERY positive `H : O` (without requiring `ω < H`) and every `k : ℕ`:
`(H * ω^(k + 1) + (H + (k + 1))) * ω = H * ω^(k + 2)`. -/
theorem hardWall_tower_mul_omega_eq_next {H : O} (hHpos : 0 < H) (k : ℕ) :
    (H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O))) * ω =
      H * ω ^ ((k + 2 : ℕ) : O) := by
  let M : O := H * ω ^ ((k + 1 : ℕ) : O)
  let r : O := H + ((k + 1 : ℕ) : O)
  have h1_le_H : (1 : O) ≤ H := Order.one_le_iff_pos.2 hHpos
  have hnat_le : ((k + 1 : ℕ) : O) ≤ H * ((k + 1 : ℕ) : O) := by
    simpa [one_mul] using mul_le_mul_left h1_le_H ((k + 1 : ℕ) : O)
  have hr_lt_Hω : r < H * ω := by
    have hle : r ≤ H * ((k + 2 : ℕ) : O) := by
      have hEq : H + H * ((k + 1 : ℕ) : O) = H * ((k + 2 : ℕ) : O) := by
        calc H + H * ((k + 1 : ℕ) : O)
            = H * (1 + ((k + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
          _ = H * (((1 + (k + 1) : ℕ) : O)) := by simp [Nat.cast_add]
          _ = H * ((k + 2 : ℕ) : O) := by rw [show 1 + (k + 1) = k + 2 by omega]
      rw [← hEq]
      exact add_le_add_right hnat_le H
    exact hle.trans_lt ((Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 (k + 2)))
  have hω_le_pow : ω ≤ ω ^ ((k + 1 : ℕ) : O) := by
    simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos (show (1 : O) ≤ ((k + 1 : ℕ) : O) by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hr_le_M : r ≤ M := hr_lt_Hω.le.trans (mul_le_mul_right hω_le_pow H)
  have h2ω : (2 : O) * ω = ω := by
    apply le_antisymm
    · rw [mul_omega_eq_iSup_p (by norm_num : (0 : O) < 2)]
      refine ciSup_le fun m => ?_
      have h : (2 : O) * (m : O) = ((2 * m : ℕ) : O) := by norm_cast
      rw [h]; exact (Ordinal.natCast_lt_omega0 (2 * m)).le
    · simpa [one_mul] using mul_le_mul_left (by norm_num : (1 : O) ≤ 2) ω
  have hpow_step : ω ^ ((k + 1 : ℕ) : O) * ω = ω ^ ((k + 2 : ℕ) : O) := by
    rw [← Ordinal.opow_succ, Order.succ_eq_add_one,
      show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.cast_succ]]
  apply le_antisymm
  · calc (M + r) * ω
        ≤ (M + M) * ω := mul_le_mul_left (add_le_add_right hr_le_M M) ω
      _ = (M * (2 : O)) * ω := by rw [ord_mul_two_p]
      _ = M * ((2 : O) * ω) := by rw [mul_assoc]
      _ = M * ω := by rw [h2ω]
      _ = H * (ω ^ ((k + 1 : ℕ) : O) * ω) := by simp [M, mul_assoc]
      _ = H * ω ^ ((k + 2 : ℕ) : O) := by rw [hpow_step]
  · calc H * ω ^ ((k + 2 : ℕ) : O)
        = H * (ω ^ ((k + 1 : ℕ) : O) * ω) := by rw [← hpow_step]
      _ = M * ω := by simp [M, mul_assoc]
      _ ≤ (M + r) * ω := mul_le_mul_left le_self_add ω

/-- If `H` is a hard wall with `H ∈ PosMinSet rows level` and `r ∈ PosMinSet rows level`, then
`H + r ∈ PosMinSet rows level`. -/
theorem hardWall_add_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H r : O} (hH_hw : HardWall rows H) (hH_pos : H ∈ PosMinSet rows level)
    (hr_pos : r ∈ PosMinSet rows level) :
    H + r ∈ PosMinSet rows level := by
  rcases eq_zero_or_pos r with rfl | hr0
  · simpa using hH_pos
  · obtain ⟨m1, D1, ⟨w1, hw1_sat, hw1_last⟩, hmin1⟩ := hH_pos
    obtain ⟨m2, D2, ⟨w2, hw2_sat, hw2_last⟩, hmin2⟩ := hr_pos
    let V1 : Finset O := Finset.univ.image w1
    let V2 : Finset O := Finset.univ.image w2
    let W : Finset O := V1 ∪ V2.image (H + ·)
    have hH_in_V1 : H ∈ V1 := Finset.mem_image.2 ⟨Fin.last m1, Finset.mem_univ _, hw1_last⟩
    have hr_in_V2 : r ∈ V2 := Finset.mem_image.2 ⟨Fin.last m2, Finset.mem_univ _, hw2_last⟩
    have hHr_in_W : H + r ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (H + ·) hr_in_V2)
    have hW_ne : W.Nonempty := ⟨H + r, hHr_in_W⟩
    have hW_max : W.max' hW_ne = H + r := by
      apply le_antisymm
      · refine Finset.max'_le W hW_ne (H + r) fun x hx => ?_
        rcases Finset.mem_union.1 hx with hx1 | hx2
        · rcases Finset.mem_image.1 hx1 with ⟨i, _, rfl⟩
          have hiH : w1 i ≤ H := hw1_last ▸ hw1_sat.1.monotone (Fin.le_last i)
          exact hiH.trans le_self_add
        · rcases Finset.mem_image.1 hx2 with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
          have hjr : w2 j ≤ r := hw2_last ▸ hw2_sat.1.monotone (Fin.le_last j)
          exact (add_le_add_iff_left H).2 hjr
      · exact Finset.le_max' W (H + r) hHr_in_W
    rw [← hW_max]
    apply max_mem_posMinSet_of_topMinimal hW_ne
    intro f hf
    rw [hW_max]
    have hfw1_sat : SatPos rows level m1 D1 (f ∘ w1) := by
      refine ⟨fun i j hij => hf.1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (hw1_sat.1 hij),
        fun i j r' hD => hf.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          (r'.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) r'.isLt (hw1_sat.2 i j r' hD)⟩
    have hH_le_fH : H ≤ f H := by
      simpa [Function.comp_apply, hw1_last] using hmin1 (f ∘ w1) hfw1_sat
    have hH_le_fHw2 : ∀ j : Fin (m2 + 1), H ≤ f (H + w2 j) := fun j => by
      rcases eq_zero_or_pos (w2 j) with h0 | hpos
      · simpa [h0] using hH_le_fH
      · exact hH_le_fH.trans (hf.1 H (Finset.mem_union_left _ hH_in_V1) (H + w2 j)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
          (lt_add_pos_p H hpos)).le
    let u2 : Fin (m2 + 1) → O := fun j => f (H + w2 j) - H
    have hu2_add : ∀ j : Fin (m2 + 1), H + u2 j = f (H + w2 j) :=
      fun j => Ordinal.add_sub_cancel_of_le (hH_le_fHw2 j)
    have hu2_sat : SatPos rows level m2 D2 u2 := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hlt : H + u2 i < H + u2 j := by
          rw [hu2_add i, hu2_add j]
          exact hf.1 (H + w2 i)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            (H + w2 j)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            ((add_lt_add_iff_left H).2 (hw2_sat.1 hij))
        exact (add_lt_add_iff_left H).1 hlt
      · intro i j r' hD
        have hrow : rows (r'.val + 1) (w2 i) (w2 j) := hw2_sat.2 i j r' hD
        have hle : w2 i ≤ w2 j := rows_le_p hR r'.isLt hrow
        have hHrow : rows (r'.val + 1) (H + w2 i) (H + w2 j) :=
          (shift_iff_N hR hl hH_hw (w2 j) (w2 i) hle (r'.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) r'.isLt).2 hrow
        have hfrow : rows (r'.val + 1) (f (H + w2 i)) (f (H + w2 j)) :=
          hf.2 (H + w2 i)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            (H + w2 j)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            (r'.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) r'.isLt hHrow
        rw [← hu2_add i, ← hu2_add j] at hfrow
        have hule : u2 i ≤ u2 j := (add_le_add_iff_left H).1 (rows_le_p hR r'.isLt hfrow)
        exact (shift_iff_N hR hl hH_hw (u2 j) (u2 i) hule (r'.val + 1) (Nat.succ_le_succ (Nat.zero_le _)) r'.isLt).1 hfrow
    have hr_le : r ≤ u2 (Fin.last m2) := hmin2 u2 hu2_sat
    calc H + r ≤ H + u2 (Fin.last m2) := (add_le_add_iff_left H).2 hr_le
      _ = f (H + w2 (Fin.last m2)) := hu2_add (Fin.last m2)
      _ = f (H + r) := by rw [hw2_last]

/-- Every natural number lies in `MaxIsoCoreN rows level` (hence in `PosMinSet rows level`). -/
theorem nat_mem_maxIsoCoreN (k : ℕ) : (k : O) ∈ MaxIsoCoreN rows level := by
  induction k with
  | zero => simpa using (zero_mem_maxIsoCoreN (rows := rows) (n := level))
  | succ k ih =>
    simpa [Nat.cast_succ] using add_one_mem_maxIsoCoreN ih

/-- For any hard wall `H ∈ PosMinSet rows level` and any `k : ℕ`, `H + k ∈ PosMinSet rows level`. -/
theorem hardWall_add_nat_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH_hw : HardWall rows H) (hH_pos : H ∈ PosMinSet rows level) (k : ℕ) :
    H + (k : O) ∈ PosMinSet rows level :=
  hardWall_add_posMinSet hR hl hH_hw hH_pos
    (maxIsoCoreN_subset_posMinSet (nat_mem_maxIsoCoreN k))

/-- `IsLimitOfHardWalls rows (H * ω)` for any positive hard wall `H`. -/
theorem isLimitOfHardWalls_mul_omega_N
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) (hHpos : 0 < H) :
    IsLimitOfHardWalls rows (H * ω) := by
  refine ⟨mul_pos hHpos Ordinal.omega0_pos, fun y hy => ?_⟩
  rw [mul_omega_eq_iSup_p hHpos] at hy
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hy
  refine ⟨H * (k : O), hk,
    (Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 k),
    hardWall_mul_nat hR hl hH k⟩

/-- **Universal `H · ω^(k + 1)` Exponential Tower Theorem (`root_absorb_omega_pow_tower`):**
For every `1 ≤ level`, every `presents (· ≤ level) false rows`, and every positive root-absorbing
hard wall `H ∈ PosMinSet rows level` (`0 < H`, `HardWall rows H`, `root (rows 1) H + H = H`),
for every `k : ℕ`, setting `M_k := H * ω^(k + 1)` and `r_k := H + (k + 1)`:
1. `IsLimitOfHardWalls rows M_k` and `Min1 (rows 1) M_k`,
2. `rows 1 M_k (M_k + r_k)`,
3. `M_k` is the exact least `Min1 (rows 1)` ordinal with `rows 1 M (M + r_k)`,
4. `M_k + r_k ∈ PosMinSet rows level`, `HardWall rows (M_k + r_k)`, and `IsLh (rows 1) M_k (M_k + r_k)`. -/
theorem root_absorb_omega_pow_tower
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hHpos : 0 < H) (hH_hw : HardWall rows H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_posMin : H ∈ PosMinSet rows level) (k : ℕ) :
    let M : O := H * ω ^ ((k + 1 : ℕ) : O)
    let r : O := H + ((k + 1 : ℕ) : O)
    IsLimitOfHardWalls rows M ∧
    Min1 (rows 1) M ∧
    rows 1 M (M + r) ∧
    (∀ M' < M, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r)) ∧
    M + r ∈ PosMinSet rows level ∧
    HardWall rows (M + r) ∧
    IsLh (rows 1) M (M + r) := by
  induction k with
  | zero =>
    dsimp only
    have hpow1 : H * ω ^ ((0 + 1 : ℕ) : O) = H * ω := by simp
    have hr1 : H + ((0 + 1 : ℕ) : O) = H + 1 := by simp
    rw [hpow1, hr1]
    have hLim : IsLimitOfHardWalls rows (H * ω) := isLimitOfHardWalls_mul_omega_N hR hl hH_hw hHpos
    have hMin1 : Min1 (rows 1) (H * ω) := min1_of_isLimitOfHardWalls hLim
    have hReach : rows 1 (H * ω) (H * ω + (H + 1)) :=
      rows1_mul_omega_add_self_add_one_of_root_absorb hR hl hH_hw hHpos hH_abs (H + 1) le_rfl
    have hLeast : ∀ M' < H * ω, Min1 (rows 1) M' → ¬ rows 1 M' (M' + (H + 1)) := by
      intro M' hM'_lt _ hM'_reach
      rw [mul_omega_eq_iSup_p hHpos] at hM'_lt
      obtain ⟨m0, hm0⟩ := Ordinal.lt_iSup_iff.1 hM'_lt
      let j0 : ℕ := Nat.find (⟨m0, hm0⟩ : ∃ m : ℕ, M' < H * (m : O))
      have hj0_lt : M' < H * (j0 : O) := Nat.find_spec (⟨m0, hm0⟩ : ∃ m : ℕ, M' < H * (m : O))
      have hj0_ne : j0 ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero, mul_zero] at hj0_lt
        exact (zero_le : 0 ≤ M').not_gt hj0_lt
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
      have hj_le : H * (j : O) ≤ M' := by
        by_contra hlt
        push Not at hlt
        have hle := Nat.find_min' (⟨m0, hm0⟩ : ∃ m : ℕ, M' < H * (m : O)) hlt
        omega
      have hj1_lt : M' < H * ((j + 1 : ℕ) : O) := by rw [hj] at hj0_lt; simpa using hj0_lt
      have hHW_j1 : HardWall rows (H * ((j + 1 : ℕ) : O)) := hardWall_mul_nat hR hl hH_hw (j + 1)
      have hgt : H * ((j + 1 : ℕ) : O) < M' + (H + 1) := by
        have hEq : H * ((j + 1 : ℕ) : O) = H * (j : O) + H := by
          rw [Nat.cast_succ, mul_add, mul_one]
        rw [hEq, ← add_assoc]
        exact (add_le_add_left hj_le H).trans_lt (lt_add_one (M' + H))
      exact hHW_j1 M' hj1_lt.le (M' + (H + 1)) hgt hM'_reach
    have hLift := mul_omega_lift_posMinSet_of_root_absorb hR hl hHpos hH_hw hH_abs hH_posMin
    have hEqTop : H * (ω + 1) + 1 = H * ω + (H + 1) := by
      rw [mul_add, mul_one, add_assoc]
    rw [hEqTop] at hLift
    exact ⟨hLim, hMin1, hReach, hLeast, hLift.1, hLift.2.1, hLift.2.2⟩
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨hLim_k, hMin1_k, hReach_k, hLeast_k, hPos_k, hHW_k, hIsLh_k⟩ := ih
    set M_k : O := H * ω ^ ((k + 1 : ℕ) : O)
    set r_k : O := H + ((k + 1 : ℕ) : O)
    set W_k : O := M_k + r_k
    set M_next : O := H * ω ^ ((k + 2 : ℕ) : O)
    set r_next : O := H + ((k + 2 : ℕ) : O)
    have hr_next_eq : r_next = r_k + 1 := by
      simp only [r_next, r_k, add_assoc]
      congr 1
    have hWk_pos : 0 < W_k := (hHpos.trans_le le_self_add).trans_le le_add_self
    have hMnext_eq : W_k * ω = M_next := hardWall_tower_mul_omega_eq_next hHpos k
    have hLim_next : IsLimitOfHardWalls rows M_next := by
      rw [← hMnext_eq]
      exact isLimitOfHardWalls_mul_omega_N hR hl hHW_k hWk_pos
    have hMin1_next : Min1 (rows 1) M_next := min1_of_isLimitOfHardWalls hLim_next
    have hReach_next : rows 1 M_next (M_next + r_next) := by
      rw [hr_next_eq]
      refine rows1_limit_of_min1_reach_N hR hl hHW_k hWk_pos hMnext_eq.symm ?_ (r_k + 1) le_rfl
      intro K
      let κ : O := W_k * ((K + 1 : ℕ) : O) + M_k
      have hHW_K1 : HardWall rows (W_k * ((K + 1 : ℕ) : O)) :=
        hardWall_mul_nat hR hl hHW_k (K + 1)
      have hMk_pos : 0 < M_k :=
        mul_pos hHpos (Ordinal.opow_pos _ Ordinal.omega0_pos)
      have hlt1 : W_k * (K : O) < κ := by
        have h1 : W_k * (K : O) < W_k * ((K + 1 : ℕ) : O) :=
          (Ordinal.isNormal_mul_right hWk_pos).strictMono (by exact_mod_cast Nat.lt_succ_self K)
        exact h1.trans (lt_add_pos_p _ hMk_pos)
      have hlt2 : κ + r_k < M_next := by
        have hEq : κ + r_k = W_k * ((K + 2 : ℕ) : O) := by
          calc W_k * ((K + 1 : ℕ) : O) + M_k + r_k
              = W_k * ((K + 1 : ℕ) : O) + W_k := by rw [add_assoc]
            _ = W_k * (((K + 1 : ℕ) : O) + 1) := by rw [mul_add, mul_one]
            _ = W_k * ((K + 2 : ℕ) : O) := by
                congr 1
        rw [hEq, ← hMnext_eq]
        exact (Ordinal.isNormal_mul_right hWk_pos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))
      have hκ_min1 : Min1 (rows 1) κ := by
        intro u hu hru
        by_cases hu_le : u ≤ W_k * ((K + 1 : ℕ) : O)
        · exact hHW_K1 u hu_le κ (lt_add_pos_p _ hMk_pos) hru
        · push Not at hu_le
          let u' : O := u - W_k * ((K + 1 : ℕ) : O)
          have hu_eq : W_k * ((K + 1 : ℕ) : O) + u' = u := Ordinal.add_sub_cancel_of_le hu_le.le
          have hu'_lt : u' < M_k := by
            rw [← hu_eq] at hu
            exact (add_lt_add_iff_left _).1 hu
          have hru' : rows 1 u' M_k :=
            (shift_iff_N hR hl hHW_K1 M_k u' hu'_lt.le 1 le_rfl hl).1 (hu_eq.symm ▸ hru)
          exact hMin1_k u' hu'_lt hru'
      have hκ_reach : rows 1 κ (κ + r_k) := by
        rw [add_assoc]
        exact (shift_iff_N hR hl hHW_K1 (M_k + r_k) M_k le_self_add 1 le_rfl hl).2 hReach_k
      exact ⟨κ, hlt1, hlt2, hκ_min1, hκ_reach⟩
    have hLeast_next : ∀ M' < M_next, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r_next) := by
      intro M' hM'_lt hM'_min1 hM'_reach
      rw [← hMnext_eq, mul_omega_eq_iSup_p hWk_pos] at hM'_lt
      obtain ⟨m0, hm0⟩ := Ordinal.lt_iSup_iff.1 hM'_lt
      let j0 : ℕ := Nat.find (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O))
      have hj0_lt : M' < W_k * (j0 : O) := Nat.find_spec (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O))
      have hj0_ne : j0 ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero, mul_zero] at hj0_lt
        exact (zero_le : 0 ≤ M').not_gt hj0_lt
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
      have hj_le : W_k * (j : O) ≤ M' := by
        by_contra hlt
        push Not at hlt
        have hle := Nat.find_min' (⟨m0, hm0⟩ : ∃ m : ℕ, M' < W_k * (m : O)) hlt
        omega
      have hj1_lt : M' < W_k * ((j + 1 : ℕ) : O) := by rw [hj] at hj0_lt; simpa using hj0_lt
      have hHW_j : HardWall rows (W_k * (j : O)) := hardWall_mul_nat hR hl hHW_k j
      have hHW_j1 : HardWall rows (W_k * ((j + 1 : ℕ) : O)) := hardWall_mul_nat hR hl hHW_k (j + 1)
      have htop_le : M' + r_next ≤ W_k * ((j + 1 : ℕ) : O) := by
        by_contra hgt
        push Not at hgt
        exact hHW_j1 M' hj1_lt.le (M' + r_next) hgt hM'_reach
      let M'' : O := M' - W_k * (j : O)
      have hM'_eq : W_k * (j : O) + M'' = M' := Ordinal.add_sub_cancel_of_le hj_le
      rcases eq_zero_or_pos M'' with hM''0 | hM''_pos
      · have hM'_eq_j : M' = W_k * (j : O) := by rw [← hM'_eq, hM''0, add_zero]
        rw [hM'_eq_j] at hM'_reach
        exact hHW_j (W_k * (j : O)) le_rfl (W_k * (j : O) + r_next)
          (lt_add_pos_p _ (hHpos.trans_le le_self_add)) hM'_reach
      · rcases lt_or_ge M'' M_k with hlt_Mk | hge_Mk
        · have hM''_min1 : Min1 (rows 1) M'' := by
            intro u hu hru
            have hru' : rows 1 (W_k * (j : O) + u) M' := by
              rw [← hM'_eq]
              exact (shift_iff_N hR hl hHW_j M'' u hu.le 1 le_rfl hl).2 hru
            exact hM'_min1 (W_k * (j : O) + u)
              (hM'_eq ▸ (add_lt_add_iff_left _).2 hu) hru'
          have hM''_reach : rows 1 M'' (M'' + r_next) := by
            have h1 : rows 1 (W_k * (j : O) + M'') (W_k * (j : O) + (M'' + r_next)) := by
              rw [← add_assoc, hM'_eq]; exact hM'_reach
            exact (shift_iff_N hR hl hHW_j (M'' + r_next) M'' le_self_add 1 le_rfl hl).1 h1
          have hM''_reach_k : rows 1 M'' (M'' + r_k) :=
            rows_between1_p hR hl le_self_add
              ((add_le_add_iff_left M'').2 (hr_next_eq ▸ (lt_add_one r_k).le)) hM''_reach
          exact hLeast_k M'' hlt_Mk hM''_min1 hM''_reach_k
        · have hgt : W_k * ((j + 1 : ℕ) : O) < M' + r_next := by
            have hEq : W_k * ((j + 1 : ℕ) : O) = W_k * (j : O) + (M_k + r_k) := by
              rw [Nat.cast_succ, mul_add, mul_one]
            rw [hEq, ← hM'_eq, add_assoc, hr_next_eq, ← add_assoc M'']
            exact (add_lt_add_iff_left _).2
              ((add_le_add_left hge_Mk r_k).trans_lt (lt_add_one (M'' + r_k)))
          exact hgt.not_ge htop_le
    have hr_next_posMin : r_next ∈ PosMinSet rows level :=
      hardWall_add_nat_posMinSet hR hl hH_hw hH_posMin (k + 2)
    have hr_next_pos : 0 < r_next := hHpos.trans_le le_self_add
    have hPos_next : M_next + r_next ∈ PosMinSet rows level :=
      least_min1_reach_posMinSet hR hl hMin1_next hr_next_pos hReach_next hLeast_next hr_next_posMin
    have hHW_next : HardWall rows (M_next + r_next) :=
      posMinSet_subset_hardWall hR hl hPos_next
    have hIsLh_next : IsLh (rows 1) M_next (M_next + r_next) := by
      refine ⟨hReach_next, fun y hy => ?_⟩
      by_contra hgt
      push Not at hgt
      exact hHW_next M_next le_self_add y hgt hy
    exact ⟨hLim_next, hMin1_next, hReach_next, hLeast_next, hPos_next, hHW_next, hIsLh_next⟩

end OmegaPowTower

/-! ### Section 3: Universal `H · ω^ω` Limit Closure for `PosMinSet`, `MaxIsoCoreN`, and `IsoCoreN` -/

section OmegaPowOmegaLimit

variable {level : ℕ} {rows : Rows}

/-- Lifting `root_absorb_omega_pow_tower` to `MaxIsoCoreN` and `IsoCoreN` for every `k : ℕ`. -/
theorem root_absorb_omega_pow_maxIsoCoreN
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hHpos : 0 < H) (hH_abs : root (rows 1) H + H = H)
    (hH_max : H ∈ MaxIsoCoreN rows level) (k : ℕ) :
    let M : O := H * ω ^ ((k + 1 : ℕ) : O)
    let r : O := H + ((k + 1 : ℕ) : O)
    M ∈ IsoCoreN rows level ∧
    M + r ∈ MaxIsoCoreN rows level ∧
    ∀ u ∈ IsoCoreN rows level, M + u ∈ IsoCoreN rows level := by
  have hH_hw : HardWall rows H := maxIsoCoreN_subset_hardWall hR hl hH_max
  have hH_posMin : H ∈ PosMinSet rows level := maxIsoCoreN_subset_posMinSet hH_max
  have hT := root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin k
  dsimp only at hT ⊢
  set M : O := H * ω ^ ((k + 1 : ℕ) : O)
  set r : O := H + ((k + 1 : ℕ) : O)
  have hr_max : r ∈ MaxIsoCoreN rows level :=
    maxIsoCoreN_add hR hl hH_max (nat_mem_maxIsoCoreN (k + 1))
  rcases hr_max with ⟨U, hU_ne, hU_iso, hU_max⟩
  have hr_pos : 0 < r := hHpos.trans_le le_self_add
  have hLift := least_min1_reach_isominimalN hR hl hU_ne hU_iso hT.2.1
    (hU_max ▸ hr_pos) (hU_max ▸ hT.2.2.1) (hU_max ▸ hT.2.2.2.1)
  have hW_ne : (insert M ((U.erase 0).image (M + ·))).Nonempty := Finset.insert_nonempty _ _
  have hW_max : (insert M ((U.erase 0).image (M + ·))).max' hW_ne = M + r := by
    apply le_antisymm
    · refine Finset.max'_le _ hW_ne _ fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hxImg
      · exact le_self_add
      · rcases Finset.mem_image.1 hxImg with ⟨u, huE, rfl⟩
        have hu_le : u ≤ r := hU_max ▸ Finset.le_max' U u (Finset.mem_erase.1 huE).2
        exact (add_le_add_iff_left M).2 hu_le
    · refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
      exact Finset.mem_erase.2 ⟨hr_pos.ne', hU_max ▸ Finset.max'_mem U hU_ne⟩
  have hMr_max : M + r ∈ MaxIsoCoreN rows level :=
    ⟨insert M ((U.erase 0).image (M + ·)), hW_ne, hLift.1, hW_max⟩
  refine ⟨hLift.2.1, hMr_max, fun u hu => ?_⟩
  rcases eq_zero_or_pos u with rfl | hu_pos
  · simpa using hLift.2.1
  · obtain ⟨V, hMV, hV⟩ := hLift.2.1
    obtain ⟨Vu, huVu, hVu⟩ := hu
    refine ⟨V ∪ (Vu.erase 0).image (M + ·),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hu_pos.ne', huVu⟩)),
      ?_⟩
    intro f hf
    have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
    have hM_le_fM : M ≤ f M := hfV M hMV
    have hM_lt_fMu : ∀ x ∈ Vu.erase 0, M < f (M + x) := fun x hx =>
      hM_le_fM.trans_lt (hf.1 M (Finset.mem_union_left _ hMV) (M + x)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
        (lt_add_pos_p M (lt_of_le_of_ne zero_le (Ne.symm (Finset.mem_erase.1 hx).1))))
    let g : O → O := fun x => if x = 0 then 0 else f (M + x) - M
    have hg_pos : ∀ x ∈ Vu, x ≠ 0 → 0 < g x ∧ M + g x = f (M + x) := fun x hx hne => by
      have hxE : x ∈ Vu.erase 0 := Finset.mem_erase.2 ⟨hne, hx⟩
      have hlt := hM_lt_fMu x hxE
      have hadd := Ordinal.add_sub_cancel_of_le hlt.le
      have hpos : 0 < f (M + x) - M := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hadd; exact hlt.ne hadd
      exact ⟨by simp [g, hne, hpos], by simp [g, hne, hadd]⟩
    have hg_cov : IsCoveringN rows level Vu g := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hx0 : x = 0
        · have hy0 : y ≠ 0 := (hx0 ▸ hxy).ne'
          simpa [g, hx0] using (hg_pos y hy hy0).1
        · have hy0 : y ≠ 0 := ((lt_of_le_of_ne zero_le (Ne.symm hx0)).trans hxy).ne'
          have hflt : M + g x < M + g y := by
            rw [(hg_pos x hx hx0).2, (hg_pos y hy hy0).2]
            exact hf.1 (M + x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx0, hx⟩)))
              (M + y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy0, hy⟩)))
              ((add_lt_add_iff_left M).2 hxy)
          exact (add_lt_add_iff_left M).1 hflt
      · intro x hx y hy j hj1 hjl hrow
        by_cases hx0 : x = 0
        · subst hx0
          have hy0 : y = 0 := eq_zero_of_rows_zero hR hl hj1 hjl hrow
          subst hy0
          simpa [g] using rows_refl_p hR hj1 hjl 0
        · have hxpos : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx0)
          have hxy : x ≤ y := rows_le_p hR hjl hrow
          have hypos : 0 < y := hxpos.trans_le hxy
          have hy0 : y ≠ 0 := hypos.ne'
          have hMrow : rows j (M + x) (M + y) :=
            (min1_shift_iff_N_all hR hl hT.2.1 hj1 hjl hxpos hypos).2 hrow
          have hfrow : rows j (f (M + x)) (f (M + y)) :=
            hf.2 (M + x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx0, hx⟩)))
              (M + y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy0, hy⟩)))
              j hj1 hjl hMrow
          rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hfrow
          exact (min1_shift_iff_N_all hR hl hT.2.1 hj1 hjl (hg_pos x hx hx0).1 (hg_pos y hy hy0).1).1 hfrow
    have hg_ge := hVu g hg_cov
    intro x hx
    rcases Finset.mem_union.1 hx with hxV | hxImg
    · exact hfV x hxV
    · rcases Finset.mem_image.1 hxImg with ⟨y, hyE, rfl⟩
      have hy0 : y ≠ 0 := (Finset.mem_erase.1 hyE).1
      have hyVu : y ∈ Vu := (Finset.mem_erase.1 hyE).2
      rw [← (hg_pos y hyVu hy0).2]
      exact (add_le_add_iff_left M).2 (hg_ge y hyVu)

/-- **Universal `H · ω^ω` Limit Closure for `PosMinSet` (`mul_omega_pow_omega_lift_posMinSet`):**
For every `1 ≤ level`, every `presents (· ≤ level) false rows`, and every positive root-absorbing
hard wall `H ∈ PosMinSet rows level`, setting `M_ω := H * ω^ω`:
1. `IsLimitOfHardWalls rows M_ω` and `Min1 (rows 1) M_ω`,
2. `rows 1 M_ω (M_ω + H + ω + 1)`,
3. `M_ω` is the exact least `Min1 (rows 1)` ordinal with `rows 1 M (M + H + ω + 1)`,
4. `M_ω + H + ω + 1 ∈ PosMinSet rows level`, `HardWall rows (M_ω + H + ω + 1)`, and
   `IsLh (rows 1) M_ω (M_ω + H + ω + 1)`. -/
theorem mul_omega_pow_omega_lift_posMinSet
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hHpos : 0 < H) (hH_hw : HardWall rows H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_posMin : H ∈ PosMinSet rows level) :
    let M_ω : O := H * ω ^ ω
    let r_ω : O := H + ω + 1
    IsLimitOfHardWalls rows M_ω ∧
    Min1 (rows 1) M_ω ∧
    rows 1 M_ω (M_ω + r_ω) ∧
    (∀ M' < M_ω, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r_ω)) ∧
    M_ω + r_ω ∈ PosMinSet rows level ∧
    HardWall rows (M_ω + r_ω) ∧
    IsLh (rows 1) M_ω (M_ω + r_ω) := by
  dsimp only
  set M_ω : O := H * ω ^ ω
  set r_ω : O := H + ω + 1
  have hMω_pos : 0 < M_ω := mul_pos hHpos (Ordinal.opow_pos _ Ordinal.omega0_pos)
  have hpow_lt_ω : ∀ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) < M_ω := fun k =>
    (Ordinal.isNormal_mul_right hHpos).strictMono
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (k + 1)))
  have hWk_lt_next : ∀ k : ℕ,
      H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) < H * ω ^ ((k + 2 : ℕ) : O) := fun k => by
    rw [← hardWall_tower_mul_omega_eq_next hHpos k]
    have hpos : 0 < H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) :=
      (hHpos.trans_le le_self_add).trans_le le_add_self
    simpa [mul_one] using (Ordinal.isNormal_mul_right hpos).strictMono Ordinal.one_lt_omega0
  have hLim : IsLimitOfHardWalls rows M_ω := by
    refine ⟨hMω_pos, fun y hy => ?_⟩
    rw [show M_ω = ⨆ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) from mul_omega_pow_omega_eq_iSup hHpos] at hy
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hy
    have hTk := root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin k
    refine ⟨H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)),
      hk.trans (lt_add_pos_p _ (hHpos.trans_le le_self_add)),
      (hWk_lt_next k).trans (hpow_lt_ω (k + 1)), hTk.2.2.2.2.2.1⟩
  have hMin1 : Min1 (rows 1) M_ω := min1_of_isLimitOfHardWalls hLim
  -- For every `k : ℕ`, `rows 1 M_ω (M_ω + H + (k + 1))`.
  have hReach_nat : ∀ k : ℕ, rows 1 M_ω (M_ω + (H + ((k + 1 : ℕ) : O))) := fun k => by
    have h := rows1_limit_of_isLimitOfHardWalls_min1_reach hR hl hLim (ρ := H + (k : O)) (fun B hB => by
      rw [show M_ω = ⨆ j : ℕ, H * ω ^ ((j + 1 : ℕ) : O) from mul_omega_pow_omega_eq_iSup hHpos] at hB
      obtain ⟨j0, hj0⟩ := Ordinal.lt_iSup_iff.1 hB
      let j : ℕ := max j0 k
      have hTj := root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin j
      have hB_lt : B < H * ω ^ ((j + 1 : ℕ) : O) := by
        refine hj0.trans_le ((Ordinal.isNormal_mul_right hHpos).monotone
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone ?_))
        exact_mod_cast Nat.succ_le_succ (le_max_left j0 k)
      have hkle : (k : O) ≤ ((j + 1 : ℕ) : O) := by
        exact_mod_cast (le_max_right j0 k).trans (Nat.le_succ j)
      have hltM : H * ω ^ ((j + 1 : ℕ) : O) + (H + (k : O)) < M_ω := by
        have hle1 : H * ω ^ ((j + 1 : ℕ) : O) + (H + (k : O)) ≤
            H * ω ^ ((j + 1 : ℕ) : O) + (H + ((j + 1 : ℕ) : O)) :=
          (add_le_add_iff_left _).2 ((add_le_add_iff_left H).2 hkle)
        exact hle1.trans_lt ((hWk_lt_next j).trans (hpow_lt_ω (j + 1)))
      have hreach_j : rows 1 (H * ω ^ ((j + 1 : ℕ) : O)) (H * ω ^ ((j + 1 : ℕ) : O) + (H + (k : O))) :=
        rows_between1_p hR hl le_self_add ((add_le_add_iff_left _).2 ((add_le_add_iff_left H).2 hkle))
          hTj.2.2.1
      exact ⟨H * ω ^ ((j + 1 : ℕ) : O), hB_lt, hltM, hTj.2.1, hreach_j⟩) (H + ((k + 1 : ℕ) : O)) (by
        rw [Nat.cast_succ, ← add_assoc])
    exact h
  -- Limit at `M_ω + H + ω`:
  have hReach_ω : rows 1 M_ω (M_ω + (H + ω)) := by
    refine rowOne_right_at_limit hR hl (lt_add_pos_p M_ω (hHpos.trans_le le_self_add)) ?_ fun z hz1 hz2 => ?_
    · intro p hp
      by_cases hpM : p < M_ω + H
      · exact ⟨M_ω + H, (add_lt_add_iff_left M_ω).2 (lt_add_pos_p H Ordinal.omega0_pos), hpM⟩
      · have hp_ge : M_ω + H ≤ p := not_lt.1 hpM
        have hsub : p - (M_ω + H) < ω := by
          rw [← add_assoc] at hp
          exact sub_lt_of_lt_add_p hp_ge hp
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub
        refine ⟨M_ω + (H + ((k + 1 : ℕ) : O)),
          (add_lt_add_iff_left M_ω).2 ((add_lt_add_iff_left H).2 (Ordinal.natCast_lt_omega0 (k + 1))), ?_⟩
        rw [← add_assoc, ← Ordinal.add_sub_cancel_of_le hp_ge, hk]
        exact (add_lt_add_iff_left (M_ω + H)).2 (by exact_mod_cast Nat.lt_succ_self k)
    · by_cases hzH : z ≤ M_ω + H
      · exact rows_between1_p hR hl hz1
          (hzH.trans (by rw [← add_assoc]; exact le_self_add)) (hReach_nat 0)
      · push Not at hzH
        have hsub : z - (M_ω + H) < ω := by
          rw [← add_assoc] at hz2
          exact sub_lt_of_lt_add_p hzH.le hz2
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub
        have hz_le : z ≤ M_ω + (H + ((k + 1 : ℕ) : O)) := by
          rw [← Ordinal.add_sub_cancel_of_le hzH.le, hk, ← add_assoc]
          exact (add_le_add_iff_left (M_ω + H)).2 (by exact_mod_cast Nat.le_succ k)
        exact rows_between1_p hR hl hz1 hz_le (hReach_nat k)
  -- Step `+ 1` via `rows 1 ω (ω + 1)` shifted by hard wall `H` and `Min1` `M_ω`:
  have hR1_Hω : rows 1 (H + ω) (H + ω + 1) := by
    have hω1 : rows 1 ω (ω + 1) := (omega_succ_mem_maxIsoCoreN hR hl).1
    rw [add_assoc]
    exact (shift_iff_N hR hl hH_hw (ω + 1) ω (lt_add_one ω).le 1 le_rfl hl).2 hω1
  have hR1_step : rows 1 (M_ω + (H + ω)) (M_ω + r_ω) := by
    have h1 := (min1_shift_iff_N hR hl hMin1 (H + ω + 1) (H + ω)
      (hHpos.trans_le le_self_add) (lt_add_one (H + ω)).le 1 le_rfl hl).2 hR1_Hω
    exact h1
  have hReach : rows 1 M_ω (M_ω + r_ω) := rows_trans_p hR hl hReach_ω hR1_step
  -- Exact least-`Min1`-reach property at `M_ω`:
  have hLeast : ∀ M' < M_ω, Min1 (rows 1) M' → ¬ rows 1 M' (M' + r_ω) := by
    intro M' hM'_lt hM'_min1 hM'_reach
    rw [show M_ω = ⨆ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) from mul_omega_pow_omega_eq_iSup hHpos] at hM'_lt
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hM'_lt
    have hTk := root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin k
    have hle : H + ((k + 1 : ℕ) : O) ≤ r_ω := by
      have h1 : H + ((k + 1 : ℕ) : O) ≤ H + ω :=
        (add_le_add_iff_left H).2 (Ordinal.natCast_lt_omega0 (k + 1)).le
      exact h1.trans (lt_add_one (H + ω)).le
    have hreach_k : rows 1 M' (M' + (H + ((k + 1 : ℕ) : O))) :=
      rows_between1_p hR hl le_self_add ((add_le_add_iff_left M').2 hle) hM'_reach
    exact hTk.2.2.2.1 M' hk hM'_min1 hreach_k
  -- Lift `r_ω = H + (ω + 1) ∈ PosMinSet rows level`:
  have hrω_posMin : r_ω ∈ PosMinSet rows level := by
    rw [show r_ω = H + (ω + 1) by simp [r_ω, add_assoc]]
    exact hardWall_add_posMinSet hR hl hH_hw hH_posMin (omega_succ_mem_maxIsoCoreN hR hl).2.2.2.2.1
  have hrω_pos : 0 < r_ω := (hHpos.trans_le le_self_add).trans (lt_add_one (H + ω))
  have hPos_ω : M_ω + r_ω ∈ PosMinSet rows level :=
    least_min1_reach_posMinSet hR hl hMin1 hrω_pos hReach hLeast hrω_posMin
  have hHW_ω : HardWall rows (M_ω + r_ω) := posMinSet_subset_hardWall hR hl hPos_ω
  have hIsLh_ω : IsLh (rows 1) M_ω (M_ω + r_ω) := by
    refine ⟨hReach, fun y hy => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hHW_ω M_ω le_self_add y hgt hy
  exact ⟨hLim, hMin1, hReach, hLeast, hPos_ω, hHW_ω, hIsLh_ω⟩

/-- **Universal `H · ω^ω` Limit Closure for `MaxIsoCoreN` and `IsoCoreN` (`mul_omega_pow_omega_lift_maxIsoCoreN`):**
For every `1 ≤ level` and every positive root-absorbing `H ∈ MaxIsoCoreN rows level`, setting `M_ω := H * ω^ω`:
`M_ω ∈ IsoCoreN rows level`, `M_ω + H + ω + 1 ∈ MaxIsoCoreN rows level`, and
`∀ u ∈ IsoCoreN rows level, M_ω + u ∈ IsoCoreN rows level`. -/
theorem mul_omega_pow_omega_lift_maxIsoCoreN
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hHpos : 0 < H) (hH_abs : root (rows 1) H + H = H)
    (hH_max : H ∈ MaxIsoCoreN rows level) :
    let M_ω : O := H * ω ^ ω
    let r_ω : O := H + ω + 1
    M_ω ∈ IsoCoreN rows level ∧
    M_ω + r_ω ∈ MaxIsoCoreN rows level ∧
    ∀ u ∈ IsoCoreN rows level, M_ω + u ∈ IsoCoreN rows level := by
  have hH_hw : HardWall rows H := maxIsoCoreN_subset_hardWall hR hl hH_max
  have hH_posMin : H ∈ PosMinSet rows level := maxIsoCoreN_subset_posMinSet hH_max
  have hL := mul_omega_pow_omega_lift_posMinSet hR hl hHpos hH_hw hH_abs hH_posMin
  dsimp only at hL ⊢
  set M_ω : O := H * ω ^ ω
  set r_ω : O := H + ω + 1
  have hrω_max : r_ω ∈ MaxIsoCoreN rows level := by
    rw [show r_ω = H + (ω + 1) by simp [r_ω, add_assoc]]
    exact maxIsoCoreN_add hR hl hH_max (omega_succ_mem_maxIsoCoreN hR hl).2.2.2.1
  rcases hrω_max with ⟨U, hU_ne, hU_iso, hU_max⟩
  have hrω_pos : 0 < r_ω := (hHpos.trans_le le_self_add).trans (lt_add_one (H + ω))
  have hLift := least_min1_reach_isominimalN hR hl hU_ne hU_iso hL.2.1
    (hU_max ▸ hrω_pos) (hU_max ▸ hL.2.2.1) (hU_max ▸ hL.2.2.2.1)
  have hW_ne : (insert M_ω ((U.erase 0).image (M_ω + ·))).Nonempty := Finset.insert_nonempty _ _
  have hW_max : (insert M_ω ((U.erase 0).image (M_ω + ·))).max' hW_ne = M_ω + r_ω := by
    apply le_antisymm
    · refine Finset.max'_le _ hW_ne _ fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hxImg
      · exact le_self_add
      · rcases Finset.mem_image.1 hxImg with ⟨u, huE, rfl⟩
        have hu_le : u ≤ r_ω := hU_max ▸ Finset.le_max' U u (Finset.mem_erase.1 huE).2
        exact (add_le_add_iff_left M_ω).2 hu_le
    · refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
      exact Finset.mem_erase.2 ⟨hrω_pos.ne', hU_max ▸ Finset.max'_mem U hU_ne⟩
  have hMr_max : M_ω + r_ω ∈ MaxIsoCoreN rows level :=
    ⟨insert M_ω ((U.erase 0).image (M_ω + ·)), hW_ne, hLift.1, hW_max⟩
  refine ⟨hLift.2.1, hMr_max, fun u hu => ?_⟩
  rcases eq_zero_or_pos u with rfl | hu_pos
  · simpa using hLift.2.1
  · obtain ⟨V, hMV, hV⟩ := hLift.2.1
    obtain ⟨Vu, huVu, hVu⟩ := hu
    refine ⟨V ∪ (Vu.erase 0).image (M_ω + ·),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hu_pos.ne', huVu⟩)),
      ?_⟩
    intro f hf
    have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
    have hM_le_fM : M_ω ≤ f M_ω := hfV M_ω hMV
    have hM_lt_fMu : ∀ x ∈ Vu.erase 0, M_ω < f (M_ω + x) := fun x hx =>
      hM_le_fM.trans_lt (hf.1 M_ω (Finset.mem_union_left _ hMV) (M_ω + x)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
        (lt_add_pos_p M_ω (lt_of_le_of_ne zero_le (Ne.symm (Finset.mem_erase.1 hx).1))))
    let g : O → O := fun x => if x = 0 then 0 else f (M_ω + x) - M_ω
    have hg_pos : ∀ x ∈ Vu, x ≠ 0 → 0 < g x ∧ M_ω + g x = f (M_ω + x) := fun x hx hne => by
      have hxE : x ∈ Vu.erase 0 := Finset.mem_erase.2 ⟨hne, hx⟩
      have hlt := hM_lt_fMu x hxE
      have hadd := Ordinal.add_sub_cancel_of_le hlt.le
      have hpos : 0 < f (M_ω + x) - M_ω := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hadd; exact hlt.ne hadd
      exact ⟨by simp [g, hne, hpos], by simp [g, hne, hadd]⟩
    have hg_cov : IsCoveringN rows level Vu g := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hx0 : x = 0
        · have hy0 : y ≠ 0 := (hx0 ▸ hxy).ne'
          simpa [g, hx0] using (hg_pos y hy hy0).1
        · have hy0 : y ≠ 0 := ((lt_of_le_of_ne zero_le (Ne.symm hx0)).trans hxy).ne'
          have hflt : M_ω + g x < M_ω + g y := by
            rw [(hg_pos x hx hx0).2, (hg_pos y hy hy0).2]
            exact hf.1 (M_ω + x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx0, hx⟩)))
              (M_ω + y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy0, hy⟩)))
              ((add_lt_add_iff_left M_ω).2 hxy)
          exact (add_lt_add_iff_left M_ω).1 hflt
      · intro x hx y hy j hj1 hjl hrow
        by_cases hx0 : x = 0
        · subst hx0
          have hy0 : y = 0 := eq_zero_of_rows_zero hR hl hj1 hjl hrow
          subst hy0
          simpa [g] using rows_refl_p hR hj1 hjl 0
        · have hxpos : 0 < x := lt_of_le_of_ne zero_le (Ne.symm hx0)
          have hxy : x ≤ y := rows_le_p hR hjl hrow
          have hypos : 0 < y := hxpos.trans_le hxy
          have hy0 : y ≠ 0 := hypos.ne'
          have hMrow : rows j (M_ω + x) (M_ω + y) :=
            (min1_shift_iff_N_all hR hl hL.2.1 hj1 hjl hxpos hypos).2 hrow
          have hfrow : rows j (f (M_ω + x)) (f (M_ω + y)) :=
            hf.2 (M_ω + x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx0, hx⟩)))
              (M_ω + y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy0, hy⟩)))
              j hj1 hjl hMrow
          rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hfrow
          exact (min1_shift_iff_N_all hR hl hL.2.1 hj1 hjl (hg_pos x hx hx0).1 (hg_pos y hy hy0).1).1 hfrow
    have hg_ge := hVu g hg_cov
    intro x hx
    rcases Finset.mem_union.1 hx with hxV | hxImg
    · exact hfV x hxV
    · rcases Finset.mem_image.1 hxImg with ⟨y, hyE, rfl⟩
      have hy0 : y ≠ 0 := (Finset.mem_erase.1 hyE).1
      have hyVu : y ∈ Vu := (Finset.mem_erase.1 hyE).2
      rw [← (hg_pos y hyVu hy0).2]
      exact (add_le_add_iff_left M_ω).2 (hg_ge y hyVu)

end OmegaPowOmegaLimit

/-! ### Section 4: Universal `H · ω^ω` Strict Closure of `prevWallSup rows H₀` and Branch-1 `IsLeastOutsideIsoCore` -/

section StrictThresholdClosure

variable {level : ℕ} {rows : Rows}

/-- **Universal `H · ω^ω` strict closure of `prevWallSup rows H₀` (`leastNonPosWall_root_closed_mul_omega_pow_omega`):**
For every `1 ≤ level`, every `IsLeastNonPosWall rows level H₀` with `δ := prevWallSup rows H₀`, and
every positive root-absorbing hard wall `H < δ`:
1. `∀ k : ℕ, H * ω^(k + 1) + (H + (k + 1)) < δ`,
2. **`H * ω^ω < δ`** (strictly ruling out `δ = H * ω^ω`), and
3. **`H * ω^ω + (H + ω + 1) < δ`**. -/
theorem leastNonPosWall_root_closed_mul_omega_pow_omega
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hLeast : IsLeastNonPosWall rows level H₀)
    {H : O} (hHpos : 0 < H) (hH_hw : HardWall rows H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_lt : H < prevWallSup rows H₀) :
    (∀ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) < prevWallSup rows H₀) ∧
    H * ω ^ ω < prevWallSup rows H₀ ∧
    H * ω ^ ω + (H + ω + 1) < prevWallSup rows H₀ := by
  set δ := prevWallSup rows H₀
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hLeast
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hl hLeast
  have hδ_lim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hl hLeast
  have hH_posMin : H ∈ PosMinSet rows level := hLeast.2.2 H (hH_lt.trans hδ_lt_H₀) hH_hw
  have hH₀_isLh : IsLh (rows 1) δ H₀ := leastNonPosWall_isLh hR hl hLeast
  have hMulNat_lt : ∀ {X : O}, 0 < X → X < δ → X * ω ≤ δ := fun {X} hXpos hXlt => by
    rw [mul_omega_eq_iSup_p hXpos]
    refine Ordinal.iSup_le fun m => ?_
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      rcases ih.lt_or_eq with hlt | heq
      · exact (hδ_prin hlt hXlt).le
      · exfalso
        have hlt_m : X * (m : O) < δ := by
          clear ih heq
          induction m with
          | zero => simpa using hXpos.trans hXlt
          | succ m' ihm' =>
            rw [Nat.cast_succ, mul_add, mul_one]
            exact hδ_prin ihm' hXlt
        exact hlt_m.ne heq
  have hTower_lt : ∀ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) < δ := by
    intro k
    induction k with
    | zero =>
      have h0 := leastNonPosWall_root_closed_mul_omega hR hl hLeast hHpos hH_hw hH_abs hH_lt
      simpa [mul_add, mul_one, add_assoc] using h0.2
    | succ k ih =>
      set W_k : O := H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O))
      set M_next : O := H * ω ^ ((k + 2 : ℕ) : O)
      set r_next : O := H + ((k + 2 : ℕ) : O)
      have hWk_pos : 0 < W_k := (hHpos.trans_le le_self_add).trans_le le_add_self
      have hMnext_le : M_next ≤ δ := by
        have hEq : W_k * ω = M_next := hardWall_tower_mul_omega_eq_next hHpos k
        rw [← hEq]
        exact hMulNat_lt hWk_pos ih
      have hTnext := root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin (k + 1)
      have hMnext_lt : M_next < δ := by
        rcases hMnext_le.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hTop_isLh : IsLh (rows 1) δ (M_next + r_next) := by
            rw [← heq]
            exact hTnext.2.2.2.2.2.2
          have hEq : H₀ = M_next + r_next :=
            le_antisymm (hTop_isLh.2 hH₀_isLh.1) (hH₀_isLh.2 hTop_isLh.1)
          exact hLeast.2.1 (hEq ▸ hTnext.2.2.2.2.1)
      obtain ⟨h, hM_lt_h, hh_lt_δ, hh_hw⟩ := hδ_lim.2 M_next hMnext_lt
      have hTop_le_h : M_next + r_next ≤ h := by
        by_contra hlt'
        push Not at hlt'
        exact no_hardWall_in_min1_reach_gap_N hTnext.2.2.1 hM_lt_h.le hlt' hh_hw
      exact hTop_le_h.trans_lt hh_lt_δ
  have hMω_le : H * ω ^ ω ≤ δ := by
    rw [mul_omega_pow_omega_eq_iSup hHpos]
    exact Ordinal.iSup_le fun k => le_self_add.trans (hTower_lt k).le
  have hLimLift := mul_omega_pow_omega_lift_posMinSet hR hl hHpos hH_hw hH_abs hH_posMin
  have hMω_lt : H * ω ^ ω < δ := by
    rcases hMω_le.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hTop_isLh : IsLh (rows 1) δ (H * ω ^ ω + (H + ω + 1)) := by
        simpa [heq] using hLimLift.2.2.2.2.2.2
      have hEq : H₀ = H * ω ^ ω + (H + ω + 1) :=
        le_antisymm (hTop_isLh.2 hH₀_isLh.1) (hH₀_isLh.2 hTop_isLh.1)
      exact hLeast.2.1 (hEq ▸ hLimLift.2.2.2.2.1)
  obtain ⟨h, hMω_lt_h, hh_lt_δ, hh_hw⟩ := hδ_lim.2 (H * ω ^ ω) hMω_lt
  have hTop_le_h : H * ω ^ ω + (H + ω + 1) ≤ h := by
    by_contra hlt'
    push Not at hlt'
    exact no_hardWall_in_min1_reach_gap_N hLimLift.2.2.1 hMω_lt_h.le hlt' hh_hw
  exact ⟨hTower_lt, hMω_lt, hTop_le_h.trans_lt hh_lt_δ⟩

/-- **Universal `H · ω^ω` strict closure of Branch-1 `IsLeastOutsideIsoCore`
(`leastOutside_closed_mul_omega_pow_omega_of_min1`):**
For every `1 ≤ level`, every `IsLeastOutsideIsoCore rows level α₀` with `Min1 (rows 1) α₀`,
and every positive root-absorbing `H ∈ MaxIsoCoreN rows level` with `H < α₀`:
1. `∀ k : ℕ, H * ω^(k + 1) + (H + (k + 1)) < α₀`,
2. **`H * ω^ω < α₀`**, and
3. **`H * ω^ω + (H + ω + 1) < α₀`**. -/
theorem leastOutside_closed_mul_omega_pow_omega_of_min1
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {α₀ : O} (hLeast : IsLeastOutsideIsoCore rows level α₀)
    (hMin1 : Min1 (rows 1) α₀)
    {H : O} (hHpos : 0 < H) (hH_abs : root (rows 1) H + H = H)
    (hH_max : H ∈ MaxIsoCoreN rows level)
    (hH_lt : H < α₀) :
    (∀ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) < α₀) ∧
    H * ω ^ ω < α₀ ∧
    H * ω ^ ω + (H + ω + 1) < α₀ := by
  have hH_hw : HardWall rows H := maxIsoCoreN_subset_hardWall hR hl hH_max
  have hH_posMin : H ∈ PosMinSet rows level := maxIsoCoreN_subset_posMinSet hH_max
  -- Helper: any `X ∈ MaxIsoCoreN rows level` with `0 < X < α₀` satisfies `X * ω ≤ α₀`.
  have hMax_mul_omega_le : ∀ {X : O}, 0 < X → X ∈ MaxIsoCoreN rows level → X < α₀ → X * ω ≤ α₀ := by
    intro X hXpos hXmax hXlt
    have hX_hw : HardWall rows X := maxIsoCoreN_subset_hardWall hR hl hXmax
    have hX_mul_nat_lt : ∀ m : ℕ, X * (m : O) < α₀ := by
      intro m
      induction m with
      | zero => simpa using hXpos.trans hXlt
      | succ m ih =>
        rw [Nat.cast_succ, mul_add, mul_one]
        by_contra hge
        push Not at hge
        have hsub_lt : α₀ - X * (m : O) ≤ X := by
          have h1 := Ordinal.add_sub_cancel_of_le ih.le
          rw [← h1] at hge
          exact (add_le_add_iff_left _).1 hge
        have hsub_core : α₀ - X * (m : O) ∈ IsoCoreN rows level := by
          rcases hsub_lt.lt_or_eq with hlt | heq
          · exact hLeast.2 _ (hlt.trans hXlt)
          · rw [heq]; exact maxIsoCoreN_subset_isoCoreN hXmax
        have hXm_max : X * (m : O) ∈ MaxIsoCoreN rows level := maxIsoCoreN_mul_nat hR hl hXmax m
        have hXm_hw : HardWall rows (X * (m : O)) := maxIsoCoreN_subset_hardWall hR hl hXm_max
        obtain ⟨V, hVne, hViso, hVmax⟩ := hXm_max
        obtain ⟨U, huU, hUiso⟩ := hsub_core
        have hUnion : IsominimalN rows level (V ∪ (U.erase 0).image (X * (m : O) + ·)) := by
          intro f hf
          have hfV := hViso f (hf.mono Finset.subset_union_left)
          have hXm_in_V : X * (m : O) ∈ V := hVmax ▸ Finset.max'_mem V hVne
          have hXm_le := hfV (X * (m : O)) hXm_in_V
          have hXm_lt : ∀ u ∈ U.erase 0, X * (m : O) < f (X * (m : O) + u) := fun u hu =>
            hXm_le.trans_lt (hf.1 _ (Finset.mem_union_left _ hXm_in_V) _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
              (lt_add_pos_p _ (lt_of_le_of_ne zero_le (Ne.symm (Finset.mem_erase.1 hu).1))))
          let g : O → O := fun u => if u = 0 then 0 else f (X * (m : O) + u) - X * (m : O)
          have hg_pos : ∀ u ∈ U, u ≠ 0 → 0 < g u ∧ X * (m : O) + g u = f (X * (m : O) + u) := fun u hu hne => by
            have hlt := hXm_lt u (Finset.mem_erase.2 ⟨hne, hu⟩)
            have hadd := Ordinal.add_sub_cancel_of_le hlt.le
            have hpos : 0 < f (X * (m : O) + u) - X * (m : O) := lt_of_le_of_ne zero_le fun h0 => by
              rw [← h0, add_zero] at hadd; exact hlt.ne hadd
            exact ⟨by simp [g, hne, hpos], by simp [g, hne, hadd]⟩
          have hg_cov : IsCoveringN rows level U g := by
            refine ⟨?_, ?_⟩
            · intro a ha b hb hab
              by_cases ha0 : a = 0
              · simpa [g, ha0] using (hg_pos b hb (ha0 ▸ hab).ne').1
              · have hb0 : b ≠ 0 := ((lt_of_le_of_ne zero_le (Ne.symm ha0)).trans hab).ne'
                have hflt : X * (m : O) + g a < X * (m : O) + g b := by
                  rw [(hg_pos a ha ha0).2, (hg_pos b hb hb0).2]
                  exact hf.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ha0, ha⟩)))
                    _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb0, hb⟩)))
                    ((add_lt_add_iff_left _).2 hab)
                exact (add_lt_add_iff_left _).1 hflt
            · intro a ha b hb j hj1 hjl hrow
              by_cases ha0 : a = 0
              · subst ha0
                have hb0 : b = 0 := eq_zero_of_rows_zero hR hl hj1 hjl hrow
                subst hb0; simpa [g] using rows_refl_p hR hj1 hjl 0
              · have hapos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha0)
                have hab : a ≤ b := rows_le_p hR hjl hrow
                have hb0 : b ≠ 0 := (hapos.trans_le hab).ne'
                have hXrow := (shift_iff_N hR hl hXm_hw b a hab j hj1 hjl).2 hrow
                have hfrow := hf.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ha0, ha⟩)))
                  _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb0, hb⟩)))
                  j hj1 hjl hXrow
                rw [← (hg_pos a ha ha0).2, ← (hg_pos b hb hb0).2] at hfrow
                have hgle : g a ≤ g b := (add_le_add_iff_left _).1 (rows_le_p hR hjl hfrow)
                exact (shift_iff_N hR hl hXm_hw (g b) (g a) hgle j hj1 hjl).1 hfrow
          have hg_ge := hUiso g hg_cov
          intro z hz
          rcases Finset.mem_union.1 hz with hzV | hzImg
          · exact hfV z hzV
          · rcases Finset.mem_image.1 hzImg with ⟨u, huE, rfl⟩
            rw [← (hg_pos u (Finset.mem_erase.1 huE).2 (Finset.mem_erase.1 huE).1).2]
            exact (add_le_add_iff_left _).2 (hg_ge u (Finset.mem_erase.1 huE).2)
        have hsub_ne0 : α₀ - X * (m : O) ≠ 0 := fun h0 => by
          have h1 := Ordinal.add_sub_cancel_of_le ih.le
          rw [h0, add_zero] at h1
          exact ih.ne h1
        have hα_mem : α₀ ∈ IsoCoreN rows level := by
          refine ⟨V ∪ (U.erase 0).image (X * (m : O) + ·), ?_, hUnion⟩
          rw [← Ordinal.add_sub_cancel_of_le ih.le]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hsub_ne0, huU⟩))
        exact hLeast.1 hα_mem
    rw [mul_omega_eq_iSup_p hXpos]
    exact Ordinal.iSup_le fun m => (hX_mul_nat_lt m).le
  have hTower_lt : ∀ k : ℕ, H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O)) < α₀ := by
    intro k
    induction k with
    | zero =>
      have h0 := leastOutside_closed_mul_omega_of_min1 hR hl hLeast hMin1 hHpos hH_abs hH_max hH_lt
      simpa [mul_add, mul_one, add_assoc] using h0.2
    | succ k ih =>
      set W_k : O := H * ω ^ ((k + 1 : ℕ) : O) + (H + ((k + 1 : ℕ) : O))
      set M_next : O := H * ω ^ ((k + 2 : ℕ) : O)
      set r_next : O := H + ((k + 2 : ℕ) : O)
      have hWk_pos : 0 < W_k := (hHpos.trans_le le_self_add).trans_le le_add_self
      have hWk_max : W_k ∈ MaxIsoCoreN rows level :=
        (root_absorb_omega_pow_maxIsoCoreN hR hl hHpos hH_abs hH_max k).2.1
      have hMnext_le : M_next ≤ α₀ := by
        have hEq : W_k * ω = M_next := hardWall_tower_mul_omega_eq_next hHpos k
        rw [← hEq]
        exact hMax_mul_omega_le hWk_pos hWk_max ih
      have hLift_next := root_absorb_omega_pow_maxIsoCoreN hR hl hHpos hH_abs hH_max (k + 1)
      have hMnext_lt : M_next < α₀ :=
        lt_of_le_of_ne hMnext_le fun heq => hLeast.1 (heq ▸ hLift_next.1)
      have hReach_next : rows 1 M_next (M_next + r_next) :=
        (root_absorb_omega_pow_tower hR hl hHpos hH_hw hH_abs hH_posMin (k + 1)).2.2.1
      have hTop_le : M_next + r_next ≤ α₀ := by
        by_contra hgt
        push Not at hgt
        exact min1_not_rows_lt_N hR hl hMin1 le_rfl hl hMnext_lt hgt.le hReach_next
      exact lt_of_le_of_ne hTop_le fun heq =>
        hLeast.1 (heq ▸ maxIsoCoreN_subset_isoCoreN hLift_next.2.1)
  have hMω_le : H * ω ^ ω ≤ α₀ := by
    rw [mul_omega_pow_omega_eq_iSup hHpos]
    exact Ordinal.iSup_le fun k => le_self_add.trans (hTower_lt k).le
  have hLimMax := mul_omega_pow_omega_lift_maxIsoCoreN hR hl hHpos hH_abs hH_max
  have hMω_lt : H * ω ^ ω < α₀ :=
    lt_of_le_of_ne hMω_le fun heq => hLeast.1 (heq ▸ hLimMax.1)
  have hLimPos := mul_omega_pow_omega_lift_posMinSet hR hl hHpos hH_hw hH_abs hH_posMin
  have hTop_le : H * ω ^ ω + (H + ω + 1) ≤ α₀ := by
    by_contra hgt
    push Not at hgt
    exact min1_not_rows_lt_N hR hl hMin1 le_rfl hl hMω_lt hgt.le hLimPos.2.2.1
  have hTop_lt : H * ω ^ ω + (H + ω + 1) < α₀ :=
    lt_of_le_of_ne hTop_le fun heq =>
      hLeast.1 (heq ▸ maxIsoCoreN_subset_isoCoreN hLimMax.2.1)
  exact ⟨hTower_lt, hMω_lt, hTop_lt⟩

end StrictThresholdClosure

/-! ### Section 5: Concrete 5-Point `3`-Isominimal Limit Witness at `T · ω^ω` in Pure `R₃` -/

section Walls3ConcreteLimit

/-- For the first proper `R 3`-pair `(a₀, T)` (`RowTargetsAbove R 3 T`, `a₀ < T`, `R 3 a₀ T`),
`T ∈ PosMinSet R 3` holds unconditionally (witnessed by the 2-point demand `x₀ < x₁ ∧ R 3 x₀ x₁`). -/
theorem first_row3_target_mem_posMinSet
    {R : Rows} (_hR : presents (· ≤ 3) false R)
    {a₀ T : O} (ha₀_lt : a₀ < T) (hR3 : R 3 a₀ T)
    (hRow : RowTargetsAbove R 3 T) :
    T ∈ PosMinSet R 3 := by
  let D : PosDemand 3 1 := fun i j r =>
    if i.val = 0 ∧ j.val = 1 ∧ r.val = 2 then true else false
  let w : Fin 2 → O := ![a₀, T]
  have hw_sat : SatPos R 3 1 D w := by
    refine ⟨fun i j hij => ?_, fun i j r hD => ?_⟩
    · fin_cases i <;> fin_cases j
      all_goals first | exact absurd hij (by decide) | simpa [w] using ha₀_lt
    · fin_cases i <;> fin_cases j <;> fin_cases r
      all_goals simp [D] at hD
      simpa [w] using hR3
  refine ⟨1, D, ⟨w, hw_sat, rfl⟩, fun v hv => ?_⟩
  have hlt : v 0 < v 1 := hv.1 (by decide : (0 : Fin 2) < 1)
  have h3 : R 3 (v 0) (v 1) := hv.2 0 1 ⟨2, by decide⟩ (by simp [D])
  exact hRow (v 0) (v 1) hlt h3

/-- **Concrete 5-Point `3`-Isominimal Limit Witness at `T · ω^ω` (`walls3_mul_omega_pow_omega_isominimalN`):**
In any pure `presents (· ≤ 3) false R`, for the first proper `R 3`-pair `(a₀, T)` with `a₀` least
for `T`, setting `M := T * ω^ω`, the 5-point set
`W := {M, M + a₀, M + T, M + T + ω, M + T + ω + 1}` is `3`-isominimal.
Consequently, `T * ω^ω ∈ IsoCoreN R 3`, `T * ω^ω + T + ω + 1 ∈ MaxIsoCoreN R 3`, and
`∀ u ∈ IsoCoreN R 3, T * ω^ω + u ∈ IsoCoreN R 3`. -/
theorem walls3_mul_omega_pow_omega_isominimalN
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {a₀ T : O} (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < T) (hR3 : R 3 a₀ T)
    (hRow : RowTargetsAbove R 3 T)
    (ha₀_min : ∀ a < T, R 3 a T → a₀ ≤ a) :
    let M : O := T * ω ^ ω
    let W : Finset O := {M, M + a₀, M + T, M + T + ω, M + T + ω + 1}
    IsominimalN R 3 W ∧
    M ∈ IsoCoreN R 3 ∧
    M + T + ω + 1 ∈ MaxIsoCoreN R 3 ∧
    M + T + ω + 1 ∈ PosMinSet R 3 ∧
    HardWall R (M + T + ω + 1) ∧
    IsLh (R 1) M (M + T + ω + 1) := by
  intro M W
  have hT_pos : 0 < T := ha₀_pos.trans ha₀_lt
  have hFirst := first_third_root_eq_coreBound hR hRow ha₀_lt hR3
  have hT_abs : root (R 1) T + T = T := hFirst.2
  have hT_posMin : T ∈ PosMinSet R 3 := first_row3_target_mem_posMinSet hR ha₀_lt hR3 hRow
  have hT_hw : HardWall R T := posMinSet_subset_hardWall hR (by decide : 1 ≤ 3) hT_posMin
  have hLim := mul_omega_pow_omega_lift_posMinSet hR (by decide : 1 ≤ 3) hT_pos hT_hw hT_abs hT_posMin
  dsimp only at hLim
  have hM_min1 : Min1 (R 1) M := hLim.2.1
  have hR1_top : R 1 M (M + T + ω + 1) := by simpa [M, add_assoc] using hLim.2.2.1
  have hLeast_M : ∀ M' < M, Min1 (R 1) M' → ¬ R 1 M' (M' + (T + ω + 1)) := hLim.2.2.2.1
  have hR3_shift : R 3 (M + a₀) (M + T) :=
    (min1_shift_iff_N_all hR (by decide) hM_min1 (by decide) le_rfl ha₀_pos hT_pos).2 hR3
  have hR1_ω : R 1 (M + T + ω) (M + T + ω + 1) := by
    have hω1 : R 1 ω (ω + 1) := (omega_succ_mem_maxIsoCoreN hR (by decide : 1 ≤ 3)).1
    have hTω1 : R 1 (T + ω) (T + ω + 1) := by
      rw [add_assoc]
      exact (shift_iff_N hR (by decide) hT_hw (ω + 1) ω (lt_add_one ω).le 1 le_rfl (by decide)).2 hω1
    have hpos1 : 0 < T + ω := hT_pos.trans_le le_self_add
    have hpos2 : 0 < T + ω + 1 := hpos1.trans (lt_add_one (T + ω))
    have hsh := (min1_shift_iff_N_all hR (by decide) hM_min1 le_rfl (by decide) hpos1 hpos2).2 hTω1
    simpa [add_assoc] using hsh
  have hM_in : M ∈ W := by simp [W]
  have hMa_in : M + a₀ ∈ W := by simp [W]
  have hMT_in : M + T ∈ W := by simp [W]
  have hMTω_in : M + T + ω ∈ W := by simp [W]
  have hTop_in : M + T + ω + 1 ∈ W := by simp [W]
  have hW_iso : IsominimalN R 3 W := by
    intro f hf
    have hf_R1_top : R 1 (f M) (f (M + T + ω + 1)) :=
      hf.2 M hM_in (M + T + ω + 1) hTop_in 1 le_rfl (by decide) hR1_top
    have hf_R3 : R 3 (f (M + a₀)) (f (M + T)) :=
      hf.2 (M + a₀) hMa_in (M + T) hMT_in 3 (by decide) le_rfl hR3_shift
    have hf_R1_ω : R 1 (f (M + T + ω)) (f (M + T + ω + 1)) :=
      hf.2 (M + T + ω) hMTω_in (M + T + ω + 1) hTop_in 1 le_rfl (by decide) hR1_ω
    have hlt_01 : f M < f (M + a₀) := hf.1 M hM_in (M + a₀) hMa_in (lt_add_pos_p M ha₀_pos)
    have hlt_12 : f (M + a₀) < f (M + T) := hf.1 (M + a₀) hMa_in (M + T) hMT_in ((add_lt_add_iff_left M).2 ha₀_lt)
    have hlt_23 : f (M + T) < f (M + T + ω) :=
      hf.1 (M + T) hMT_in (M + T + ω) hMTω_in (lt_add_pos_p (M + T) Ordinal.omega0_pos)
    have hlt_34 : f (M + T + ω) < f (M + T + ω + 1) :=
      hf.1 (M + T + ω) hMTω_in (M + T + ω + 1) hTop_in (lt_add_one (M + T + ω))
    let M' : O := root (R 1) (f (M + T + ω + 1))
    have hM'_min1 : Min1 (R 1) M' := min1_root_N hR (by decide) (f (M + T + ω + 1))
    have hM'_reach : R 1 M' (f (M + T + ω + 1)) := root_mem (rowOneLaws_N hR (by decide)) _
    have hM'_le_fM : M' ≤ f M := csInf_le (OrderBot.bddBelow _) hf_R1_top
    let a' : O := f (M + a₀) - M'
    let t' : O := f (M + T) - M'
    let w' : O := f (M + T + ω) - M'
    let w1' : O := f (M + T + ω + 1) - M'
    have ha'_eq : M' + a' = f (M + a₀) := Ordinal.add_sub_cancel_of_le (hM'_le_fM.trans hlt_01.le)
    have ht'_eq : M' + t' = f (M + T) := Ordinal.add_sub_cancel_of_le (hM'_le_fM.trans (hlt_01.trans hlt_12).le)
    have hw'_eq : M' + w' = f (M + T + ω) :=
      Ordinal.add_sub_cancel_of_le (hM'_le_fM.trans (hlt_01.trans (hlt_12.trans hlt_23)).le)
    have hw1'_eq : M' + w1' = f (M + T + ω + 1) :=
      Ordinal.add_sub_cancel_of_le (hM'_le_fM.trans (hlt_01.trans (hlt_12.trans (hlt_23.trans hlt_34))).le)
    have ha'_pos : 0 < a' := lt_of_le_of_ne zero_le fun h0 => by
      rw [← h0, add_zero] at ha'_eq; exact (hM'_le_fM.trans_lt hlt_01).ne ha'_eq
    have ha'_lt_t' : a' < t' := (add_lt_add_iff_left M').1 (ha'_eq.symm ▸ ht'_eq.symm ▸ hlt_12)
    have ht'_lt_w' : t' < w' := (add_lt_add_iff_left M').1 (ht'_eq.symm ▸ hw'_eq.symm ▸ hlt_23)
    have hw'_lt_w1' : w' < w1' := (add_lt_add_iff_left M').1 (hw'_eq.symm ▸ hw1'_eq.symm ▸ hlt_34)
    have hR3' : R 3 a' t' :=
      (min1_shift_iff_N_all hR (by decide) hM'_min1 (by decide) le_rfl ha'_pos (ha'_pos.trans ha'_lt_t')).1
        (by rw [ha'_eq, ht'_eq]; exact hf_R3)
    have hT_le_t' : T ≤ t' := hRow a' t' ha'_lt_t' hR3'
    have hR1_w' : R 1 w' w1' :=
      (min1_shift_iff_N_all hR (by decide) hM'_min1 le_rfl (by decide)
        (ha'_pos.trans (ha'_lt_t'.trans ht'_lt_w'))
        (ha'_pos.trans (ha'_lt_t'.trans (ht'_lt_w'.trans hw'_lt_w1')))).1
        (by rw [hw'_eq, hw1'_eq]; exact hf_R1_ω)
    have hw'_lim : Order.IsSuccLimit w' :=
      Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 1) (by decide : 1 ≤ 3) hw'_lt_w1' hR1_w'
    have hTω_le_w' : T + ω ≤ w' := by
      have hT_lt_w' : T < w' := hT_le_t'.trans_lt ht'_lt_w'
      by_contra hlt
      push Not at hlt
      have hsub : w' - T < ω := sub_lt_of_lt_add_p hT_lt_w'.le hlt
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub
      cases k with
      | zero =>
        have hEq : w' = T := by
          have h1 := Ordinal.add_sub_cancel_of_le hT_lt_w'.le
          rw [hk, Nat.cast_zero, add_zero] at h1; exact h1.symm
        exact hT_lt_w'.ne' hEq
      | succ k' =>
        have hEq : w' = Order.succ (T + (k' : O)) := by
          have h1 := Ordinal.add_sub_cancel_of_le hT_lt_w'.le
          rw [hk, Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one] at h1
          exact h1.symm
        exact Order.not_isSuccLimit_succ (T + (k' : O)) (hEq ▸ hw'_lim)
    have hTω1_le_w1' : T + ω + 1 ≤ w1' :=
      Order.add_one_le_of_lt (hTω_le_w'.trans_lt hw'_lt_w1')
    have hM'_reach_r : R 1 M' (M' + (T + ω + 1)) :=
      rows_between1_p hR (by decide) le_self_add
        (hw1'_eq ▸ (add_le_add_iff_left M').2 hTω1_le_w1') hM'_reach
    have hM_le_M' : M ≤ M' := by
      by_contra hlt
      push Not at hlt
      exact hLeast_M M' hlt hM'_min1 hM'_reach_r
    have hM_le_fM : M ≤ f M := hM_le_M'.trans hM'_le_fM
    have hMT_le : M + T ≤ f (M + T) := by
      rw [← ht'_eq]; exact (add_le_add hM_le_M' hT_le_t')
    have hMTω_le : M + T + ω ≤ f (M + T + ω) := by
      rw [← hw'_eq, add_assoc]; exact add_le_add hM_le_M' hTω_le_w'
    have hTop_le : M + T + ω + 1 ≤ f (M + T + ω + 1) := by
      rw [← hw1'_eq, show M + T + ω + 1 = M + (T + ω + 1) by simp [add_assoc]]
      exact add_le_add hM_le_M' hTω1_le_w1'
    have hMa_le : M + a₀ ≤ f (M + a₀) := by
      rcases hM_le_M'.lt_or_eq with hM_lt_M' | hM_eq_M'
      · have hTop_lt_M' : M + T + ω + 1 < M' := by
          by_contra hle
          push Not at hle
          exact hM'_min1 M hM_lt_M' (rows_between1_p hR (by decide) hM_lt_M'.le hle hR1_top)
        have ha_lt_M' : M + a₀ < M' :=
          (((add_lt_add_iff_left M).2 ha₀_lt).trans (lt_add_pos_p (M + T) Ordinal.omega0_pos)).trans
            ((lt_add_one (M + T + ω)).trans hTop_lt_M')
        exact (ha_lt_M'.trans (hM'_le_fM.trans_lt hlt_01)).le
      · rw [← ha'_eq, ← hM_eq_M']
        apply (add_le_add_iff_left M).2
        rcases hT_le_t'.lt_or_eq with hT_lt_t' | hT_eq_t'
        · exfalso
          have hM_reach_fTop : R 1 M (f (M + T + ω + 1)) := hM_eq_M' ▸ hM'_reach
          have hTop_ge_fTop : f (M + T + ω + 1) ≤ M + (T + ω + 1) := by
            by_contra hgt
            push Not at hgt
            have hM_le_top : M ≤ M + (T + ω + 1) := le_self_add
            exact hLim.2.2.2.2.2.1 M hM_le_top (f (M + T + ω + 1)) hgt hM_reach_fTop
          have hw1'_le : w1' ≤ T + ω + 1 := by
            rw [← hw1'_eq, ← hM_eq_M'] at hTop_ge_fTop
            exact (add_le_add_iff_left M).1 hTop_ge_fTop
          have hw'_le : w' ≤ T + ω := Order.lt_add_one_iff.1 (hw'_lt_w1'.trans_le hw1'_le)
          have ht'_lt_Tω : t' < T + ω := ht'_lt_w'.trans_le hw'_le
          have ht'_lim : Order.IsSuccLimit t' :=
            Proofs.N61.strict_higher_row_target_isLimit hR (by decide : 2 ≤ 3) le_rfl ha'_lt_t' hR3'
          have hsub : t' - T < ω := sub_lt_of_lt_add_p hT_lt_t'.le ht'_lt_Tω
          obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub
          cases k with
          | zero =>
            have h1 := Ordinal.add_sub_cancel_of_le hT_lt_t'.le
            rw [hk, Nat.cast_zero, add_zero] at h1
            exact hT_lt_t'.ne h1
          | succ k' =>
            have h1 := Ordinal.add_sub_cancel_of_le hT_lt_t'.le
            rw [hk, Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one] at h1
            exact Order.not_isSuccLimit_succ (T + (k' : O)) (h1 ▸ ht'_lim)
        · exact ha₀_min a' (hT_eq_t' ▸ ha'_lt_t') (hT_eq_t' ▸ hR3')
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [hM_le_fM, hMa_le, hMT_le, hMTω_le, hTop_le]
  have hW_ne : W.Nonempty := by simp [W]
  have hW_max : W.max' hW_ne = M + T + ω + 1 := by
    apply le_antisymm
    · refine Finset.max'_le W hW_ne _ fun x hx => ?_
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (le_self_add.trans le_self_add).trans (lt_add_one _).le
      · exact (((add_le_add_iff_left M).2 ha₀_lt.le).trans le_self_add).trans (lt_add_one _).le
      · exact le_self_add.trans (lt_add_one _).le
      · exact (lt_add_one _).le
      · exact le_rfl
    · exact Finset.le_max' W _ hTop_in
  refine ⟨hW_iso, ⟨W, hM_in, hW_iso⟩, ⟨W, hW_ne, hW_iso, hW_max⟩, ?_, ?_, ?_⟩
  · simpa [M, add_assoc] using hLim.2.2.2.2.1
  · simpa [M, add_assoc] using hLim.2.2.2.2.2.1
  · simpa [M, add_assoc] using hLim.2.2.2.2.2.2

end Walls3ConcreteLimit

/-! ### Section 6: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmega1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSq2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaCube : NONote := ⟨ONote.oadd cThree.val 1 ONote.zero, by decide⟩
private def cOmegaCube3 : NONote := ⟨ONote.oadd cThree.val 1 cThree.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd cOmega.val 1 cOmega.val, by decide⟩
private def cOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cOne.val), by decide⟩

/-- Kernel-checked `R1Calculator` verification below `ε₀`:
- `endpoint ω = ω + 1`, `ω ≤₁ ω + 1`;
- `endpoint (ω²) = ω² + 2`, `endpoint (ω³) = ω³ + 3`;
- `endpoint (ω^ω) = ω^ω + ω + 1`, with `ω^ω ≤₁ ω^ω + ω` and `ω^ω + ω ≤₁ ω^ω + ω + 1`. -/
theorem r1calc_omega_pow_omega_closure_checks :
    endpoint cOmega.val = cOmega1.val ∧
    intervalCheck cOmega cOmega1 = true ∧
    endpoint cOmegaSq.val = cOmegaSq2.val ∧
    endpoint cOmegaCube.val = cOmegaCube3.val ∧
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega = true ∧
    intervalCheck cOmegaPowOmegaPlusOmega cOmegaPowOmegaPlusOmega1 = true := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.rows1_limit_of_isLimitOfHardWalls_min1_reach
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.omega_succ_mem_maxIsoCoreN
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.hardWall_tower_mul_omega_eq_next
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.root_absorb_omega_pow_tower
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.root_absorb_omega_pow_maxIsoCoreN
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.mul_omega_pow_omega_lift_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.mul_omega_pow_omega_lift_maxIsoCoreN
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.leastNonPosWall_root_closed_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.leastOutside_closed_mul_omega_pow_omega_of_min1
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.walls3_mul_omega_pow_omega_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure.r1calc_omega_pow_omega_closure_checks
