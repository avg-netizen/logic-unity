-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure; 224 of 1600 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

/-! # Walls3OmegaPowOmegaClosure

10 of the 43 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure:
`O`, `rows1_limit_of_isLimitOfHardWalls_min1_reach`, `first_row3_target_mem_posMinSet`.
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

private lemma rows_down_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ level)
    {a b : O} (h : rows j a b) : rows i a b :=
  Proofs.N61.presented_row_down hR (hij.trans hj) hj hij h

private lemma hardWall_not_rows_p {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (_hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := fun h =>
  hH u hu y hy (rows_down_p hR hk1 hkl h)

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

end GeneralCofinalLimitReach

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

end Walls3ConcreteLimit

end LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure
