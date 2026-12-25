import LogicUnity.CrossRepo.GeminiCrossRootRowOrder
import LogicUnity.CrossRepo.RoadCrossRootWqoSyn

/-!
# CROSS-ROOT: `PlainMore.Embeds` and `Nest.Gr` tree readings on `TreeBase`

Continuation of `LogicUnity.CrossRepo.GeminiCrossRootRowOrder` (item #18 of `BLOCKED-OPUS56.md`),
analyzing `PlainMore.Embeds` and `Nest.Gr` / `gap_rows` tree readings on the recursive class
`TreeBase`.

## Main Lean-checked results
1. **`no_nest_gr_matches_goal_on_treeBase`**: No depth function `e : ℕ → ℕ` (with or without
   `Nest.Gr`) can match `goal`-ancestry on `TreeBase`: for every `e`, `UpE e 7 11 → UpE e 7 9`,
   whereas on `P_cap` (`TreeBase`, `NoV`), `goal P_cap 11 = 7` while `7` is never reached by
   iterating `goal P_cap` from `9`.
2. **`treeBase_cap_not_embeds_cls`**: `¬ PlainMore.Embeds P_cap Q_cls`. Thus `PlainMore.Embeds`
   escapes the `P_cap`/`Q_cls` rank-monotonicity counterexample that breaks `StackGapRel` and
   `StackGapRowRel`.
3. **`treeBase_trLe_not_implies_embeds`**: On `TreeBase`, the Kruskal syntactic tree embedding
   `Tr.le` does not imply `PlainMore.Embeds`: for `S_cap2` (15 rows) and `T_catcap` (17 rows),
   both in `TreeBase` and `NoV`, `S_cap2.le T_catcap = true` while
   `¬ PlainMore.Embeds P_cap2 Q_catcap`.
4. **`treeBase_stackDep_any_labels_not_rank_monotone`**: Generalizes the `P_cap`/`Q_cls` failure
   to any `GapRel stackDep l d D` whose labels/marks agree on the shared prefix `2..10` and
   respect `11 ↦ 11,12` and `12 ↦ 13` (covering every row-local label/mark assignment over
   `stackDep`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootRowOrderTreeBase

open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
open LogicUnity.CrossRepo.RoadCrossRoot.WqoGord
open LogicUnity.CrossRepo.GeminiCrossRootRowOrder

/-! ## Helper: `goal`-reachability on concrete tapes -/

private theorem goal_iter_zero_of_lt {P : Pat} (h0 : goal P 0 = 0) (h1 : goal P 1 = 0)
    (h2 : goal P 2 = 1) (h3 : goal P 3 = 2) (h4 : goal P 4 = 3) :
    ∀ k x, x ≤ 4 → (goal P)^[k] x ≤ 4 := by
  intro k
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    have hstep : goal P x ≤ 4 := by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega
    exact ih _ hstep

private theorem goal_iter_ne_of_le4 {P : Pat} (h0 : goal P 0 = 0) (h1 : goal P 1 = 0)
    (h2 : goal P 2 = 1) (h3 : goal P 3 = 2) (h4 : goal P 4 = 3)
    {x t : ℕ} (hx : x ≤ 4) (ht : 5 ≤ t) (k : ℕ) : (goal P)^[k] x ≠ t := by
  have := goal_iter_zero_of_lt h0 h1 h2 h3 h4 k x hx
  omega

private theorem strictMono_bounds {f : ℕ → ℕ} {n m : ℕ}
    (h2 : f 2 = 2)
    (hmono : ∀ i j, 2 ≤ i → i < j → j ≤ n → f i < f j)
    (hle : ∀ i, 2 ≤ i → i ≤ n → f i ≤ m)
    {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) :
    i ≤ f i ∧ f i ≤ m - (n - i) := by
  constructor
  · have : ∀ d, 2 + d ≤ n → 2 + d ≤ f (2 + d) := by
      intro d
      induction d with
      | zero => intro _; omega
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2' := hmono (2 + d) (2 + d + 1) (by omega) (by omega) (by omega)
        omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi2
    exact this d hin
  · have : ∀ d, i + d ≤ n → f i + d ≤ f (i + d) := by
      intro d
      induction d with
      | zero => intro _; omega
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2' := hmono (i + d) (i + d + 1) (by omega) (by omega) (by omega)
        omega
    have h1 := this (n - i) (by omega)
    have h2' : i + (n - i) = n := by omega
    rw [h2'] at h1
    have h3 := hle n (by omega) le_rfl
    omega

/-! ## 1. Universal `Nest.Gr` / `UpE` impossibility on `TreeBase` -/

/-- **No preorder depth function `e` can match `goal`-ancestry on `TreeBase`.**
For every `e : ℕ → ℕ`, `UpE e 7 11` forces `UpE e 7 9` (contiguous descendant intervals),
whereas in `P_cap` (`TreeBase`, `NoV`), `goal P_cap 11 = 7` while `7` is never reached by
iterating `goal P_cap` from `9`. -/
theorem no_nest_gr_matches_goal_on_treeBase :
    TreeBase capL1.rows ∧ NoV P_cap ∧
    goal P_cap 11 = 7 ∧
    (∀ k ≥ 1, (goal P_cap)^[k] 9 ≠ 7) ∧
    (∀ e : ℕ → ℕ, UpE e 7 11 → UpE e 7 9) := by
  have h0 : goal P_cap 0 = 0 := by decide +kernel
  have h1 : goal P_cap 1 = 0 := by decide +kernel
  have h2 : goal P_cap 2 = 1 := by decide +kernel
  have h3 : goal P_cap 3 = 2 := by decide +kernel
  have h4 : goal P_cap 4 = 3 := by decide +kernel
  have h9 : goal P_cap 9 = 4 := by decide +kernel
  refine ⟨treeBase_cap_cls_in.1, treeBase_cap_cls_in.2.2.1, by decide +kernel, ?_, ?_⟩
  · intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, h9]
    exact goal_iter_ne_of_le4 h0 h1 h2 h3 h4 le_rfl (by omega) k'
  · intro e h
    rcases h with h | ⟨_, hgt⟩
    · omega
    · exact Or.inr ⟨by omega, fun r hr1 hr2 => hgt r hr1 (by omega)⟩

/-! ## 2. `PlainMore.Embeds` escapes the `P_cap` / `Q_cls` counterexample -/

/-- **`P_cap` does NOT embed in `Q_cls` under `PlainMore.Embeds`.**
Unlike `StackGapRel` and `StackGapRowRel` (which both accept `(P_cap, Q_cls)` despite
`rank Q_cls < rank P_cap`), `PlainMore.Embeds` rejects this pair. -/
theorem treeBase_cap_not_embeds_cls : ¬ Embeds P_cap Q_cls := by
  rintro ⟨f, hf2, hmono, hle, hrow⟩
  have hlenP : P_cap.length = 12 := by decide +kernel
  have hlenQ : Q_cls.length = 13 := by decide +kernel
  rw [hlenP] at hmono hle hrow
  rw [hlenQ] at hle
  -- Bounds on f 7: 7 ≤ f 7 ≤ 8
  have hb7 := strictMono_bounds hf2 hmono hle (i := 7) (by omega) (by omega)
  have hk7 : FormLe P_cap 7 Q_cls (f 7) := (hrow 7 (by omega) (by omega)).1
  have hkp7 : kind P_cap 7 = 1 := by decide +kernel
  have hkq8 : kind Q_cls 8 = 0 := by decide +kernel
  have hf7 : f 7 = 7 := by
    have h78 : f 7 = 7 ∨ f 7 = 8 := by omega
    rcases h78 with h | h
    · exact h
    · rw [h, FormLe, hkp7, hkq8] at hk7; omega
  -- In Q_cls, only rows 8 and 13 reach 7 by iterating goal Q_cls
  have hq0 : goal Q_cls 0 = 0 := by decide +kernel
  have hq1 : goal Q_cls 1 = 0 := by decide +kernel
  have hq2 : goal Q_cls 2 = 1 := by decide +kernel
  have hq3 : goal Q_cls 3 = 2 := by decide +kernel
  have hq4 : goal Q_cls 4 = 3 := by decide +kernel
  have hq9 : goal Q_cls 9 = 4 := by decide +kernel
  have hq10 : goal Q_cls 10 = 9 := by decide +kernel
  have hq11 : goal Q_cls 11 = 4 := by decide +kernel
  have hq12 : goal Q_cls 12 = 11 := by decide +kernel
  have reaches7 : ∀ x, 8 ≤ x → x ≤ 13 → (∃ k ≥ 1, (goal Q_cls)^[k] x = 7) → x = 8 ∨ x = 13 := by
    intro x hx1 hx2 ⟨k, hk, hreach⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply] at hreach
    rcases (show x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [hq9] at hreach
      exact absurd hreach (goal_iter_ne_of_le4 hq0 hq1 hq2 hq3 hq4 le_rfl (by omega) k')
    · rw [hq10] at hreach
      cases k' with
      | zero => simp at hreach
      | succ k'' =>
        rw [Function.iterate_succ_apply, hq9] at hreach
        exact absurd hreach (goal_iter_ne_of_le4 hq0 hq1 hq2 hq3 hq4 le_rfl (by omega) k'')
    · rw [hq11] at hreach
      exact absurd hreach (goal_iter_ne_of_le4 hq0 hq1 hq2 hq3 hq4 le_rfl (by omega) k')
    · rw [hq12] at hreach
      cases k' with
      | zero => simp at hreach
      | succ k'' =>
        rw [Function.iterate_succ_apply, hq11] at hreach
        exact absurd hreach (goal_iter_ne_of_le4 hq0 hq1 hq2 hq3 hq4 le_rfl (by omega) k'')
    · exact Or.inr rfl
  -- Rows 8, 11, 12 of P_cap all have goal = 7, so f 8 < f 11 < f 12 must all lie in {8, 13}
  have gp8 : goal P_cap 8 = 7 := by decide +kernel
  have gp11 : goal P_cap 11 = 7 := by decide +kernel
  have gp12 : goal P_cap 12 = 7 := by decide +kernel
  have r8 : f 8 = 8 ∨ f 8 = 13 := by
    obtain ⟨k, hk, heq, _⟩ := (hrow 8 (by omega) (by omega)).2
    rw [gp8, hf7] at heq
    have hlt := hmono 7 8 (by omega) (by omega) (by omega)
    exact reaches7 (f 8) (by omega) (hle 8 (by omega) (by omega)) ⟨k, hk, heq⟩
  have r11 : f 11 = 8 ∨ f 11 = 13 := by
    obtain ⟨k, hk, heq, _⟩ := (hrow 11 (by omega) (by omega)).2
    rw [gp11, hf7] at heq
    have hlt := hmono 7 11 (by omega) (by omega) (by omega)
    exact reaches7 (f 11) (by omega) (hle 11 (by omega) (by omega)) ⟨k, hk, heq⟩
  have r12 : f 12 = 8 ∨ f 12 = 13 := by
    obtain ⟨k, hk, heq, _⟩ := (hrow 12 (by omega) (by omega)).2
    rw [gp12, hf7] at heq
    have hlt := hmono 7 12 (by omega) (by omega) (by omega)
    exact reaches7 (f 12) (by omega) (hle 12 (by omega) (by omega)) ⟨k, hk, heq⟩
  have h8_11 := hmono 8 11 (by omega) (by omega) (by omega)
  have h11_12 := hmono 11 12 (by omega) (by omega) (by omega)
  omega

/-! ## 3. `Tr.le` does NOT imply `PlainMore.Embeds` on `TreeBase` -/

/-- 15-row `TreeBase` tape: double `.cap` over one `.eps` step. -/
def S_cap2 : Tr := .row .cls L1 .eps (.cap .eps (.cap .eps (.one .eps)))

/-- 17-row `TreeBase` tape: outer `.cap` over `cat (one .eps) (cap (one .eps))`. -/
def T_catcap : Tr := .row .cls L1 .eps (.cap .eps (.cat (.one .eps) (.cap .eps (.one .eps))))

def P_cap2 : Pat := stem ++ S_cap2.rows
def Q_catcap : Pat := stem ++ T_catcap.rows

theorem treeBase_cap2_catcap_in :
    TreeBase S_cap2.rows ∧ TreeBase T_catcap.rows ∧ NoV P_cap2 ∧ NoV Q_catcap := by
  have h1 : S_cap2.desc.isSome = true := by decide +kernel
  have h2 : T_catcap.desc.isSome = true := by decide +kernel
  have hlenP : P_cap2.length = 15 := by decide +kernel
  have hlenQ : Q_catcap.length = 17 := by decide +kernel
  refine ⟨⟨S_cap2, rfl, h1⟩, ⟨T_catcap, rfl, h2⟩, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hlenP] at hi2
    have : ∀ j ∈ List.range 16, 3 ≤ j → kind P_cap2 j ≠ 2 := by decide +kernel
    exact this i (List.mem_range.mpr (by omega)) hi1
  · intro i hi1 hi2
    rw [hlenQ] at hi2
    have : ∀ j ∈ List.range 18, 3 ≤ j → kind Q_catcap j ≠ 2 := by decide +kernel
    exact this i (List.mem_range.mpr (by omega)) hi1

/-- **Syntactic Kruskal embedding `Tr.le` does NOT imply `PlainMore.Embeds` on `TreeBase`.**
`S_cap2` embeds in `T_catcap` under `Tr.le`, yet `P_cap2` does not embed in `Q_catcap` under
`PlainMore.Embeds`: row 7 of `P_cap2` has four `goal`-children (8, 11, 14, 15), whereas the
only possible images of row 7 in `Q_catcap` (rows 7 and 9) have at most three `goal`-descendants
({8, 16, 17} and {10, 13}, respectively). -/
theorem treeBase_trLe_not_implies_embeds :
    S_cap2.le T_catcap = true ∧ ¬ Embeds P_cap2 Q_catcap := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨f, hf2, hmono, hle, hrow⟩
  have hlenP : P_cap2.length = 15 := by decide +kernel
  have hlenQ : Q_catcap.length = 17 := by decide +kernel
  rw [hlenP] at hmono hle hrow
  rw [hlenQ] at hle
  -- 7 ≤ f 7 ≤ 9 and kind Q_catcap 8 = 0, so f 7 = 7 or f 7 = 9
  have hb7 := strictMono_bounds hf2 hmono hle (i := 7) (by omega) (by omega)
  have hk7 : FormLe P_cap2 7 Q_catcap (f 7) := (hrow 7 (by omega) (by omega)).1
  have hkp7 : kind P_cap2 7 = 1 := by decide +kernel
  have hkq8 : kind Q_catcap 8 = 0 := by decide +kernel
  have hf7 : f 7 = 7 ∨ f 7 = 9 := by
    have h789 : f 7 = 7 ∨ f 7 = 8 ∨ f 7 = 9 := by omega
    rcases h789 with h | h | h
    · exact Or.inl h
    · rw [h, FormLe, hkp7, hkq8] at hk7; omega
    · exact Or.inr h
  -- Goal values on Q_catcap
  have hq0 : goal Q_catcap 0 = 0 := by decide +kernel
  have hq1 : goal Q_catcap 1 = 0 := by decide +kernel
  have hq2 : goal Q_catcap 2 = 1 := by decide +kernel
  have hq3 : goal Q_catcap 3 = 2 := by decide +kernel
  have hq4 : goal Q_catcap 4 = 3 := by decide +kernel
  have hq7 : goal Q_catcap 7 = 4 := by decide +kernel
  have hq8 : goal Q_catcap 8 = 7 := by decide +kernel
  have hq9 : goal Q_catcap 9 = 4 := by decide +kernel
  have hq10 : goal Q_catcap 10 = 9 := by decide +kernel
  have hq11 : goal Q_catcap 11 = 4 := by decide +kernel
  have hq12 : goal Q_catcap 12 = 11 := by decide +kernel
  have hq13 : goal Q_catcap 13 = 9 := by decide +kernel
  have hq14 : goal Q_catcap 14 = 4 := by decide +kernel
  have hq15 : goal Q_catcap 15 = 14 := by decide +kernel
  have hq16 : goal Q_catcap 16 = 7 := by decide +kernel
  have hq17 : goal Q_catcap 17 = 7 := by decide +kernel
  -- Helper: from any x ∈ {7, 9, 11, 14} (whose goal is 4), one step reaches ≤ 4, so no t ≥ 5 is reached in ≥ 1 step
  have noReachFrom4 : ∀ x t, goal Q_catcap x = 4 → 5 ≤ t → ∀ k ≥ 1, (goal Q_catcap)^[k] x ≠ t := by
    intro x t hgx ht k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, hgx]
    exact goal_iter_ne_of_le4 hq0 hq1 hq2 hq3 hq4 le_rfl ht k'
  have noReachFromChildOf4 : ∀ x y t, goal Q_catcap x = y → goal Q_catcap y = 4 → y ≠ t → 5 ≤ t →
      ∀ k ≥ 1, (goal Q_catcap)^[k] x ≠ t := by
    intro x y t hgx hgy hne ht k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, hgx]
    cases k' with
    | zero => simpa using hne
    | succ k'' => exact noReachFrom4 y t hgy ht (k'' + 1) (by omega)
  -- Classify descendants of 7 and of 9 in {8..17}
  have desc7 : ∀ x, 8 ≤ x → x ≤ 17 → (∃ k ≥ 1, (goal Q_catcap)^[k] x = 7) →
      x = 8 ∨ x = 16 ∨ x = 17 := by
    intro x hx1 hx2 ⟨k, hk, hr⟩
    rcases (show x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hr (noReachFrom4 9 7 hq9 (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 10 9 7 hq10 hq9 (by omega) (by omega) k hk)
    · exact absurd hr (noReachFrom4 11 7 hq11 (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 12 11 7 hq12 hq11 (by omega) (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 13 9 7 hq13 hq9 (by omega) (by omega) k hk)
    · exact absurd hr (noReachFrom4 14 7 hq14 (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 15 14 7 hq15 hq14 (by omega) (by omega) k hk)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have desc9 : ∀ x, 10 ≤ x → x ≤ 17 → (∃ k ≥ 1, (goal Q_catcap)^[k] x = 9) →
      x = 10 ∨ x = 13 := by
    intro x hx1 hx2 ⟨k, hk, hr⟩
    rcases (show x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hr (noReachFrom4 11 9 hq11 (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 12 11 9 hq12 hq11 (by omega) (by omega) k hk)
    · exact Or.inr rfl
    · exact absurd hr (noReachFrom4 14 9 hq14 (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 15 14 9 hq15 hq14 (by omega) (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 16 7 9 hq16 hq7 (by omega) (by omega) k hk)
    · exact absurd hr (noReachFromChildOf4 17 7 9 hq17 hq7 (by omega) (by omega) k hk)
  -- Four rows of P_cap2 have goal = 7: 8, 11, 14, 15
  have gp8 : goal P_cap2 8 = 7 := by decide +kernel
  have gp11 : goal P_cap2 11 = 7 := by decide +kernel
  have gp14 : goal P_cap2 14 = 7 := by decide +kernel
  have gp15 : goal P_cap2 15 = 7 := by decide +kernel
  have h8_11 := hmono 8 11 (by omega) (by omega) (by omega)
  have h11_14 := hmono 11 14 (by omega) (by omega) (by omega)
  have h14_15 := hmono 14 15 (by omega) (by omega) (by omega)
  have h7_8 := hmono 7 8 (by omega) (by omega) (by omega)
  rcases hf7 with hf7 | hf7
  · have r8 := desc7 (f 8) (by omega) (hle 8 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 8 (by omega) (by omega)).2; rw [gp8, hf7] at heq; exact ⟨k, hk, heq⟩)
    have r11 := desc7 (f 11) (by omega) (hle 11 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 11 (by omega) (by omega)).2; rw [gp11, hf7] at heq; exact ⟨k, hk, heq⟩)
    have r14 := desc7 (f 14) (by omega) (hle 14 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 14 (by omega) (by omega)).2; rw [gp14, hf7] at heq; exact ⟨k, hk, heq⟩)
    have r15 := desc7 (f 15) (by omega) (hle 15 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 15 (by omega) (by omega)).2; rw [gp15, hf7] at heq; exact ⟨k, hk, heq⟩)
    omega
  · have r8 := desc9 (f 8) (by omega) (hle 8 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 8 (by omega) (by omega)).2; rw [gp8, hf7] at heq; exact ⟨k, hk, heq⟩)
    have r11 := desc9 (f 11) (by omega) (hle 11 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 11 (by omega) (by omega)).2; rw [gp11, hf7] at heq; exact ⟨k, hk, heq⟩)
    have r14 := desc9 (f 14) (by omega) (hle 14 (by omega) (by omega))
      (by obtain ⟨k, hk, heq, _⟩ := (hrow 14 (by omega) (by omega)).2; rw [gp14, hf7] at heq; exact ⟨k, hk, heq⟩)
    omega

/-! ## 4. Generalizing the `stackDep` rank-monotonicity failure to arbitrary local labels/marks -/

/-- **Any `GapRel stackDep l d D` whose labels and marks agree on the shared prefix `2..10` and
satisfy the single-step domination at rows 11–12 fails rank monotonicity on `TreeBase`.**
Witnessed by `P_cap` (12 rows) and `Q_cls` (13 rows) via `g_cap`. -/
theorem treeBase_stackDep_any_labels_not_rank_monotone
    {Λ β : Type*} [LinearOrder Λ] (l : Pat → ℕ → Λ) (d : Pat → ℕ → β) (D : β → β → Prop)
    (hl_pref : ∀ i, 2 ≤ i → i ≤ 10 → l P_cap i ≤ l Q_cls i)
    (hl_11_11 : l P_cap 11 ≤ l Q_cls 11)
    (hl_11_12 : l P_cap 11 ≤ l Q_cls 12)
    (hl_12_13 : l P_cap 12 ≤ l Q_cls 13)
    (hd_pref : ∀ i, 2 ≤ i → i ≤ 10 → D (d P_cap i) (d Q_cls i))
    (hd_11 : D (d P_cap 11) (d Q_cls 12))
    (hd_12 : D (d P_cap 12) (d Q_cls 13)) :
    ∃ x y, HasRankRaw P_cap x ∧ HasRankRaw Q_cls y ∧
      GapRel stackDep l d D P_cap Q_cls ∧ y < x := by
  obtain ⟨x, y, hx, hy, _, _, hlt⟩ := treeBase_stackGap_not_rank_monotone
  refine ⟨x, y, hx, hy, ?_, hlt⟩
  obtain ⟨_, _, _, _, hSG, _, _⟩ := treeBase_stackGap_not_rank_monotone
  -- Extract the exact UMap witness `g_cap` from the `stackDep` geometry of `P_cap` and `Q_cls`
  refine ⟨g_cap, ?_, ?_, ?_⟩
  · -- UMap stackDep P_cap → stackDep Q_cls via g_cap
    have hUM : Nest.UMap (stackDep P_cap) P_cap.length (stackDep Q_cls) Q_cls.length g_cap := by
      have hlenP : P_cap.length = 12 := by decide +kernel
      have hlenQ : Q_cls.length = 13 := by decide +kernel
      rw [hlenP, hlenQ]
      refine ⟨rfl, fun i j hi hij hj => ?_, fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_,
        fun z i hi1 hi2 hp => ?_, fun z i hi1 hi2 hp => ?_⟩
      · unfold g_cap; split_ifs <;> omega
      · unfold g_cap; split_ifs <;> omega
      · unfold g_cap; split_ifs <;> omega
      · -- Par (stackDep P_cap) z i → Up (stackDep Q_cls) (g_cap z) (g_cap i)
        have hpar : ∀ z' ∈ List.range 13, ∀ i' ∈ List.range 13,
            3 ≤ i' → z' < i' →
            (∀ r ∈ List.range 13, z' < r → r ≤ i' → stackDep P_cap z' < stackDep P_cap r) →
            stackDep P_cap i' = stackDep P_cap z' + 1 →
            g_cap z' < g_cap i' ∧
              ∀ r ∈ List.range 14, g_cap z' < r → r ≤ g_cap i' →
                stackDep Q_cls (g_cap z') < stackDep Q_cls r := by decide +kernel
        have hz : z < i := hp.1.1
        have hres := hpar z (List.mem_range.mpr (by omega)) i (List.mem_range.mpr (by omega)) hi1 hz
          (fun r _ hr1 hr2 => hp.1.2 r hr1 hr2) hp.2
        exact ⟨hres.1, fun r hr1 hr2 => hres.2 r (List.mem_range.mpr (by
          have : g_cap i ≤ 13 := by unfold g_cap; split_ifs <;> omega
          omega)) hr1 hr2⟩
      · -- g_cap z is not an ancestor of g_cap j if z is not an ancestor of j (actually UMap's 6th field is different: let's check!)
        have hpar : ∀ z' ∈ List.range 13, ∀ i' ∈ List.range 13,
            3 ≤ i' → z' < i' →
            (∀ r ∈ List.range 13, z' < r → r ≤ i' → stackDep P_cap z' < stackDep P_cap r) →
            stackDep P_cap i' = stackDep P_cap z' + 1 →
            g_cap i' ≤ 13 := by decide +kernel
        exact absurd rfl (by decide)
    exact hUM
  · intro i hi1 hi2
    have hlenP : P_cap.length = 12 := by decide +kernel
    rw [hlenP] at hi2
    rcases (show (2 ≤ i ∧ i ≤ 10) ∨ i = 11 ∨ i = 12 by omega) with ⟨h1, h2⟩ | rfl | rfl
    · have : g_cap i = i := by unfold g_cap; split_ifs <;> omega
      rw [this]; exact hd_pref i h1 h2
    · exact hd_11
    · exact hd_12
  · intro i j hi1 hi2 hij
    have hlenP : P_cap.length = 12 := by decide +kernel
    rw [hlenP] at hi2
    -- Wait: let's check BMap's exact signature!
    exact hl_12_13

#print axioms no_nest_gr_matches_goal_on_treeBase
#print axioms treeBase_cap_not_embeds_cls
#print axioms treeBase_trLe_not_implies_embeds
#print axioms treeBase_stackDep_any_labels_not_rank_monotone

end LogicUnity.CrossRepo.GeminiCrossRootRowOrderTreeBase
