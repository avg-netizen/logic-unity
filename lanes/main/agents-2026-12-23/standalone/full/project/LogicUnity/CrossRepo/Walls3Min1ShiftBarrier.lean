-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3Min1ShiftBarrier; 849 of 1636 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

/-! # Walls3Min1ShiftBarrier

17 of the 38 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3Min1ShiftBarrier:
`O`, `min1_not_rows_ge_two_N`, `min1_shift_iff_N`, `leastNonPosWall_sub_hardWall`,
`leastNonPosWall_dichotomy`, `min1_root_N`.
-/

namespace LogicUnity.CrossRepo.Walls3Min1ShiftBarrier

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma mul_omega_eq_iSup {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩

private lemma one_add_omega0 : (1 : O) + ω = ω := by
  simp

variable {level : ℕ} {rows : Rows}

/-! ### 1. General Pure-`R_n` `Min1` Shift Isomorphism (`min1_shift_iff_N`) -/

section Min1Shift

/-- Positive-only shift hypothesis below `β`: `rows k (κ + a) (κ + b) ↔ rows k a b`
for all `0 < a ≤ b < β` and `1 ≤ k ≤ level`. -/
def ShiftBelowPosN (rows : Rows) (level : ℕ) (κ β : O) : Prop :=
  ∀ a b : O, 0 < a → a ≤ b → b < β → ∀ k : ℕ, 1 ≤ k → k ≤ level →
    (rows k (κ + a) (κ + b) ↔ rows k a b)

/-- No successor ordinal has a strict row-1 (or higher-row) extension in any pure `R_level` (`level ≥ 1`). -/
theorem not_rows_succ_left_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) {a b : O} (hlt : a + 1 < b) :
    ¬ rows k (a + 1) b := by
  intro h
  have h1 : rows 1 (a + 1) b := rows_down_N hR hl hkl hk1 h
  have hlim : Order.IsSuccLimit (a + 1) :=
    strict_row_source_isLimit hR (by decide : 0 < 1) hl hlt h1
  rw [← Order.succ_eq_add_one] at hlim
  exact Order.not_isSuccLimit_succ a hlim

/-- `1` is a hard wall in every pure `R_level` presentation (`level ≥ 1`). -/
theorem hardWall_one_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    Wall (rows 1) 1 := by
  intro u hu y hy hr
  rcases eq_zero_or_pos u with rfl | hu0
  · exact hardWall_zero_N hR hl 0 le_rfl y (zero_lt_one.trans hy) hr
  · have hu1 : u = 1 := le_antisymm hu (Order.one_le_iff_pos.2 hu0)
    subst hu1
    have hy' : (0 : O) + 1 < y := by simpa using hy
    have hr' : rows 1 ((0 : O) + 1) y := by simpa using hr
    exact not_rows_succ_left_N hR hl le_rfl hl hy' hr'

/-- For any `Min1 (rows 1) κ`, no `u < κ` can reach `y ≥ κ` by any row `1 ≤ r ≤ level`. -/
theorem min1_not_rows_lt_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ : O} (hκ : Min1 (rows 1) κ) {r : ℕ} (hr1 : 1 ≤ r) (hrl : r ≤ level)
    {u y : O} (hu : u < κ) (hy : κ ≤ y) : ¬ rows r u y := by
  intro hr
  have h1 : rows 1 u y := rows_down_N hR hl hrl hr1 hr
  have h1κ : rows 1 u κ := (rowOneLaws_N hR hl).between h1 hu.le hy
  exact hκ u hu h1κ

/-- For any `Min1 (rows 1) κ` and `2 ≤ r ≤ level`, `κ` has no strict `rows r`-successor. -/
theorem min1_not_rows_ge_two_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ y : O} (hκ : Min1 (rows 1) κ) {r : ℕ} (hr2 : 2 ≤ r) (hrl : r ≤ level)
    (hlt : κ < y) : ¬ rows r κ y := by
  intro hr
  have h2 : rows 2 κ y := rows_down_N hR (hr2.trans hrl) hrl hr2 hr
  exact not_rowTwo_of_min1 hR hl (hr2.trans hrl) hκ hlt h2

/-- Atomic type congruence across `κ` when `Min1 (rows 1) κ`, `ShiftBelowPosN rows level κ β`,
and `∀ d, 0 < d → d < β → rows 1 κ (κ + d)`.
Crucially, low slots must agree on whether they equal `κ`. -/
theorem sameTypeN_min1_reach (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ β : O} (hκ : Min1 (rows 1) κ) (hS : ShiftBelowPosN rows level κ β)
    (hreach : ∀ d : O, 0 < d → d < β → rows 1 κ (κ + d))
    {n : ℕ} {v v' w w' : ℕ → O} (L : ℕ → Prop)
    (hsplit : ∀ i < n, (L i → v i ≤ κ ∧ v' i ≤ κ ∧ (v i = κ ↔ v' i = κ)) ∧
      (¬ L i → v i = κ + w i ∧ v' i = κ + w' i))
    (hlow : ∀ i < n, ∀ j < n, L i → L j →
      (v i ≤ v j ↔ v' i ≤ v' j) ∧
      ∀ r, 1 ≤ r → r ≤ level → (rows r (v i) (v j) ↔ rows r (v' i) (v' j)))
    (hw : ∀ i < n, ¬ L i → 0 < w i ∧ w i < β)
    (hw' : ∀ i < n, ¬ L i → 0 < w' i ∧ w' i < β)
    (hhigh : ∀ i < n, ∀ j < n, ¬ L i → ¬ L j →
      (w i ≤ w j ↔ w' i ≤ w' j) ∧
      ∀ r, 1 ≤ r → r ≤ level → (rows r (w i) (w j) ↔ rows r (w' i) (w' j))) :
    SameTypeN rows level n v v' := by
  intro i hi j hj
  by_cases hLi : L i <;> by_cases hLj : L j
  · exact hlow i hi j hj hLi hLj
  · obtain ⟨hvi, hvi', hκeq⟩ := (hsplit i hi).1 hLi
    obtain ⟨hvj, hvj'⟩ := (hsplit j hj).2 hLj
    obtain ⟨hwj0, hwjβ⟩ := hw j hj hLj
    obtain ⟨hwj'0, hwj'β⟩ := hw' j hj hLj
    have hlt_ij : v i < v j := hvi.trans_lt (hvj ▸ lt_add_pos_N κ hwj0)
    have hlt_ij' : v' i < v' j := hvi'.trans_lt (hvj' ▸ lt_add_pos_N κ hwj'0)
    refine ⟨iff_of_true hlt_ij.le hlt_ij'.le, fun r hr1 hrl => ?_⟩
    by_cases hviκ : v i = κ
    · have hvi'κ : v' i = κ := hκeq.1 hviκ
      rw [hviκ, hvi'κ, hvj, hvj']
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · exact iff_of_true (hreach (w j) hwj0 hwjβ) (hreach (w' j) hwj'0 hwj'β)
      · exact iff_of_false
          (min1_not_rows_ge_two_N hR hl hκ hr2 hrl (lt_add_pos_N κ hwj0))
          (min1_not_rows_ge_two_N hR hl hκ hr2 hrl (lt_add_pos_N κ hwj'0))
    · have hvi_lt : v i < κ := lt_of_le_of_ne hvi hviκ
      have hvi'_lt : v' i < κ := lt_of_le_of_ne hvi' (fun h => hviκ (hκeq.2 h))
      exact iff_of_false
        (min1_not_rows_lt_N hR hl hκ hr1 hrl hvi_lt (hvj ▸ le_self_add))
        (min1_not_rows_lt_N hR hl hκ hr1 hrl hvi'_lt (hvj' ▸ le_self_add))
  · obtain ⟨hvi, hvi'⟩ := (hsplit i hi).2 hLi
    obtain ⟨hvj, hvj', _⟩ := (hsplit j hj).1 hLj
    obtain ⟨hwi0, _⟩ := hw i hi hLi
    obtain ⟨hwi'0, _⟩ := hw' i hi hLi
    have hlt_ji : v j < v i := hvj.trans_lt (hvi ▸ lt_add_pos_N κ hwi0)
    have hlt_ji' : v' j < v' i := hvj'.trans_lt (hvi' ▸ lt_add_pos_N κ hwi'0)
    exact ⟨iff_of_false (not_le_of_gt hlt_ji) (not_le_of_gt hlt_ji'),
      fun r hr1 hrl => iff_of_false
        (fun h => not_le_of_gt hlt_ji (rows_le_N hR hrl h))
        (fun h => not_le_of_gt hlt_ji' (rows_le_N hR hrl h))⟩
  · obtain ⟨hvi, hvi'⟩ := (hsplit i hi).2 hLi
    obtain ⟨hvj, hvj'⟩ := (hsplit j hj).2 hLj
    obtain ⟨hwi0, hwiβ⟩ := hw i hi hLi
    obtain ⟨hwj0, hwjβ⟩ := hw j hj hLj
    obtain ⟨hwi'0, hwi'β⟩ := hw' i hi hLi
    obtain ⟨hwj'0, hwj'β⟩ := hw' j hj hLj
    obtain ⟨hle_iff, hrows⟩ := hhigh i hi j hj hLi hLj
    rw [hvi, hvi', hvj, hvj']
    refine ⟨by rw [add_le_add_iff_left, add_le_add_iff_left]; exact hle_iff,
      fun r hr1 hrl => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := hle_iff.1 hle
      rw [hS (w i) (w j) hwi0 hle hwjβ r hr1 hrl,
        hS (w' i) (w' j) hwi'0 hle' hwj'β r hr1 hrl]
      exact hrows r hr1 hrl
    · have hlt_ji : w j < w i := not_le.1 hle
      have hlt_ji' : w' j < w' i := not_le.1 (fun h => hle (hle_iff.2 h))
      exact iff_of_false
        (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left κ).2 hlt_ji))
        (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left κ).2 hlt_ji'))

/-- **Feferman–Vaught splitting across a `Min1` ordinal `κ` with full row-1 reach below `β`.**
Same recursive structure as `RnGeneralWallShiftKappa.feferman_vaught_shift`, except the `[]`
base case indexes low-side classes by `(T, eqκ) : TblN level n × (Fin n → Bool)` so that
`vl i = κ` is preserved. -/
theorem feferman_vaught_min1 (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ β : O} (hκ : Min1 (rows 1) κ) (hS : ShiftBelowPosN rows level κ β)
    (hreach : ∀ d : O, 0 < d → d < β → rows 1 κ (κ + d)) :
    ∀ (blocks : List ℕ) (n : ℕ) (p : Mx), p.inScope (blocks.sum + n) →
      ∀ (Low : ℕ → Bool),
      ∃ (items : List (((ℕ → O) → Prop) × List ℕ × Mx)),
        (∀ it ∈ items, it.2.1.length = blocks.length ∧ it.2.2.inScope (it.2.1.sum + (n + 1))) ∧
        ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
          (∀ i < n, Low i = true → vl i ≤ κ) →
          (∀ i < n, Low i = false → 0 < vh i ∧ vh i < β) →
          (sigma rows (· ≤ level) false (κ + γ) p blocks (combineLH Low vl (fun i => κ + vh i)) ↔
           ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ level) false γ it.2.2 it.2.1 (snocZero n vh))
  | [], n, p, hs, Low => by
      let D : Set (ℕ → O) := {w | ∀ i < n, Low i = false → 0 < w i ∧ w i < β}
      let eqκVec : (ℕ → O) → (Fin n → Bool) := fun vl i => decide (vl i.val = κ)
      let mkPred : (TblN level n × (Fin n → Bool)) → (ℕ → O) → Prop :=
        fun ⟨T, e⟩ vl => tblN rows level n vl = T ∧ eqκVec vl = e
      let mkMat : (TblN level n × (Fin n → Bool)) → Mx := fun ⟨T, e⟩ =>
        if hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ κ) ∧
            tblN rows level n vl₀ = T ∧ eqκVec vl₀ = e then
          let vl₀ := Classical.choose hT
          have hvl₀ : ∀ i < n, Low i = true → vl₀ i ≤ κ := (Classical.choose_spec hT).1
          let Θ : (ℕ → O) → Prop := fun w => evN rows level p (combineLH Low vl₀ (fun i => κ + w i))
          have hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w → (Θ u ↔ Θ w) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_min1_reach hR hl hκ hS hreach (w := u) (w' := w)
              (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          Classical.choose (definableN (rows := rows) (level := level) (Nat.succ_pos n) D Θ hinv)
        else ffN
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (TblN level n × (Fin n → Bool))).toList.map fun K =>
          (mkPred K, [], mkMat K)
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨⟨T, e⟩, _, rfl⟩ := List.mem_map.1 hit
        refine ⟨rfl, ?_⟩
        by_cases hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ κ) ∧
            tblN rows level n vl₀ = T ∧ eqκVec vl₀ = e
        · have hvl₀ : ∀ i < n, Low i = true → Classical.choose hT i ≤ κ :=
            (Classical.choose_spec hT).1
          have hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w →
              (evN rows level p (combineLH Low (Classical.choose hT) (fun i => κ + u i)) ↔
               evN rows level p (combineLH Low (Classical.choose hT) (fun i => κ + w i))) := by
            intro u hu w hw hTy
            apply eval_congrN hR p n _ _ (by simpa using hs)
            refine sameTypeN_min1_reach hR hl hκ hS hreach (w := u) (w' := w)
              (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
            · intro i hi
              by_cases hL : Low i = true
              · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
              · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
            · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
            · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
            · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
          simp only [mkMat, dif_pos hT]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT) (fun i => κ + w i))) hinv)
          simpa using hspec.1
        · simp only [mkMat, dif_neg hT, ffN, ttN, OriginalProblems.Patterns.Matrix.inScope]
          exact ⟨by simp, by simp⟩
      · intro γ _ _ vl vh hvl hvh
        have hDvh : snocZero n vh ∈ D := fun i hi hF => by
          simpa [snocZero, hi] using hvh i hi hF
        have hT_ex : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ κ) ∧
            tblN rows level n vl₀ = tblN rows level n vl ∧ eqκVec vl₀ = eqκVec vl :=
          ⟨vl, hvl, rfl, rfl⟩
        have hmat_eq : ∀ (vl₀ : ℕ → O), (∀ i < n, Low i = true → vl₀ i ≤ κ) →
            tblN rows level n vl₀ = tblN rows level n vl → eqκVec vl₀ = eqκVec vl →
            (evN rows level p (combineLH Low vl₀ (fun i => κ + snocZero n vh i)) ↔
             evN rows level p (combineLH Low vl (fun i => κ + vh i))) := by
          intro vl₀ hvl₀ htbl heqκ
          have hST := sameTypeN_of_tbl htbl
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_min1_reach hR hl hκ hS hreach (w := snocZero n vh) (w' := vh)
            (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · refine ⟨fun _ => ?_, fun h => absurd hL h⟩
              simp only [combineLH, hL, if_true]
              refine ⟨hvl₀ i hi hL, hvl i hi hL, ?_⟩
              have hfun := congrArg (fun f => f ⟨i, hi⟩) heqκ
              simpa [eqκVec] using hfun
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i hi j hj hLi hLj
            simpa [combineLH, hLi, hLj] using hST i hi j hj
          · intro i hi hLi
            have hF : Low i = false := Bool.eq_false_iff.2 hLi
            simpa [snocZero, hi] using hvh i hi hF
          · intro i hi hLi; exact hvh i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; simp [snocZero, hi, hj]
        have hinv_ex : ∀ (hT : ∃ vl₀ : ℕ → O, (∀ i < n, Low i = true → vl₀ i ≤ κ) ∧
            tblN rows level n vl₀ = tblN rows level n vl ∧ eqκVec vl₀ = eqκVec vl),
            ∀ u ∈ D, ∀ w ∈ D, SameTypeN rows level (n + 1) u w →
              (evN rows level p (combineLH Low (Classical.choose hT) (fun i => κ + u i)) ↔
               evN rows level p (combineLH Low (Classical.choose hT) (fun i => κ + w i))) := by
          intro hT u hu w hw hTy
          have hvl₀ := (Classical.choose_spec hT).1
          apply eval_congrN hR p n _ _ (by simpa using hs)
          refine sameTypeN_min1_reach hR hl hκ hS hreach (w := u) (w' := w)
            (fun i => Low i = true) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hL : Low i = true
            · exact ⟨fun _ => by simp [combineLH, hL, hvl₀ i hi hL], fun h => absurd hL h⟩
            · exact ⟨fun h => absurd h hL, fun _ => by simp [combineLH, hL]⟩
          · intro i _ j _ hLi hLj; simp [combineLH, hLi, hLj]
          · intro i hi hLi; exact hu i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi hLi; exact hw i hi (Bool.eq_false_iff.2 hLi)
          · intro i hi j hj _ _; exact hTy i (by omega) j (by omega)
        constructor
        · intro hev
          let K := (tblN rows level n vl, eqκVec vl)
          refine ⟨(mkPred K, [], mkMat K),
            List.mem_map.2 ⟨K, Finset.mem_toList.2 (Finset.mem_univ K), rfl⟩, ⟨rfl, rfl⟩, ?_⟩
          simp only [mkMat, sigma]
          rw [dif_pos hT_ex]
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT_ex) (fun i => κ + w i)))
            (hinv_ex hT_ex))
          exact (hspec.2 _ hDvh).2
            ((hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2.1
              (Classical.choose_spec hT_ex).2.2).2 hev)
        · rintro ⟨it, hit, hpred, hev⟩
          obtain ⟨⟨T, e⟩, _, rfl⟩ := List.mem_map.1 hit
          obtain ⟨htbl, heqκ⟩ := hpred
          subst htbl; subst heqκ
          simp only [mkMat, sigma] at hev
          rw [dif_pos hT_ex] at hev
          have hspec := Classical.choose_spec (definableN (rows := rows) (level := level)
            (Nat.succ_pos n) D
            (fun w => evN rows level p (combineLH Low (Classical.choose hT_ex) (fun i => κ + w i)))
            (hinv_ex hT_ex))
          exact (hmat_eq _ (Classical.choose_spec hT_ex).1 (Classical.choose_spec hT_ex).2.1
            (Classical.choose_spec hT_ex).2.2).1 ((hspec.2 _ hDvh).1 hev)
  | m :: rest, n, p, hs, Low => by
      have hs' : p.inScope (rest.sum + (m + n)) := by
        have e : rest.sum + (m + n) = (m :: rest).sum + n := by simp; omega
        rw [e]; exact hs
      let ih_fn : ∀ (Sx : Fin m → Bool),
          {items : List (((ℕ → O) → Prop) × List ℕ × Mx) //
            (∀ it ∈ items, it.2.1.length = rest.length ∧ it.2.2.inScope (it.2.1.sum + (m + n + 1))) ∧
            ∀ (γ : O), 0 < γ → γ ≤ β → ∀ (vl vh : ℕ → O),
              (∀ i < m + n, pushBool m Sx Low i = true → vl i ≤ κ) →
              (∀ i < m + n, pushBool m Sx Low i = false → 0 < vh i ∧ vh i < β) →
              (sigma rows (· ≤ level) false (κ + γ) p rest
                  (combineLH (pushBool m Sx Low) vl (fun i => κ + vh i)) ↔
               ∃ it ∈ items, it.1 vl ∧ sigma rows (· ≤ level) false γ it.2.2 it.2.1 (snocZero (m + n) vh))} :=
        fun Sx =>
          let ex := feferman_vaught_min1 hR hl hκ hS hreach rest (m + n) p hs' (pushBool m Sx Low)
          ⟨Classical.choose ex, Classical.choose_spec ex⟩
      let mkBranch : ∀ (Sx : Fin m → Bool),
          Finset (Fin (ih_fn Sx).1.length) → ((ℕ → O) → Prop) × List ℕ × Mx :=
        fun Sx S =>
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S : q'.inScope (bs'.sum + (m + n + 1)) :=
            (Classical.choose_spec (Classical.choose_spec hd)).2.1
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          let q'' := Classical.choose hgd.2
          let Lpred : (ℕ → O) → Prop := fun vl =>
            ∃ xl : Fin m → O, (∀ t, Sx t = true → xl t ≤ κ) ∧
              ∀ j : Fin (ih_fn Sx).1.length, (((ih_fn Sx).1.get j).1 (push m xl vl) ↔ j ∈ S)
          (Lpred, m :: bs', q'')
      let items : List (((ℕ → O) → Prop) × List ℕ × Mx) :=
        (Finset.univ : Finset (Fin m → Bool)).toList.flatMap fun Sx =>
          (Finset.univ : Finset (Finset (Fin (ih_fn Sx).1.length))).toList.map fun S =>
            mkBranch Sx S
      have hgpos_eval : ∀ (Sx : Fin m → Bool) (xh : Fin m → O) (vh : ℕ → O),
          evN rows level (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN))
            (snocZero (m + n) (push m xh vh)) ↔
          ∀ t : Fin m, Sx t = false → 0 < xh t := by
        intro Sx xh vh
        rw [evN_conjL]
        constructor
        · intro h t hF
          have hmem : (if Sx t = false then OriginalProblems.Patterns.Matrix.neg (.eqn t.val (m + n)) else ttN) ∈
              (List.finRange m).map (fun t => if Sx t = false then .neg (.eqn t.val (m + n)) else ttN) :=
            List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩
          have ht := h _ hmem
          simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
            show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
            ↓reduceDIte, if_false] at ht
          exact lt_of_le_of_ne zero_le (Ne.symm ht)
        · intro h x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp only [hF, if_true, evN, OriginalProblems.Patterns.Matrix.eval, snocZero,
              show t.val < m + n by omega, show ¬ (m + n < m + n) by omega, push, t.isLt,
              ↓reduceDIte, if_false]
            exact ne_of_gt (h t hF)
          · simp only [hF]; exact evN_tt _
      refine ⟨items, ?_, ?_⟩
      · intro it hit
        obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
        obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
        dsimp only [mkBranch]
        let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
        have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
          intro it hit
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
          exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
        let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
        have hbs_len := (Classical.choose_spec (Classical.choose_spec hd)).1
        have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
        have hgS : (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)).inScope (m + n + 1) := by
          apply conjLN_scope (Nat.succ_pos (m + n))
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          by_cases hF : Sx t = false
          · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
          · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
        let hgd := sigma_guard_const hR (Classical.choose hd) (m + n + 1)
          (.neg (conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)))
          (Classical.choose (Classical.choose_spec hd)) hgS hq'S
        refine ⟨by simp only [List.length_cons, Nat.succ.injEq]; exact hbs_len, ?_⟩
        have hq''S := (Classical.choose_spec hgd.2).1
        have heq : (m :: Classical.choose hd).sum + (n + 1) = (Classical.choose hd).sum + (m + n + 1) := by
          simp; omega
        rw [heq]; exact hq''S
      · intro γ hγpos hγle vl vh hvl hvh
        have hbranch_iff : ∀ (Sx : Fin m → Bool) (S : Finset (Fin (ih_fn Sx).1.length)) (xh : Fin m → O),
            (¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
              (push m xh (snocZero n vh)) ↔
             ((∀ t : Fin m, Sx t = false → 0 < xh t) ∧
              ∀ j ∈ S, ¬ sigma rows (· ≤ level) false γ
                ((ih_fn Sx).1.get j).2.2 ((ih_fn Sx).1.get j).2.1 (snocZero (m + n) (push m xh vh)))) := by
          intro Sx S xh
          dsimp only [mkBranch, List.tail_cons]
          let sub : List (List ℕ × Mx) := S.toList.map fun j => ((ih_fn Sx).1.get j).2
          have hsub : ∀ it ∈ sub, it.1.length = rest.length ∧ it.2.inScope (it.1.sum + (m + n + 1)) := by
            intro it hit
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hit
            exact (ih_fn Sx).2.1 _ (List.get_mem _ j)
          let hd := sigma_disj_list hR (Nat.succ_pos (m + n)) sub hsub
          let bs' := Classical.choose hd
          let q' := Classical.choose (Classical.choose_spec hd)
          have hq'S := (Classical.choose_spec (Classical.choose_spec hd)).2.1
          have hq'_iff := (Classical.choose_spec (Classical.choose_spec hd)).2.2
          let gpos : Mx := conjLN ((List.finRange m).map fun t =>
            if Sx t = false then .neg (.eqn t.val (m + n)) else ttN)
          have hgS : gpos.inScope (m + n + 1) := by
            apply conjLN_scope (Nat.succ_pos (m + n))
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
            by_cases hF : Sx t = false
            · simp [hF, OriginalProblems.Patterns.Matrix.inScope]; omega
            · simp [hF, ttN, OriginalProblems.Patterns.Matrix.inScope]
          let hgd := sigma_guard_const hR bs' (m + n + 1) (.neg gpos) q' hgS hq'S
          have hq''_iff := (Classical.choose_spec hgd.2).2
          have hq''S := (Classical.choose_spec hgd.2).1
          rw [sigma_congr_scope hR bs' (m + n + 1) _ hq''S _ _ (push_snocZero xh vh)]
          rw [hq''_iff γ hγpos (snocZero (m + n) (push m xh vh))]
          change ¬ (¬ evN rows level gpos (snocZero (m + n) (push m xh vh)) ∨
              sigma rows (· ≤ level) false γ q' bs' (snocZero (m + n) (push m xh vh))) ↔ _
          rw [not_or, not_not, hgpos_eval Sx xh vh, ← hq'_iff γ hγpos]
          constructor
          · rintro ⟨hg, hns⟩
            exact ⟨hg, fun j hj hs => hns ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩, hs⟩⟩
          · rintro ⟨hg, hns⟩
            refine ⟨hg, ?_⟩
            rintro ⟨it, hit, hs⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hit
            exact hns j (Finset.mem_toList.1 hj) hs
        constructor
        · rintro ⟨x, hx, hnot⟩
          let Sx : Fin m → Bool := fun t => decide (x t ≤ κ)
          let xl : Fin m → O := fun t => if Sx t = true then x t else 0
          let xh : Fin m → O := fun t => if Sx t = true then 0 else x t - κ
          have hxl_le : ∀ t, Sx t = true → xl t ≤ κ := fun t ht => by
            simp only [xl, ht, if_true]
            exact of_decide_eq_true ht
          have hxh_pos : ∀ t, Sx t = false → 0 < xh t := fun t ht => by
            have hlt : κ < x t := not_le.1 (of_decide_eq_false ht)
            simp only [xh, ht, Bool.false_eq_true, if_false]
            exact lt_of_le_of_ne zero_le fun heq => by
              have hrec : κ + (x t - κ) = x t := Ordinal.add_sub_cancel_of_le hlt.le
              rw [← heq, add_zero] at hrec
              exact ne_of_lt hlt hrec
          have hxh_lt_γ : ∀ t, xh t < γ := fun t => by
            by_cases ht : Sx t = true
            · simp [xh, ht, hγpos]
            · have hF : Sx t = false := Bool.eq_false_iff.2 ht
              have hle : κ ≤ x t := (not_le.1 (of_decide_eq_false hF)).le
              simp only [xh, hF, Bool.false_eq_true, if_false]
              exact sub_lt_of_lt_add_N hle (hx t)
          have hpush_eq : push m x (combineLH Low vl (fun i => κ + vh i)) =
              combineLH (pushBool m Sx Low) (push m xl vl) (fun i => κ + push m xh vh i) := by
            have heq_x : x = fun t => if Sx t = true then xl t else κ + xh t := by
              funext t
              by_cases ht : Sx t = true
              · simp [xl, ht]
              · have hF : Sx t = false := Bool.eq_false_iff.2 ht
                have hle : κ ≤ x t := (not_le.1 (of_decide_eq_false hF)).le
                simp [xh, hF, Ordinal.add_sub_cancel_of_le hle]
            calc push m x (combineLH Low vl (fun i => κ + vh i))
                = push m (fun t => if Sx t = true then xl t else κ + xh t)
                    (combineLH Low vl (fun i => κ + vh i)) := by rw [← heq_x]
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (push m (fun t => κ + xh t) (fun i => κ + vh i)) :=
                    push_combineLH Sx xl (fun t => κ + xh t) Low vl (fun i => κ + vh i)
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (fun i => κ + push m xh vh i) := by
                    congr 1; funext i; by_cases hi : i < m <;> simp [push, hi]
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ κ := fun i hi hT => by
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hxl_le ⟨i, hm⟩ hT
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hvl (i - m) (by omega) hT
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false → 0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, hm⟩ hF, (hxh_lt_γ ⟨i, hm⟩).trans_le hγle⟩
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          change ¬ sigma rows (· ≤ level) false (κ + γ) p rest
              (push m x (combineLH Low vl (fun i => κ + vh i))) at hnot
          rw [hpush_eq, (ih_fn Sx).2.2 γ hγpos hγle _ _ hvl' hvh'] at hnot
          let S : Finset (Fin (ih_fn Sx).1.length) :=
            Finset.univ.filter fun j => ((ih_fn Sx).1.get j).1 (push m xl vl)
          refine ⟨mkBranch Sx S,
            List.mem_flatMap.2 ⟨Sx, Finset.mem_toList.2 (Finset.mem_univ Sx),
              List.mem_map.2 ⟨S, Finset.mem_toList.2 (Finset.mem_univ S), rfl⟩⟩,
            ⟨xl, hxl_le, fun j => by simp [S]⟩,
            ⟨xh, hxh_lt_γ, ?_⟩⟩
          change ¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
              (push m xh (snocZero n vh))
          rw [hbranch_iff Sx S xh]
          refine ⟨hxh_pos, fun j hj hs => hnot ?_⟩
          exact ⟨(ih_fn Sx).1.get j, List.get_mem _ j, (Finset.mem_filter.1 hj).2, hs⟩
        · rintro ⟨it, hit, hL_it, hsig_it⟩
          obtain ⟨Sx, _, h2⟩ := List.mem_flatMap.1 hit
          obtain ⟨S, _, rfl⟩ := List.mem_map.1 h2
          obtain ⟨xl, hxl_le, hS_iff⟩ := hL_it
          obtain ⟨xh, hxh_lt_γ, hnot⟩ := hsig_it
          change ¬ sigma rows (· ≤ level) false γ (mkBranch Sx S).2.2 (mkBranch Sx S).2.1.tail
              (push m xh (snocZero n vh)) at hnot
          rw [hbranch_iff Sx S xh] at hnot
          obtain ⟨hxh_pos, hns⟩ := hnot
          let x : Fin m → O := fun t => if Sx t = true then xl t else κ + xh t
          have hx_lt : ∀ t, x t < κ + γ := fun t => by
            by_cases ht : Sx t = true
            · simp only [x, ht, if_true]
              exact (hxl_le t ht).trans_lt (lt_add_pos_N κ hγpos)
            · have hF : Sx t = false := Bool.eq_false_iff.2 ht
              simp only [x, hF, Bool.false_eq_true, if_false]
              exact (add_lt_add_iff_left κ).2 (hxh_lt_γ t)
          have hpush_eq : push m x (combineLH Low vl (fun i => κ + vh i)) =
              combineLH (pushBool m Sx Low) (push m xl vl) (fun i => κ + push m xh vh i) := by
            calc push m x (combineLH Low vl (fun i => κ + vh i))
                = combineLH (pushBool m Sx Low) (push m xl vl) (push m (fun t => κ + xh t) (fun i => κ + vh i)) :=
                    push_combineLH Sx xl (fun t => κ + xh t) Low vl (fun i => κ + vh i)
              _ = combineLH (pushBool m Sx Low) (push m xl vl) (fun i => κ + push m xh vh i) := by
                    congr 1; funext i; by_cases hi : i < m <;> simp [push, hi]
          have hvl' : ∀ i < m + n, pushBool m Sx Low i = true → push m xl vl i ≤ κ := fun i hi hT => by
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hxl_le ⟨i, hm⟩ hT
            · simp only [pushBool, hm, ↓reduceDIte] at hT
              simp only [push, hm, ↓reduceDIte]; exact hvl (i - m) (by omega) hT
          have hvh' : ∀ i < m + n, pushBool m Sx Low i = false → 0 < push m xh vh i ∧ push m xh vh i < β := by
            intro i hi hF
            by_cases hm : i < m
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]
              exact ⟨hxh_pos ⟨i, hm⟩ hF, (hxh_lt_γ ⟨i, hm⟩).trans_le hγle⟩
            · simp only [pushBool, hm, ↓reduceDIte] at hF
              simp only [push, hm, ↓reduceDIte]; exact hvh (i - m) (by omega) hF
          refine ⟨x, hx_lt, ?_⟩
          change ¬ sigma rows (· ≤ level) false (κ + γ) p rest
              (push m x (combineLH Low vl (fun i => κ + vh i)))
          rw [hpush_eq, (ih_fn Sx).2.2 γ hγpos hγle _ _ hvl' hvh']
          rintro ⟨it', hit', hL', hsig'⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hit'
          exact hns j ((hS_iff j).1 hL') hsig'

/-- Lift transfer from `[0, β)` to `[κ, κ + β)` across a `Min1` ordinal `κ` with full row-1 reach below `β`. -/
theorem lift_blocks_min1 (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ β α γ1 γ2 : O} (hκ : Min1 (rows 1) κ) (hS : ShiftBelowPosN rows level κ β)
    (hreach : ∀ d : O, 0 < d → d < β → rows 1 κ (κ + d))
    (hα : 0 < α) (hαβ : α ≤ β) (h1 : 0 < γ1) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {blocks : List ℕ} {n : ℕ}
    (hT : ∀ (bs : List ℕ) (q : Mx), bs.length = blocks.length →
      q.inScope (bs.sum + (n + 1)) → ∀ u : ℕ → O, (∀ i < n + 1, u i < α) →
      sigma rows (· ≤ level) false γ1 q bs u → sigma rows (· ≤ level) false γ2 q bs u)
    (p : Mx) (hs : p.inScope (blocks.sum + n)) (v : ℕ → O) (hv : ∀ i < n, v i < κ + α) :
    sigma rows (· ≤ level) false (κ + γ1) p blocks v →
    sigma rows (· ≤ level) false (κ + γ2) p blocks v := by
  let Low : ℕ → Bool := fun i => decide (v i ≤ κ)
  let vl : ℕ → O := fun i => if Low i = true then v i else 0
  let vh : ℕ → O := fun i => if Low i = true then 0 else v i - κ
  have hvl : ∀ i < n, Low i = true → vl i ≤ κ := fun i _ hT => by
    simp only [vl, hT, if_true]; exact of_decide_eq_true hT
  have hvh : ∀ i < n, Low i = false → 0 < vh i ∧ vh i < β := fun i hi hF => by
    have hlt : κ < v i := not_le.1 (of_decide_eq_false hF)
    simp only [vh, hF, Bool.false_eq_true, if_false]
    refine ⟨lt_of_le_of_ne zero_le fun heq => ?_,
      (sub_lt_of_lt_add_N hlt.le (hv i hi)).trans_le hαβ⟩
    have hrec := Ordinal.add_sub_cancel_of_le hlt.le
    rw [← heq, add_zero] at hrec
    exact ne_of_lt hlt hrec
  have hu_lt : ∀ i < n + 1, snocZero n vh i < α := fun i hi => by
    by_cases hin : i < n
    · simp only [snocZero, hin, if_true]
      by_cases hL : Low i = true
      · simp [vh, hL, hα]
      · have hF : Low i = false := Bool.eq_false_iff.2 hL
        have hlt : κ < v i := not_le.1 (of_decide_eq_false hF)
        simp only [vh, hF, Bool.false_eq_true, if_false]
        exact sub_lt_of_lt_add_N hlt.le (hv i hin)
    · simp [snocZero, hin, hα]
  have hcomb : ∀ i < n, combineLH Low vl (fun j => κ + vh j) i = v i := fun i _ => by
    by_cases hL : Low i = true
    · simp [combineLH, vl, hL]
    · have hF : Low i = false := Bool.eq_false_iff.2 hL
      have hle : κ ≤ v i := (not_le.1 (of_decide_eq_false hF)).le
      simp [combineLH, vh, hF, Ordinal.add_sub_cancel_of_le hle]
  have hcomb_eq : ∀ (γ : O),
      sigma rows (· ≤ level) false (κ + γ) p blocks v ↔
      sigma rows (· ≤ level) false (κ + γ) p blocks (combineLH Low vl (fun j => κ + vh j)) :=
    fun γ => sigma_congr_scope hR blocks n p hs _ _ (fun i hi => (hcomb i hi).symm)
  obtain ⟨items, hitems, hfv⟩ := feferman_vaught_min1 hR hl hκ hS hreach blocks n p hs Low
  intro hsig
  rw [hcomb_eq γ1, hfv γ1 h1 h1β vl vh hvl hvh] at hsig
  rw [hcomb_eq γ2, hfv γ2 h2 h2β vl vh hvl hvh]
  obtain ⟨it, hit, hL, hq⟩ := hsig
  obtain ⟨hlen, hqS⟩ := hitems it hit
  exact ⟨it, hit, hL, hT it.2.1 it.2.2 hlen hqS (snocZero n vh) hu_lt hq⟩

/-- From `ShiftBelowPosN rows level κ β` and `ω ≤ β`, we obtain full `ShiftBelowN` at `κ + 1`:
for all `a ≤ b < β`, `rows k ((κ + 1) + a) ((κ + 1) + b) ↔ rows k a b`. -/
theorem shiftBelowN_add_one_of_pos (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ β : O} (hS : ShiftBelowPosN rows level κ β) (hωβ : ω ≤ β) :
    ShiftBelowN rows level (κ + 1) β := by
  intro a b hab hb k hk1 hkl
  have h1b_lt : 1 + b < β := by
    by_cases hbω : b < ω
    · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hbω
      have h1b_lt_ω : (1 : O) + (m : O) < ω := by
        rw [show (1 : O) + (m : O) = ((1 + m : ℕ) : O) by norm_cast]
        exact Ordinal.natCast_lt_omega0 (1 + m)
      exact h1b_lt_ω.trans_le hωβ
    · have hωb : ω ≤ b := not_lt.1 hbω
      have h1b : 1 + b = b := by
        calc 1 + b = 1 + (ω + (b - ω)) := by rw [Ordinal.add_sub_cancel_of_le hωb]
          _ = (1 + ω) + (b - ω) := by rw [add_assoc]
          _ = ω + (b - ω) := by rw [one_add_omega0]
          _ = b := Ordinal.add_sub_cancel_of_le hωb
      simpa [h1b] using hb
  have h1a_pos : (0 : O) < 1 + a := zero_lt_one.trans_le le_self_add
  have h1ab : 1 + a ≤ 1 + b := (add_le_add_iff_left 1).2 hab
  calc rows k ((κ + 1) + a) ((κ + 1) + b)
      ↔ rows k (κ + (1 + a)) (κ + (1 + b)) := by rw [add_assoc, add_assoc]
    _ ↔ rows k (1 + a) (1 + b) := hS (1 + a) (1 + b) h1a_pos h1ab h1b_lt k hk1 hkl
    _ ↔ rows k a b := shift_iff_N hR hl (hardWall_one_N hR hl) b a hab k hk1 hkl

/-- **General all-row `Min1` shift isomorphism (`min1_shift_iff_N`):**
For any `level ≥ 1`, any pure `R_level` presentation `presents (· ≤ level) false rows`,
and any row-1 minimal ordinal `κ` (`Min1 (rows 1) κ`), all rows `1 ≤ k ≤ level` satisfy
`rows k (κ + a) (κ + β) ↔ rows k a β` for all `0 < a ≤ β`. -/
theorem min1_shift_iff_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ : O} (hκ : Min1 (rows 1) κ) :
    ∀ β a : O, 0 < a → a ≤ β → ∀ k : ℕ, 1 ≤ k → k ≤ level →
      (rows k (κ + a) (κ + β) ↔ rows k a β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  have hS : ShiftBelowPosN rows level κ β :=
    fun a b ha0 hab hb k hk1 hkl => ih b hb a ha0 hab k hk1 hkl
  intro a ha0 haβ k hk1 hkl
  rcases haβ.lt_or_eq with hlt | rfl
  · by_cases haω : a < ω
    · -- Case 1: `0 < a < ω`, so `a = n + 1` is a successor.
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 haω
      cases n with
      | zero => exact absurd ha0 (by simp)
      | succ m =>
        have hlt' : (m : O) + 1 < β := by simpa [Nat.cast_succ] using hlt
        have hlt_κ : (κ + (m : O)) + 1 < κ + β := by
          rw [add_assoc]
          exact (add_lt_add_iff_left κ).2 hlt'
        have h1 : ¬ rows k (κ + ((m + 1 : ℕ) : O)) (κ + β) := by
          rw [Nat.cast_succ, ← add_assoc]
          exact not_rows_succ_left_N hR hl hk1 hkl hlt_κ
        have h2 : ¬ rows k ((m + 1 : ℕ) : O) β := by
          rw [Nat.cast_succ]
          exact not_rows_succ_left_N hR hl hk1 hkl hlt'
        exact iff_of_false h1 h2
    · -- Now `ω ≤ a < β`.
      have hωa : ω ≤ a := not_lt.1 haω
      have hωβ : ω ≤ β := hωa.trans hlt.le
      by_cases hreach_a : rows 1 κ (κ + a)
      · -- Case 2: `rows 1 κ (κ + a)` holds.
        have hβ0 : 0 < β := ha0.trans hlt
        have h1a : 1 + a = a := by
          calc 1 + a = 1 + (ω + (a - ω)) := by rw [Ordinal.add_sub_cancel_of_le hωa]
            _ = (1 + ω) + (a - ω) := by rw [add_assoc]
            _ = ω + (a - ω) := by rw [one_add_omega0]
            _ = a := Ordinal.add_sub_cancel_of_le hωa
        have h1β : 1 + β = β := by
          calc 1 + β = 1 + (ω + (β - ω)) := by rw [Ordinal.add_sub_cancel_of_le hωβ]
            _ = (1 + ω) + (β - ω) := by rw [add_assoc]
            _ = ω + (β - ω) := by rw [one_add_omega0]
            _ = β := Ordinal.add_sub_cancel_of_le hωβ
        constructor
        · -- `→` direction via `lower_blocks_N` at `H' := κ + 1`.
          intro hka
          have hka' : rows k ((κ + 1) + a) ((κ + 1) + β) := by
            rwa [add_assoc, add_assoc, h1a, h1β]
          have hS1 : ShiftBelowN rows level (κ + 1) β :=
            shiftBelowN_add_one_of_pos hR hl hS hωβ
          rw [hR.2 k hk1 hkl] at hka' ⊢
          refine ⟨haβ, fun blocks hlen n χ hs u hu => ?_⟩
          exact ⟨lower_blocks_N hR hS1 ha0 haβ ha0 haβ hβ0 le_rfl
              (fun q hqS w hw => (hka'.2 blocks hlen (n + 1) q hqS w hw).1) χ hs u hu,
            lower_blocks_N hR hS1 ha0 haβ hβ0 le_rfl ha0 haβ
              (fun q hqS w hw => (hka'.2 blocks hlen (n + 1) q hqS w hw).2) χ hs u hu⟩
        · -- `←` direction via `lift_blocks_min1`.
          intro hab
          have h1ab : rows 1 a β := rows_down_N hR hl hkl hk1 hab
          have hreach : ∀ d : O, 0 < d → d < β → rows 1 κ (κ + d) := by
            intro d hd0 hdβ
            by_cases hda : d ≤ a
            · exact (rowOneLaws_N hR hl).between hreach_a le_self_add ((add_le_add_iff_left κ).2 hda)
            · have had : a < d := not_le.1 hda
              have h1ad : rows 1 a d := (rowOneLaws_N hR hl).between h1ab had.le hdβ.le
              have h1κad : rows 1 (κ + a) (κ + d) :=
                (hS a d ha0 had.le hdβ 1 le_rfl hl).2 h1ad
              exact (rowOneLaws_N hR hl).trans hreach_a h1κad
          rw [hR.2 k hk1 hkl] at hab ⊢
          refine ⟨(add_le_add_iff_left κ).2 haβ, fun blocks hlen n p hs v hv => ?_⟩
          exact ⟨lift_blocks_min1 hR hl hκ hS hreach ha0 haβ ha0 haβ hβ0 le_rfl
              (fun bs q hbs hqS u hu => (hab.2 bs (hbs.trans_le hlen) (n + 1) q hqS u hu).1) p hs v hv,
            lift_blocks_min1 hR hl hκ hS hreach ha0 haβ hβ0 le_rfl ha0 haβ
              (fun bs q hbs hqS u hu => (hab.2 bs (hbs.trans_le hlen) (n + 1) q hqS u hu).2) p hs v hv⟩
      · -- Case 3: `¬ rows 1 κ (κ + a)`. Split at `M := sSup { y | rows 1 κ y }`, which is a hard wall `< κ + a`.
        let L := rowOneLaws_N hR hl
        let S : Set O := { y | rows 1 κ y }
        have hS_ne : S.Nonempty := ⟨κ, L.refl κ⟩
        have hS_bdd : BddAbove S := by
          refine ⟨κ + a, fun y hy => ?_⟩
          by_contra hgt
          push Not at hgt
          exact hreach_a (L.between hy le_self_add hgt.le)
        let M : O := sSup S
        have hκM : κ ≤ M := le_csSup hS_bdd (L.refl κ)
        have hM_mem : rows 1 κ M := by
          by_cases hM_in : M ∈ S
          · exact hM_in
          · have hκM_lt : κ < M := lt_of_le_of_ne hκM fun h => hM_in (h ▸ L.refl κ)
            have hM_lt_ex : ∀ z < M, ∃ y ∈ S, z < y ∧ y < M := fun z hz => by
              obtain ⟨y, hyS, hzy⟩ := exists_lt_of_lt_csSup hS_ne hz
              have hyM : y ≤ M := le_csSup hS_bdd hyS
              exact ⟨y, hyS, hzy, lt_of_le_of_ne hyM fun h => hM_in (h ▸ hyS)⟩
            exact rowOne_right_at_limit hR hl hκM_lt
              (fun z hz => let ⟨y, _, hzy, hyM⟩ := hM_lt_ex z hz; ⟨y, hyM, hzy⟩)
              (fun z hκz hzM => let ⟨y, hyS, hzy, _⟩ := hM_lt_ex z hzM; L.between hyS hκz hzy.le)
        have hM_lt : M < κ + a := lt_of_le_of_ne (csSup_le hS_ne fun y hy => by
          by_contra hgt; push Not at hgt; exact hreach_a (L.between hy le_self_add hgt.le))
          fun h => hreach_a (h ▸ hM_mem)
        have hMW : Wall (rows 1) M := by
          intro u hu y hy hr
          by_cases huκ : u < κ
          · exact min1_not_rows_lt_N hR hl hκ le_rfl hl huκ (hκM.trans hy.le) hr
          · have hκu : κ ≤ u := not_lt.1 huκ
            have hκu1 : rows 1 κ u := L.between hM_mem hκu hu
            have hκy1 : rows 1 κ y := L.trans hκu1 hr
            exact not_le_of_gt hy (le_csSup hS_bdd hκy1)
        let m₀ : O := M - κ
        have hκm₀ : κ + m₀ = M := Ordinal.add_sub_cancel_of_le hκM
        have hm₀_lt_a : m₀ < a := sub_lt_of_lt_add_N hκM hM_lt
        rcases eq_zero_or_pos m₀ with hm₀0 | hm₀_pos
        · have hκeq : κ = M := by rw [← hκm₀, hm₀0, add_zero]
          rw [hκeq]
          exact shift_iff_N hR hl hMW β a haβ k hk1 hkl
        · have hm₀W : Wall (rows 1) m₀ := by
            intro u hu y hy hr
            by_cases hu0 : u = 0
            · subst hu0
              exact hardWall_zero_N hR hl 0 le_rfl y (hm₀_pos.trans hy) hr
            · have hu_pos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hu0)
              have hy' : m₀ + 1 ≤ y := Order.succ_le_of_lt hy
              have hm₀1_lt : m₀ + 1 < β := by
                have hlt1 : m₀ + 1 ≤ a := Order.succ_le_of_lt hm₀_lt_a
                exact hlt1.trans_lt hlt
              have hr1 : rows 1 u (m₀ + 1) := L.between hr (hu.trans (lt_add_pos_N m₀ zero_lt_one).le) hy'
              have hr1_κ : rows 1 (κ + u) (κ + (m₀ + 1)) :=
                (hS u (m₀ + 1) hu_pos (hu.trans (lt_add_pos_N m₀ zero_lt_one).le) hm₀1_lt 1 le_rfl hl).2 hr1
              have hku_le : κ + u ≤ M := by
                rw [← hκm₀]; exact (add_le_add_iff_left κ).2 hu
              have hM_lt' : M < κ + (m₀ + 1) := by
                rw [← hκm₀, ← add_assoc]; exact lt_add_pos_N (κ + m₀) zero_lt_one
              exact hMW (κ + u) hku_le (κ + (m₀ + 1)) hM_lt' hr1_κ
          have hsub_le : a - m₀ ≤ β - m₀ := by
            by_contra hgt
            push Not at hgt
            have hlt1 : m₀ + (β - m₀) < m₀ + (a - m₀) := (add_lt_add_iff_left m₀).2 hgt
            rw [Ordinal.add_sub_cancel_of_le (hm₀_lt_a.le.trans haβ),
                Ordinal.add_sub_cancel_of_le hm₀_lt_a.le] at hlt1
            exact not_lt_of_ge haβ hlt1
          have hκa_eq : κ + a = M + (a - m₀) := by
            rw [← hκm₀, add_assoc, Ordinal.add_sub_cancel_of_le hm₀_lt_a.le]
          have hκβ_eq : κ + β = M + (β - m₀) := by
            rw [← hκm₀, add_assoc, Ordinal.add_sub_cancel_of_le (hm₀_lt_a.le.trans haβ)]
          calc rows k (κ + a) (κ + β)
              ↔ rows k (M + (a - m₀)) (M + (β - m₀)) := by rw [hκa_eq, hκβ_eq]
            _ ↔ rows k (a - m₀) (β - m₀) := shift_iff_N hR hl hMW (β - m₀) (a - m₀) hsub_le k hk1 hkl
            _ ↔ rows k (m₀ + (a - m₀)) (m₀ + (β - m₀)) :=
                  (shift_iff_N hR hl hm₀W (β - m₀) (a - m₀) hsub_le k hk1 hkl).symm
            _ ↔ rows k a β := by
                  rw [Ordinal.add_sub_cancel_of_le hm₀_lt_a.le,
                      Ordinal.add_sub_cancel_of_le (hm₀_lt_a.le.trans haβ)]
  · exact iff_of_true (rows_refl_N hR hk1 hkl _) (rows_refl_N hR hk1 hkl _)

end Min1Shift

section Min1WallCorollaries

/-- **Downward hard-wall reflection across any `Min1` ordinal (`hardWall_of_min1_add_N`):**
If `Min1 (rows 1) κ`, `0 < r`, and `HardWall rows (κ + r)`, then `HardWall rows r`. -/
theorem hardWall_of_min1_add_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ r : O} (hκ : Min1 (rows 1) κ) (hr : 0 < r) (hHW : HardWall rows (κ + r)) :
    HardWall rows r := by
  intro u hu y hy hrow
  rcases eq_zero_or_pos u with rfl | hu0
  · exact hardWall_zero_N hR hl 0 le_rfl y (hr.trans hy) hrow
  · have hrow_κ : rows 1 (κ + u) (κ + y) :=
      (min1_shift_iff_N hR hl hκ y u hu0 (hu.trans hy.le) 1 le_rfl hl).2 hrow
    exact hHW (κ + u) ((add_le_add_iff_left κ).2 hu) (κ + y) ((add_lt_add_iff_left κ).2 hy) hrow_κ

/-- For any least counterexample `H₀` to `HardWallConverseN level` with `δ := prevWallSup rows H₀`,
the difference `r := H₀ - δ` is a positive hard wall. -/
theorem leastNonPosWall_sub_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    0 < H₀ - prevWallSup rows H₀ ∧ HardWall rows (H₀ - prevWallSup rows H₀) := by
  let δ := prevWallSup rows H₀
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl hmin
  have hr_pos : 0 < H₀ - δ := lt_of_le_of_ne zero_le fun heq => by
    have hrec := Ordinal.add_sub_cancel_of_le hδ_lt.le
    rw [← heq, add_zero] at hrec; exact ne_of_lt hδ_lt hrec
  have hHW : HardWall rows (δ + (H₀ - δ)) := by
    rw [Ordinal.add_sub_cancel_of_le hδ_lt.le]; exact hmin.1
  exact ⟨hr_pos, hardWall_of_min1_add_N hR hl hδ_min1 hr_pos hHW⟩

/-- **Structural dichotomy for a least counterexample `H₀` to `HardWallConverseN level`:**
With `δ := prevWallSup rows H₀ = root (rows 1) H₀` and `r := H₀ - δ`, either:
1. `r < δ` (so `r ∈ PosMinSet rows level`, `H₀ = δ + r`, and `H₀ < δ + δ`), or
2. `r = H₀` (so `δ + H₀ = H₀` and `δ * ω ≤ H₀`). -/
theorem leastNonPosWall_dichotomy (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    let δ := prevWallSup rows H₀
    let r := H₀ - δ
    (r < δ ∧ r ∈ PosMinSet rows level ∧ δ + r = H₀) ∨
    (r = H₀ ∧ δ + H₀ = H₀ ∧ δ * ω ≤ H₀) := by
  intro δ r
  have hδ_lt : δ < H₀ := leastNonPosWall_sup_lt hR hl hmin
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hl hmin
  have ⟨hr_pos, hr_HW⟩ := leastNonPosWall_sub_hardWall hR hl hmin
  have hδr : δ + r = H₀ := Ordinal.add_sub_cancel_of_le hδ_lt.le
  by_cases hr_lt : r < δ
  · left
    exact ⟨hr_lt, hmin.2.2 r (hr_lt.trans hδ_lt) hr_HW, hδr⟩
  · right
    have hδ_le_r : δ ≤ r := not_lt.1 hr_lt
    -- Since `r ≤ H₀` and `r` is a hard wall, if `r < H₀` then `r < δ` by `leastNonPosWall_no_hardWall_between`!
    have hr_eq : r = H₀ := by
      have hr_le : r ≤ H₀ := Ordinal.sub_le_self H₀ δ
      rcases hr_le.lt_or_eq with hlt | heq
      · exfalso
        exact leastNonPosWall_no_hardWall_between hR hl hmin hδ_le_r hlt hr_HW
      · exact heq
    have hδH₀ : δ + H₀ = H₀ := by rwa [hr_eq] at hδr
    have hδ_pos : 0 < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hl hmin).1.bot_lt
    have hδn_le : ∀ n : ℕ, δ * (n : O) < H₀ := by
      intro n
      induction n with
      | zero => simpa using hδ_pos.trans hδ_lt
      | succ k ih =>
        have h1 : δ * ((k + 1 : ℕ) : O) = δ * (k : O) + δ := by
          rw [Nat.cast_succ, mul_add, mul_one]
        have hlt_add : δ + δ * (k : O) < δ + H₀ := (add_lt_add_iff_left δ).2 ih
        rw [hδH₀] at hlt_add
        have hcomm : δ * (k : O) + δ = δ + δ * (k : O) := by
          clear ih hlt_add h1
          induction k with
          | zero => simp
          | succ j ihj =>
            calc δ * ((j + 1 : ℕ) : O) + δ = (δ * (j : O) + δ) + δ := by
                  rw [Nat.cast_succ, mul_add, mul_one]
              _ = (δ + δ * (j : O)) + δ := by rw [ihj]
              _ = δ + (δ * (j : O) + δ) := by rw [add_assoc]
              _ = δ + δ * ((j + 1 : ℕ) : O) := by rw [Nat.cast_succ, mul_add, mul_one]
        rw [h1, hcomm]
        exact hlt_add
    have hδω_le : δ * ω ≤ H₀ := by
      rw [mul_omega_eq_iSup hδ_pos]
      exact ciSup_le fun k => (hδn_le k).le
    exact ⟨hr_eq, hδH₀, hδω_le⟩

end Min1WallCorollaries

section LimitWallGap

/-- Every `root (rows 1) x` is `Min1 (rows 1)`. -/
theorem min1_root_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) (x : O) :
    Min1 (rows 1) (root (rows 1) x) := by
  have L := rowOneLaws_N hR hl
  intro u hu hrow
  have hux : rows 1 u x := L.trans hrow (root_mem L x)
  exact not_le_of_gt hu (csInf_le (OrderBot.bddBelow _) hux)

end LimitWallGap

end LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
