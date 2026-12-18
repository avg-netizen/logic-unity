import LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-!
# Walls3Min1ShiftBarrier: Pure-`R_n` `Min1` Shift Isomorphism, Limit-Wall Gaps, and `WALLS3` Barrier Past `T · ω`

Advances the `WALLS3` target (`HardWallConverseN 3`, ROADMAP.md Queue; components 1, 3, 6, 9)
past the `T · ω` barrier of `Walls3GlobalBoundBarrier` (A-R1499) via four new results:

1. **General pure-`R_n` `Min1` shift isomorphism (`min1_shift_iff_N`):**
   For any `level ≥ 1`, any `presents (· ≤ level) false rows`, and any row-1 minimal ordinal `κ`
   (`Min1 (rows 1) κ`), all rows `1 ≤ k ≤ level` satisfy
   `rows k (κ + a) (κ + b) ↔ rows k a b` for all `0 < a ≤ b`.
   This generalizes `RnGeneralWallShiftKappa.shift_iff_N` from hard walls (`Wall (rows 1) H`)
   to arbitrary `Min1` ordinals `κ` (and `RnBeyondCore.coreBound_shift` from `R₂`/`coreBound`
   to arbitrary `level ≥ 1` and arbitrary `Min1`).

2. **Corollaries for hard walls and minimal counterexamples (`hardWall_of_min1_add_N`,
   `hardWall_min1_add_iff_N`, `leastNonPosWall_dichotomy`):**
   For `Min1 (rows 1) κ` and `0 < r`,
   `HardWall rows (κ + r) ↔ HardWall rows r ∧ ¬ rows 1 κ (κ + r + 1)`.
   Consequently, if `H₀` is a least counterexample to `HardWallConverseN level` with
   `δ := prevWallSup rows H₀ = root (rows 1) H₀`, then `r := H₀ - δ` is a positive hard wall,
   and either `r < δ` (so `r ∈ PosMinSet rows level` and `H₀ = δ + r`) or `r = H₀`
   (so `δ + H₀ = H₀` and `δ * ω ≤ H₀`).

3. **Limit-wall reach and hard-wall gap for root-absorbing hard walls
   (`rows1_mul_omega_add_self_add_one_of_root_absorb`, `no_hardWall_in_mul_omega_gap_N`):**
   For any `level ≥ 1` and any positive hard wall `H` (`HardWall rows H`, `0 < H`)
   satisfying `root (rows 1) H + H = H`:
   * `∀ d ≤ H + 1, rows 1 (H * ω) (H * ω + d)` (in particular `rows 1 (H * ω) (H * (ω + 1) + 1)`),
   * no ordinal `y ∈ [H * ω, H * (ω + 1)]` (including `H * (ω + 1)` itself!) is a hard wall.

4. **Unconditional `WALLS3` barrier to `T * (ω * ω)` (`walls3_le_mul_omega_sq`):**
   For `presents (· ≤ 3) false R` and the first proper row-3 target `T` (`RowTargetsAbove R 3 T`,
   `a < T`, `R 3 a T`):
   * `root (R 1) T = coreBound` and `root (R 1) T + T = T` (`first_third_root_eq_coreBound`).
   * The exact next hard wall above `T * ω` is `T * (ω + 1) + 1`, and it lies in `PosMinSet R 3`
     via the 4-element positive demand `x₀ < x₁ < x₂ < x₃ ∧ R 1 x₀ x₃ ∧ R 3 x₁ x₂`
     (`walls3_mul_omega_add_one_succ_pos`).
   * **Unconditional `T · ω²` barrier (`walls3_le_mul_omega_sq`):** Every hard wall
     `H ≤ T * (ω * ω)` lies in `PosMinSet R 3` (`= canonicalRange 3`), and any least
     counterexample `H₀` to `HardWallConverseN 3` satisfies
     `T * (ω * ω) ≤ root (R 1) H₀ < H₀` (`walls3_counterexample_root_ge_mul_omega_sq`).

5. **`R1Calculator` `< ε₀` verification (`by decide`):**
   Verifies `endpoint ω = ω + 1` and `endpoint (ω²) = ω² + 2` in `R₁` via `R1Calculator.endpoint`,
   contrasting the non-root-absorbing `H = ω + 1` (`endpoint ((ω+1)·ω) = ω² + 2`) with the
   root-absorbing `H = T` in `R₃` (`IsLh (R 1) (T * ω) (T * (ω + 1) + 1)`).
-/

namespace LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_rowOne_all coreBound_min1_of
  coreBound_mul_omega_lt_third_source)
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

/-! ### 2. Hard-Wall Corollaries of `min1_shift_iff_N` and Minimal-Counterexample Dichotomy -/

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

/-- **Upward hard-wall transfer across a `Min1` ordinal (`hardWall_min1_add_of_not_reach_N`):**
If `Min1 (rows 1) κ`, `0 < r`, `HardWall rows r`, and `¬ rows 1 κ (κ + r + 1)`, then
`HardWall rows (κ + r)`. -/
theorem hardWall_min1_add_of_not_reach_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ r : O} (hκ : Min1 (rows 1) κ) (_hr : 0 < r) (hHW : HardWall rows r)
    (hnr : ¬ rows 1 κ (κ + r + 1)) :
    HardWall rows (κ + r) := by
  intro u hu y hy hrow
  by_cases huκ : u < κ
  · exact min1_not_rows_lt_N hR hl hκ le_rfl hl huκ (le_self_add.trans hy.le) hrow
  · rcases (not_lt.1 huκ).eq_or_lt with rfl | hκu
    · have hle : κ + r + 1 ≤ y := Order.succ_le_of_lt hy
      exact hnr ((rowOneLaws_N hR hl).between hrow (le_self_add.trans (lt_add_pos_N (κ + r) zero_lt_one).le) hle)
    · let u' : O := u - κ
      let y' : O := y - κ
      have hu'0 : 0 < u' := lt_of_le_of_ne zero_le fun heq => by
        have hrec : κ + u' = u := Ordinal.add_sub_cancel_of_le hκu.le
        rw [← heq, add_zero] at hrec; exact ne_of_lt hκu hrec
      have hκu' : κ + u' = u := Ordinal.add_sub_cancel_of_le hκu.le
      have hκy' : κ + y' = y := Ordinal.add_sub_cancel_of_le (hκu.le.trans (hu.trans hy.le))
      have hu'_le_r : u' ≤ r := (add_le_add_iff_left κ).1 (hκu'.symm ▸ hu)
      have hr_lt_y' : r < y' := (add_lt_add_iff_left κ).1 (hκy'.symm ▸ hy)
      have hrow' : rows 1 u' y' :=
        (min1_shift_iff_N hR hl hκ y' u' hu'0 (hu'_le_r.trans hr_lt_y'.le) 1 le_rfl hl).1
          (by rwa [hκu', hκy'])
      exact hHW u' hu'_le_r y' hr_lt_y' hrow'

/-- **Exact hard-wall criterion above `Min1`:** for `Min1 (rows 1) κ` and `0 < r`,
`HardWall rows (κ + r) ↔ HardWall rows r ∧ ¬ rows 1 κ (κ + r + 1)`. -/
theorem hardWall_min1_add_iff_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {κ r : O} (hκ : Min1 (rows 1) κ) (hr : 0 < r) :
    HardWall rows (κ + r) ↔ HardWall rows r ∧ ¬ rows 1 κ (κ + r + 1) := by
  constructor
  · intro hHW
    refine ⟨hardWall_of_min1_add_N hR hl hκ hr hHW, fun hreach => ?_⟩
    exact hHW κ le_self_add (κ + r + 1) (lt_add_pos_N (κ + r) zero_lt_one) hreach
  · rintro ⟨hHW, hnr⟩
    exact hardWall_min1_add_of_not_reach_N hR hl hκ hr hHW hnr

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

/-! ### 3. Limit-Wall Reach and Hard-Wall Gap for Root-Absorbing Limit Hard Walls -/

section LimitWallGap

/-- Every `root (rows 1) x` is `Min1 (rows 1)`. -/
theorem min1_root_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) (x : O) :
    Min1 (rows 1) (root (rows 1) x) := by
  have L := rowOneLaws_N hR hl
  intro u hu hrow
  have hux : rows 1 u x := L.trans hrow (root_mem L x)
  exact not_le_of_gt hu (csInf_le (OrderBot.bddBelow _) hux)

/-- `H * ω` is `Min1 (rows 1)` for every positive hard wall `H`. -/
theorem min1_mul_omega_N (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) (hHpos : 0 < H) :
    Min1 (rows 1) (H * ω) := by
  intro u hu hrow
  rw [mul_omega_eq_iSup hHpos] at hu
  obtain ⟨K, hK⟩ := Ordinal.lt_iSup_iff.1 hu
  have hHK_lt : H * (K : O) < H * ω :=
    (Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 K)
  exact hardWall_mul_nat hR hl hH K u hK.le (H * ω) hHK_lt hrow

/-- **Limit-wall reach theorem (`rows1_mul_omega_add_self_add_one_of_root_absorb`):**
For any `level ≥ 1`, any pure `R_level` presentation `presents (· ≤ level) false rows`,
and any positive hard wall `H` (`HardWall rows H`, `0 < H`) whose row-1 root satisfies
`root (rows 1) H + H = H`:
`∀ d ≤ H + 1, rows 1 (H * ω) (H * ω + d)`.
In particular, `rows 1 (H * ω) (H * ω + H + 1)` holds, so `H * (ω + 1) = H * ω + H` is NOT a hard wall! -/
theorem rows1_mul_omega_add_self_add_one_of_root_absorb
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) (hHpos : 0 < H)
    (habs : root (rows 1) H + H = H) :
    ∀ d : O, d ≤ H + 1 → rows 1 (H * ω) (H * ω + d) := by
  have L := rowOneLaws_N hR hl
  let r₀ : O := root (rows 1) H
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne zero_le fun h0 =>
    hardWall_zero_N hR hl 0 le_rfl H hHpos (h0 ▸ root_mem L H)
  have hr₀_min1 : Min1 (rows 1) r₀ := min1_root_N hR hl H
  have hHω_min1 : Min1 (rows 1) (H * ω) := min1_mul_omega_N hR hl hH hHpos
  have hκ_min1 : ∀ K : ℕ, Min1 (rows 1) (H * (K : O) + r₀) := fun K =>
    (min1_add_iff_of_wall_N hR hl (hardWall_mul_nat hR hl hH K) hr₀_pos).2 hr₀_min1
  have hκ_reach : ∀ K : ℕ, rows 1 (H * (K : O) + r₀) ((H * (K : O) + r₀) + H) := fun K => by
    have heq : (H * (K : O) + r₀) + H = H * (K : O) + H := by rw [add_assoc, habs]
    rw [heq]
    have hr₀_le : r₀ ≤ H := csInf_le (OrderBot.bddBelow _) (L.refl H)
    exact (shift_iff_N hR hl (hardWall_mul_nat hR hl hH K) H r₀ hr₀_le 1 le_rfl hl).2
      (root_mem L H)
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
  intro hdH1
  rcases eq_zero_or_pos d with rfl | hdpos
  · rw [add_zero]; exact L.refl _
  · by_cases hsucc : ∃ c : O, d = c + 1
    · -- `d` is a successor ordinal: `d = c + 1 ≤ H + 1`, so `c ≤ H`.
      rcases hsucc with ⟨c, rfl⟩
      have hc_le_H : c ≤ H :=
        Order.succ_le_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hdH1)
      have hIH : ∀ a : O, a ≤ c → rows 1 (H * ω) (H * ω + a) := fun a ha =>
        ih a (ha.trans_lt (lt_add_pos_N c zero_lt_one))
          ((ha.trans hc_le_H).trans (lt_add_pos_N H zero_lt_one).le)
      -- Prove `rows 1 (H * ω) (H * ω + (c + 1))` directly via `hR.2 1`.
      rw [hR.2 1 (by decide) hl]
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
            have hex_v : ∀ i : Fin n, ∃ k : ℕ, v i.val < H * (k : O) := fun i => by
              have hlt : v i.val < H * ω := hv i.val i.isLt
              rw [mul_omega_eq_iSup hHpos] at hlt
              exact Ordinal.lt_iSup_iff.1 hlt
            have hex_x : ∀ t : Fin m, ∃ k : ℕ, x t < H * ω → x t < H * (k : O) := fun t => by
              by_cases hlt : x t < H * ω
              · rw [mul_omega_eq_iSup hHpos] at hlt
                obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt
                exact ⟨k, fun _ => hk⟩
              · exact ⟨0, fun h => absurd h hlt⟩
            let Kv : ℕ := (Finset.univ : Finset (Fin n)).sup fun i => Classical.choose (hex_v i)
            let Kx : ℕ := (Finset.univ : Finset (Fin m)).sup fun t => Classical.choose (hex_x t)
            let K : ℕ := max Kv Kx
            have hv_lt_K : ∀ i < n, v i < H * (K : O) := fun i hi => by
              have h1 := Classical.choose_spec (hex_v ⟨i, hi⟩)
              have hle : Classical.choose (hex_v ⟨i, hi⟩) ≤ K :=
                (Finset.le_sup (f := fun j : Fin n => Classical.choose (hex_v j))
                  (Finset.mem_univ ⟨i, hi⟩)).trans (le_max_left _ _)
              exact h1.trans_le ((Ordinal.isNormal_mul_right hHpos).monotone (by exact_mod_cast hle))
            have hx_lt_K : ∀ t : Fin m, x t < H * ω → x t < H * (K : O) := fun t hlt => by
              have h1 := Classical.choose_spec (hex_x t) hlt
              have hle : Classical.choose (hex_x t) ≤ K :=
                (Finset.le_sup (f := fun s : Fin m => Classical.choose (hex_x s))
                  (Finset.mem_univ t)).trans (le_max_right _ _)
              exact h1.trans_le ((Ordinal.isNormal_mul_right hHpos).monotone (by exact_mod_cast hle))
            let κ : O := H * ((K + 1 : ℕ) : O) + r₀
            have hHK_lt_κ : H * (K : O) < κ := by
              have h1 : H * (K : O) < H * ((K + 1 : ℕ) : O) :=
                (Ordinal.isNormal_mul_right hHpos).strictMono (by exact_mod_cast Nat.lt_succ_self K)
              exact h1.trans_le le_self_add
            let x' : Fin m → O := fun t =>
              if x t < H * ω then x t else κ + (x t - H * ω)
            have hx'_lt : ∀ t : Fin m, x' t < H * ω := fun t => by
              by_cases hlt : x t < H * ω
              · simp [x', hlt]
              · simp only [x', hlt, if_false]
                have hge : H * ω ≤ x t := not_lt.1 hlt
                have hsub_lt : x t - H * ω < c + 1 := sub_lt_of_lt_add_N hge (hx t)
                have hsub_le : x t - H * ω ≤ H :=
                  (Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hsub_lt)).trans hc_le_H
                have h1 : κ + (x t - H * ω) ≤ κ + H := (add_le_add_iff_left κ).2 hsub_le
                have h2 : κ + H = H * ((K + 2 : ℕ) : O) := by
                  have hr₀H : r₀ + H = H := habs
                  have hcast : ((K + 2 : ℕ) : O) = ((K + 1 : ℕ) : O) + 1 := by
                    rw [show K + 2 = (K + 1) + 1 by omega, Nat.cast_succ]
                  rw [hcast, mul_add, mul_one]
                  simp only [κ, add_assoc, hr₀H]
                have h3 : H * ((K + 2 : ℕ) : O) < H * ω :=
                  (Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))
                exact (h1.trans_eq h2).trans_lt h3
            refine ⟨x', hx'_lt, fun hev' => hnot ?_⟩
            have hST : SameTypeN rows level (m + n) (push m x v) (push m x' v) := by
              let w := push m x v
              let w' := push m x' v
              have hw_low : ∀ i < m + n, w i < H * ω → w i < H * (K : O) ∧ w' i = w i := by
                intro i hi hlt
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hlt ⊢
                  exact ⟨hx_lt_K ⟨i, hm⟩ hlt, by simp [x', hlt]⟩
                · simp only [w, w', push, hm, ↓reduceDIte]
                  exact ⟨hv_lt_K (i - m) (by omega), trivial⟩
              have hw_high : ∀ i < m + n, H * ω ≤ w i →
                  w i - H * ω ≤ c ∧ w' i = κ + (w i - H * ω) := by
                intro i hi hge
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hge ⊢
                  have hsub_lt : x ⟨i, hm⟩ - H * ω < c + 1 := sub_lt_of_lt_add_N hge (hx ⟨i, hm⟩)
                  exact ⟨Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hsub_lt),
                    by simp [x', not_lt_of_ge hge]⟩
                · exfalso
                  simp only [w, push, hm, ↓reduceDIte] at hge
                  exact not_lt_of_ge hge (hv (i - m) (by omega))
              intro i hi j hj
              change (w i ≤ w j ↔ w' i ≤ w' j) ∧
                ∀ k, 1 ≤ k → k ≤ level → (rows k (w i) (w j) ↔ rows k (w' i) (w' j))
              by_cases hLi : w i < H * ω <;> by_cases hLj : w j < H * ω
              · obtain ⟨_, hwi'⟩ := hw_low i hi hLi
                obtain ⟨_, hwj'⟩ := hw_low j hj hLj
                rw [hwi', hwj']; exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
              · obtain ⟨hwiK, hwi'⟩ := hw_low i hi hLi
                obtain ⟨_, hwj'⟩ := hw_high j hj (not_lt.1 hLj)
                have hlt_ij : w i < w j := hLi.trans_le (not_lt.1 hLj)
                have hHK_lt_wj' : H * (K : O) < w' j := by
                  rw [hwj']; exact hHK_lt_κ.trans_le le_self_add
                have hlt_ij' : w' i < w' j := (hwi'.symm ▸ hwiK).trans hHK_lt_wj'
                refine ⟨iff_of_true hlt_ij.le hlt_ij'.le, fun r hr1 hrl => ?_⟩
                have hHKW : Wall (rows 1) (H * (K : O)) := hardWall_mul_nat hR hl hH K
                exact iff_of_false
                  (wall_not_rows_N hHKW hR hl hr1 hrl hwiK.le
                    (((Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 K)).trans_le (not_lt.1 hLj)))
                  (wall_not_rows_N hHKW hR hl hr1 hrl (hwi'.symm ▸ hwiK.le) hHK_lt_wj')
              · obtain ⟨_, hwi'⟩ := hw_high i hi (not_lt.1 hLi)
                obtain ⟨hwjK, hwj'⟩ := hw_low j hj hLj
                have hlt_ji : w j < w i := hLj.trans_le (not_lt.1 hLi)
                have hlt_ji' : w' j < w' i := (hwj'.symm ▸ hwjK).trans (hwi'.symm ▸ hHK_lt_κ.trans_le le_self_add)
                exact ⟨iff_of_false (not_le_of_gt hlt_ji) (not_le_of_gt hlt_ji'),
                  fun r hr1 hrl => iff_of_false
                    (fun h => not_le_of_gt hlt_ji (rows_le_N hR hrl h))
                    (fun h => not_le_of_gt hlt_ji' (rows_le_N hR hrl h))⟩
              · have hgei : H * ω ≤ w i := not_lt.1 hLi
                have hgej : H * ω ≤ w j := not_lt.1 hLj
                obtain ⟨hai_le, hwi'⟩ := hw_high i hi hgei
                obtain ⟨haj_le, hwj'⟩ := hw_high j hj hgej
                let ai := w i - H * ω
                let aj := w j - H * ω
                have hwi_eq : w i = H * ω + ai := (Ordinal.add_sub_cancel_of_le hgei).symm
                have hwj_eq : w j = H * ω + aj := (Ordinal.add_sub_cancel_of_le hgej).symm
                have hwi'' : w' i = κ + ai := hwi'
                have hwj'' : w' j = κ + aj := hwj'
                rw [hwi_eq, hwj_eq, hwi'', hwj'']
                refine ⟨by rw [add_le_add_iff_left, add_le_add_iff_left], fun r hr1 hrl => ?_⟩
                rcases lt_trichotomy ai aj with hlt | heq | hgt
                · rcases eq_zero_or_pos ai with hai0 | hai_pos
                  · rw [hai0, add_zero, add_zero]
                    rcases eq_or_lt_of_le hr1 with rfl | hr2
                    · have h1_left : rows 1 (H * ω) (H * ω + aj) := hIH aj haj_le
                      have h1_right : rows 1 κ (κ + aj) :=
                        L.between (hκ_reach (K + 1)) le_self_add
                          ((add_le_add_iff_left κ).2 (haj_le.trans hc_le_H))
                      exact iff_of_true h1_left h1_right
                    · exact iff_of_false
                        (min1_not_rows_ge_two_N hR hl hHω_min1 hr2 hrl (lt_add_pos_N (H * ω) (hai0 ▸ hlt)))
                        (min1_not_rows_ge_two_N hR hl (hκ_min1 (K + 1)) hr2 hrl (lt_add_pos_N κ (hai0 ▸ hlt)))
                  · rw [min1_shift_iff_N hR hl hHω_min1 aj ai hai_pos hlt.le r hr1 hrl,
                        min1_shift_iff_N hR hl (hκ_min1 (K + 1)) aj ai hai_pos hlt.le r hr1 hrl]
                · rw [heq]
                  exact iff_of_true (rows_refl_N hR hr1 hrl _) (rows_refl_N hR hr1 hrl _)
                · exact iff_of_false
                    (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left (H * ω)).2 hgt))
                    (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left κ).2 hgt))
            exact (eval_congrN hR p (m + n) (push m x v) (push m x' v)
              (by simpa [List.sum_cons, List.sum_nil] using hs) hST).2 hev'
    · -- `d` is a positive limit ordinal (not of the form `c + 1`).
      refine rowOne_right_at_limit hR hl (lt_add_pos_N (H * ω) hdpos) ?_ fun z hz1 hz2 => ?_
      · intro p hp
        by_cases hp0 : p < H * ω
        · exact ⟨H * ω, lt_add_pos_N (H * ω) hdpos, hp0⟩
        · have hp_ge : H * ω ≤ p := not_lt.1 hp0
          have hsub_lt : p - H * ω < d := sub_lt_of_lt_add_N hp_ge hp
          have hsucc_lt : (p - H * ω) + 1 < d := by
            have hle : (p - H * ω) + 1 ≤ d :=
              by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hsub_lt
            exact lt_of_le_of_ne hle fun heq => hsucc ⟨p - H * ω, heq.symm⟩
          refine ⟨H * ω + ((p - H * ω) + 1), (add_lt_add_iff_left (H * ω)).2 hsucc_lt, ?_⟩
          have hrec : H * ω + (p - H * ω) = p := Ordinal.add_sub_cancel_of_le hp_ge
          calc p = H * ω + (p - H * ω) := hrec.symm
            _ < H * ω + ((p - H * ω) + 1) :=
                (add_lt_add_iff_left (H * ω)).2 (lt_add_pos_N (p - H * ω) zero_lt_one)
      · have hsub_lt : z - H * ω < d := sub_lt_of_lt_add_N hz1 hz2
        have hrec : H * ω + (z - H * ω) = z := Ordinal.add_sub_cancel_of_le hz1
        rw [← hrec]
        exact ih (z - H * ω) hsub_lt (hsub_lt.le.trans hdH1)

/-- **Hard-wall gap in `[H * ω, H * (ω + 1)]` (`no_hardWall_in_mul_omega_gap_N`):**
For any positive hard wall `H` with `root (rows 1) H + H = H`, NO ordinal `y` with
`H * ω ≤ y ≤ H * (ω + 1)` (including `H * (ω + 1)` itself!) is a hard wall. -/
theorem no_hardWall_in_mul_omega_gap_N
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) (hHpos : 0 < H)
    (habs : root (rows 1) H + H = H) {y : O} (hy1 : H * ω ≤ y) (hy2 : y ≤ H * (ω + 1)) :
    ¬ HardWall rows y := by
  intro hHW
  have hreach : rows 1 (H * ω) (H * ω + (H + 1)) :=
    rows1_mul_omega_add_self_add_one_of_root_absorb hR hl hH hHpos habs (H + 1) le_rfl
  have hy_lt : y < H * ω + (H + 1) := by
    have h1 : H * (ω + 1) = H * ω + H := by rw [mul_add, mul_one]
    rw [h1] at hy2
    rw [← add_assoc]
    exact hy2.trans_lt (lt_add_pos_N (H * ω + H) zero_lt_one)
  exact hHW (H * ω) hy1 (H * ω + (H + 1)) hy_lt hreach

end LimitWallGap

/-! ### 4. `WALLS3` Unconditional Barrier to `T * (ω * ω)` -/

section Walls3BarrierOmegaSq

variable {R : Rows}

/-- In any pure `R₃` presentation with first proper row-3 target `T`, `root (R 1) T = coreBound`
and `root (R 1) T + T = T`. -/
theorem first_third_root_eq_coreBound (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T) :
    root (R 1) T = coreBound ∧ root (R 1) T + T = T := by
  have hl : 1 ≤ 3 := by decide
  have L := rowOneLaws_N hR hl
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have hcb_pos : 0 < coreBound := RnBeyondCore.coreBound_pos
  have hcb_le_mul : coreBound ≤ coreBound * ω := by
    have h1 : (1 : O) ≤ ω := by simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).le
    simpa [mul_one] using (Ordinal.isNormal_mul_right hcb_pos).monotone h1
  have hcb_lt_T : coreBound < T := (hcb_le_mul.trans_lt hcb_mul_lt_a).trans ha
  have hS2 : presents (· ≤ 2) false (canon (· ≤ 2) false) := presents_canon _ _
  have hag : ∀ b ≤ T, ∀ x, R 1 x b ↔ canon (· ≤ 2) false 1 x b := fun b hb x =>
    lower_two_agreement_of_rowTargets hR hT b hb 1 (by decide) x
  have hcb_R1_T : R 1 coreBound T :=
    (hag T le_rfl coreBound).2 (coreBound_rowOne_all hS2 hcb_lt_T.le)
  have hroot_eq : root (R 1) T = coreBound := by
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) hcb_R1_T
    · by_contra hlt
      push Not at hlt
      have hrt_mem : R 1 (root (R 1) T) T := root_mem L T
      have hrt_cb : R 1 (root (R 1) T) coreBound := L.between hrt_mem hlt.le hcb_lt_T.le
      have hrt_cb' : canon (· ≤ 2) false 1 (root (R 1) T) coreBound :=
        (hag coreBound hcb_lt_T.le _).1 hrt_cb
      exact coreBound_min1_of hS2 (root (R 1) T) hlt hrt_cb'
  have habs : coreBound + T = T := by
    have hle : coreBound * ω ≤ T := (hcb_mul_lt_a.trans ha).le
    have h1 : coreBound + coreBound * ω = coreBound * ω := by
      calc coreBound + coreBound * ω = coreBound * 1 + coreBound * ω := by rw [mul_one]
        _ = coreBound * (1 + ω) := by rw [← mul_add]
        _ = coreBound * ω := by rw [one_add_omega0]
    calc coreBound + T = coreBound + (coreBound * ω + (T - coreBound * ω)) := by
          rw [Ordinal.add_sub_cancel_of_le hle]
      _ = (coreBound + coreBound * ω) + (T - coreBound * ω) := by rw [add_assoc]
      _ = coreBound * ω + (T - coreBound * ω) := by rw [h1]
      _ = T := Ordinal.add_sub_cancel_of_le hle
  exact ⟨hroot_eq, hroot_eq.symm ▸ habs⟩

/-- **Positive code for `T * (ω + 1) + 1` (`walls3_mul_omega_add_one_succ_pos`):**
In any pure `R₃` presentation with first proper row-3 target `T`, the ordinal
`T * (ω + 1) + 1` lies in `PosMinSet R 3` (witnessed by the 4-element positive demand
`x₀ < x₁ < x₂ < x₃ ∧ x₀ ≤₁ x₃ ∧ x₁ ≤₃ x₂`), and is a hard wall with
`root (R 1) (T * (ω + 1) + 1) = T * ω` and `IsLh (R 1) (T * ω) (T * (ω + 1) + 1)`. -/
theorem walls3_mul_omega_add_one_succ_pos (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T) :
    T * (ω + 1) + 1 ∈ PosMinSet R 3 ∧
    HardWall R (T * (ω + 1) + 1) ∧
    root (R 1) (T * (ω + 1) + 1) = T * ω ∧
    IsLh (R 1) (T * ω) (T * (ω + 1) + 1) := by
  have hl : 1 ≤ 3 := by decide
  have L := rowOneLaws_N hR hl
  have hTP : T ∈ PosMinSet R 3 := first_third_is_positive hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hTP)
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have ha_pos : 0 < a := (zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb_mul_lt_a
  have hTpos : 0 < T := ha_pos.trans ha
  have ⟨hroot_eq, habs⟩ := first_third_root_eq_coreBound hR hT ha hr
  have hTω_min1 : Min1 (R 1) (T * ω) := min1_mul_omega_N hR hl hTW hTpos
  have hmul1 : T * (ω + 1) = T * ω + T := by rw [mul_add, mul_one]
  have hreach : R 1 (T * ω) (T * (ω + 1) + 1) := by
    rw [hmul1, add_assoc]
    exact rows1_mul_omega_add_self_add_one_of_root_absorb hR hl hTW hTpos habs (T + 1) le_rfl
  -- Witness `T * (ω + 1) + 1 ∈ PosMinSet R 3` via the 4-element positive demand:
  -- `x₀ < x₁ < x₂ < x₃ ∧ R 1 x₀ x₃ ∧ R 3 x₁ x₂`.
  have hpos : T * (ω + 1) + 1 ∈ PosMinSet R 3 := by
    let D : PosDemand 3 3 := fun i j k =>
      decide ((i.val = 0 ∧ j.val = 3 ∧ k.val = 0) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 2))
    let w : Fin 4 → O := fun i =>
      if i.val = 0 then T * ω
      else if i.val = 1 then T * ω + a
      else if i.val = 2 then T * ω + T
      else T * ω + T + 1
    have hw : StrictMono w := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try (exfalso; exact not_lt_of_ge (by decide) hij)
      · exact lt_add_pos_N (T * ω) ha_pos
      · exact lt_add_pos_N (T * ω) hTpos
      · exact (lt_add_pos_N (T * ω) hTpos).trans (lt_add_pos_N (T * ω + T) zero_lt_one)
      · exact (add_lt_add_iff_left (T * ω)).2 ha
      · exact ((add_lt_add_iff_left (T * ω)).2 ha).trans (lt_add_pos_N (T * ω + T) zero_lt_one)
      · exact lt_add_pos_N (T * ω + T) zero_lt_one
    have hw_top : w ⟨3, by omega⟩ = T * (ω + 1) + 1 := by simp [w, hmul1]
    refine ⟨3, D, ⟨w, ⟨hw, ?_⟩, hw_top⟩, ?_⟩
    · intro i j k hd
      simp only [D, decide_eq_true_eq] at hd
      rcases hd with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨3, by omega⟩ := Fin.ext hj
        rw [hi', hj', hk]
        simpa [w, hmul1] using hreach
      · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        rw [hi', hj', hk]
        simpa [w] using (min1_shift_iff_N hR hl hTω_min1 T a ha_pos ha.le 3 (by decide) (by decide)).2 hr
    · intro v hv
      by_contra hlt
      push Not at hlt
      have hv3_le : v ⟨3, by omega⟩ ≤ T * ω + T := by
        have h1 : v ⟨3, by omega⟩ < T * ω + T + 1 := by rwa [hmul1] at hlt
        exact Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using h1)
      have hv01 : v ⟨0, by omega⟩ < v ⟨1, by omega⟩ := hv.1 (by decide)
      have hv12 : v ⟨1, by omega⟩ < v ⟨2, by omega⟩ := hv.1 (by decide)
      have hv23 : v ⟨2, by omega⟩ < v ⟨3, by omega⟩ := hv.1 (by decide)
      have hR1_03 : R 1 (v ⟨0, by omega⟩) (v ⟨3, by omega⟩) :=
        hv.2 ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ (by decide)
      have hR3_12 : R 3 (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) :=
        hv.2 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by decide)
      by_cases hv2_lt : v ⟨2, by omega⟩ < T * ω
      · -- `v 2 < T * ω`: locate `K` minimal with `v 2 ≤ T * K`.
        rw [mul_omega_eq_iSup hTpos] at hv2_lt
        obtain ⟨K₀, hK₀⟩ := Ordinal.lt_iSup_iff.1 hv2_lt
        let P : ℕ → Prop := fun k => v ⟨2, by omega⟩ ≤ T * (k : O)
        have hPex : ∃ k, P k := ⟨K₀, hK₀.le⟩
        let K := Nat.find hPex
        have hK_le : v ⟨2, by omega⟩ ≤ T * (K : O) := Nat.find_spec hPex
        cases hK : K with
        | zero =>
          have hv20 : v ⟨2, by omega⟩ = 0 := le_antisymm (by simpa [hK] using hK_le) zero_le
          exact not_lt_of_ge (hv20 ▸ zero_le) (hv01.trans hv12)
        | succ j =>
          have hj_lt : T * (j : O) < v ⟨2, by omega⟩ :=
            not_le.1 (Nat.find_min hPex (by omega : j < K))
          have hKj_eq : T * (K : O) = T * (j : O) + T := by
            rw [hK, Nat.cast_succ, mul_add, mul_one]
          rcases hK_le.eq_or_lt with heq | hstrict
          · -- `v 2 = T * K`, which is a hard wall, contradicting `v 0 < v 2 < v 3` and `R 1 (v 0) (v 3)`.
            have hW : HardWall R (v ⟨2, by omega⟩) := by
              rw [heq]; exact hardWall_mul_nat hR hl hTW K
            exact hW (v ⟨0, by omega⟩) (hv01.trans hv12).le (v ⟨3, by omega⟩) hv23 hR1_03
          · -- `T * j < v 2 < T * j + T`.
            rw [hKj_eq] at hstrict
            by_cases hv1_le : v ⟨1, by omega⟩ ≤ T * (j : O)
            · exact wall_not_rows_N (hardWall_mul_nat hR hl hTW j) hR hl (by decide) (by decide)
                hv1_le hj_lt hR3_12
            · have hv1_gt : T * (j : O) < v ⟨1, by omega⟩ := not_le.1 hv1_le
              let u1 := v ⟨1, by omega⟩ - T * (j : O)
              let u2 := v ⟨2, by omega⟩ - T * (j : O)
              have hu12 : u1 < u2 := by
                have h1 : T * (j : O) + u1 < T * (j : O) + u2 := by
                  rw [Ordinal.add_sub_cancel_of_le hv1_gt.le, Ordinal.add_sub_cancel_of_le hj_lt.le]
                  exact hv12
                exact (add_lt_add_iff_left _).1 h1
              have hu2_lt : u2 < T := sub_lt_of_lt_add_N hj_lt.le hstrict
              have hR3_u : R 3 u1 u2 :=
                (shift_iff_N hR hl (hardWall_mul_nat hR hl hTW j) u2 u1 hu12.le 3 (by decide) (by decide)).1
                  (by rwa [Ordinal.add_sub_cancel_of_le hv1_gt.le, Ordinal.add_sub_cancel_of_le hj_lt.le])
              exact not_le_of_gt hu2_lt (hT u1 u2 hu12 hR3_u)
      · -- `T * ω ≤ v 2 < v 3 ≤ T * ω + T`.
        have hv2_ge : T * ω ≤ v ⟨2, by omega⟩ := not_lt.1 hv2_lt
        have hv2_lt_sum : v ⟨2, by omega⟩ < T * ω + T := hv23.trans_le hv3_le
        by_cases hv1_lt : v ⟨1, by omega⟩ < T * ω
        · exact min1_not_rows_lt_N hR hl hTω_min1 (by decide) (by decide) hv1_lt hv2_ge hR3_12
        · rcases (not_lt.1 hv1_lt).eq_or_lt with heq | hv1_gt
          · have hlt_12 : T * ω < v ⟨2, by omega⟩ := heq ▸ hv12
            exact min1_not_rows_ge_two_N hR hl hTω_min1 (by decide) (by decide) hlt_12
              (heq ▸ hR3_12)
          · let u1 := v ⟨1, by omega⟩ - T * ω
            let u2 := v ⟨2, by omega⟩ - T * ω
            have hu1_pos : 0 < u1 := lt_of_le_of_ne zero_le fun h0 => by
              have hrec : T * ω + u1 = v ⟨1, by omega⟩ := Ordinal.add_sub_cancel_of_le hv1_gt.le
              rw [← h0, add_zero] at hrec; exact ne_of_lt hv1_gt hrec
            have hu12 : u1 < u2 := by
              have h1 : T * ω + u1 < T * ω + u2 := by
                rw [Ordinal.add_sub_cancel_of_le hv1_gt.le, Ordinal.add_sub_cancel_of_le hv2_ge]
                exact hv12
              exact (add_lt_add_iff_left _).1 h1
            have hu2_lt : u2 < T := sub_lt_of_lt_add_N hv2_ge hv2_lt_sum
            have hR3_u : R 3 u1 u2 :=
              (min1_shift_iff_N hR hl hTω_min1 u2 u1 hu1_pos hu12.le 3 (by decide) (by decide)).1
                (by rwa [Ordinal.add_sub_cancel_of_le hv1_gt.le, Ordinal.add_sub_cancel_of_le hv2_ge])
            exact not_le_of_gt hu2_lt (hT u1 u2 hu12 hR3_u)
  have hHW : HardWall R (T * (ω + 1) + 1) :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hpos)
  have hroot_Tω : root (R 1) (T * (ω + 1) + 1) = T * ω := by
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) hreach
    · by_contra hlt
      push Not at hlt
      have hrt_mem : R 1 (root (R 1) (T * (ω + 1) + 1)) (T * (ω + 1) + 1) := root_mem L _
      have hTω_le : T * ω ≤ T * (ω + 1) + 1 := by
        rw [hmul1]; exact le_self_add.trans le_self_add
      exact hTω_min1 _ hlt (L.between hrt_mem hlt.le hTω_le)
  have hisLh : IsLh (R 1) (T * ω) (T * (ω + 1) + 1) := by
    refine ⟨hreach, fun y hy => ?_⟩
    by_contra hgt
    push Not at hgt
    have hTω_le : T * ω ≤ T * (ω + 1) + 1 := by
      rw [hmul1]; exact le_self_add.trans le_self_add
    exact hHW (T * ω) hTω_le y hgt hy
  exact ⟨hpos, hHW, hroot_Tω, hisLh⟩

/-- **Unconditional `WALLS3` barrier up to `T * (ω + 1) + 1`:**
Every hard wall `H ≤ T * (ω + 1) + 1` lies in `PosMinSet R 3`. -/
theorem walls3_le_mul_omega_add_one_succ (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H : O} (hH : H ≤ T * (ω + 1) + 1) (hHW : HardWall R H) :
    H ∈ PosMinSet R 3 := by
  have hl : 1 ≤ 3 := by decide
  have hTP : T ∈ PosMinSet R 3 := first_third_is_positive hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hTP)
  have hTpos : 0 < T := (zero_le : 0 ≤ a).trans_lt ha
  have ⟨_, habs⟩ := first_third_root_eq_coreBound hR hT ha hr
  rcases hH.eq_or_lt with rfl | hlt
  · exact (walls3_mul_omega_add_one_succ_pos hR hT ha hr).1
  · have hle_gap : H ≤ T * (ω + 1) :=
      Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hlt)
    by_cases hH_le : H ≤ T * ω
    · exact walls3_le_mul_omega hR hT ha hr hH_le hHW
    · exfalso
      exact no_hardWall_in_mul_omega_gap_N hR hl hTW hTpos habs (not_le.1 hH_le).le hle_gap hHW

/-- **Unconditional `WALLS3` barrier up to `(T * (ω + 1) + 1) * (k + 1)` for every `k : ℕ`:** -/
theorem walls3_le_H1_mul_nat (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T) :
    ∀ k : ℕ, ∀ H : O, H ≤ (T * (ω + 1) + 1) * ((k + 1 : ℕ) : O) → HardWall R H →
      H ∈ PosMinSet R 3 := by
  have hl : 1 ≤ 3 := by decide
  let H1 : O := T * (ω + 1) + 1
  have ⟨hH1P, hH1W, _, _⟩ := walls3_mul_omega_add_one_succ_pos hR hT ha hr
  intro k
  induction k with
  | zero =>
    intro H hH hHW
    simpa [H1] using walls3_le_mul_omega_add_one_succ hR hT ha hr (by simpa [H1] using hH) hHW
  | succ m ih =>
    intro H hH hHW
    by_cases hle : H ≤ H1 * ((m + 1 : ℕ) : O)
    · exact ih H hle hHW
    · have hlt : H1 * ((m + 1 : ℕ) : O) < H := not_le.1 hle
      have hHmP : H1 * ((m + 1 : ℕ) : O) ∈ PosMinSet R 3 :=
        posMinSet_mul_nat hR hl hH1P (m + 1)
      have hHmW : HardWall R (H1 * ((m + 1 : ℕ) : O)) :=
        signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hHmP)
      let b : O := H - H1 * ((m + 1 : ℕ) : O)
      have hEq : H1 * ((m + 1 : ℕ) : O) + b = H := Ordinal.add_sub_cancel_of_le hlt.le
      have hb_le : b ≤ H1 := by
        have hsum : H1 * ((m + 1 : ℕ) : O) + H1 = H1 * ((m + 2 : ℕ) : O) := by
          symm
          rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        by_contra hbgt
        push Not at hbgt
        have h1 : H1 * ((m + 1 : ℕ) : O) + H1 < H1 * ((m + 1 : ℕ) : O) + b :=
          (add_lt_add_iff_left _).2 hbgt
        rw [hsum, hEq] at h1
        exact not_le_of_gt h1 hH
      have hbW : HardWall R b := by
        have hHW' : HardWall R (H1 * ((m + 1 : ℕ) : O) + b) := by rwa [hEq]
        exact (wall_add_iff_of_wall_N hR hl hHmW b).1 hHW'
      have hbP : b ∈ PosMinSet R 3 :=
        walls3_le_mul_omega_add_one_succ hR hT ha hr hb_le hbW
      rw [← hEq]
      exact posMinSet_add_of_mem hR hl hHmP hbP

/-- Ordinal identity `(T * (ω + 1) + 1) * ω = T * (ω * ω)` for any `1 < T`. -/
theorem H1_mul_omega_eq_mul_omega_sq {T : O} (hT1 : 1 < T) :
    (T * (ω + 1) + 1) * ω = T * (ω * ω) := by
  let H1 : O := T * (ω + 1) + 1
  have hTω_le : T * ω ≤ H1 := by
    change T * ω ≤ T * (ω + 1) + 1
    rw [mul_add, mul_one]
    exact le_self_add.trans le_self_add
  have hH1_le : H1 ≤ T * (ω + 2) := by
    have h2 : ω + (2 : O) = (ω + 1) + 1 := by rw [add_assoc]; norm_num
    calc T * (ω + 1) + 1 ≤ T * (ω + 1) + T := (add_le_add_iff_left (T * (ω + 1))).2 hT1.le
      _ = T * ((ω + 1) + 1) := by symm; rw [mul_add, mul_one]
      _ = T * (ω + 2) := by rw [← h2]
  apply le_antisymm
  · calc H1 * ω ≤ (T * (ω + 2)) * ω := mul_le_mul_left hH1_le ω
      _ = T * ((ω + 2) * ω) := by rw [mul_assoc]
      _ = T * (ω * ω) := by
        congr 1
        apply le_antisymm
        · rw [mul_omega_eq_iSup (Ordinal.omega0_pos.trans_le le_self_add)]
          refine ciSup_le fun k => ?_
          have h1 : (ω + 2) * (k : O) ≤ ω * ((2 * k : ℕ) : O) := by
            induction k with
            | zero => simp
            | succ j ih =>
              have h2ω : (2 : O) ≤ ω := by simpa using (Ordinal.natCast_lt_omega0 2).le
              calc (ω + 2) * ((j + 1 : ℕ) : O)
                  = (ω + 2) * (j : O) + (ω + 2) := by rw [Nat.cast_succ, mul_add, mul_one]
                _ ≤ ω * ((2 * j : ℕ) : O) + (ω + 2) := add_le_add ih le_rfl
                _ ≤ ω * ((2 * j : ℕ) : O) + (ω + ω) :=
                    (add_le_add_iff_left _).2 ((add_le_add_iff_left ω).2 h2ω)
                _ = ω * ((2 * j : ℕ) : O) + ω * ((2 : ℕ) : O) := by
                    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
                _ = ω * (((2 * j : ℕ) : O) + ((2 : ℕ) : O)) := by rw [← mul_add]
                _ = ω * ((2 * (j + 1) : ℕ) : O) := by
                    rw [show 2 * (j + 1) = 2 * j + 2 by omega, Nat.cast_add]
          exact h1.trans ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
            (Ordinal.natCast_lt_omega0 (2 * k)).le)
        · exact mul_le_mul_left le_self_add ω
  · calc T * (ω * ω) = (T * ω) * ω := by rw [mul_assoc]
      _ ≤ H1 * ω := mul_le_mul_left hTω_le ω

/-- **`WALLS3` unconditional `T * (ω * ω)` barrier (`walls3_le_mul_omega_sq`):**
For the first proper row-3 target `T`, EVERY hard wall `H ≤ T * (ω * ω)` lies in
`PosMinSet R 3` (and hence in `canonicalRange 3`). In particular, `T * (ω * ω)` itself
is not a hard wall. -/
theorem walls3_le_mul_omega_sq (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H : O} (hH : H ≤ T * (ω * ω)) (hHW : HardWall R H) :
    H ∈ PosMinSet R 3 := by
  have hl : 1 ≤ 3 := by decide
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have hT1 : (1 : O) < T := by
    have h1_lt_ω : (1 : O) < ω := by
      simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1
    have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    have hω_le : ω ≤ coreBound * ω := by
      simpa [one_mul] using mul_le_mul_left hcb1 ω
    exact (h1_lt_ω.trans_le hω_le).trans (hcb_mul_lt_a.trans ha)
  let H1 : O := T * (ω + 1) + 1
  have hH1_eq : H1 * ω = T * (ω * ω) := H1_mul_omega_eq_mul_omega_sq hT1
  have hH1W : HardWall R H1 := (walls3_mul_omega_add_one_succ_pos hR hT ha hr).2.1
  have hH1pos : 0 < H1 := (zero_le : (0 : O) ≤ T * (ω + 1)).trans_lt (lt_add_pos_N _ zero_lt_one)
  rw [← hH1_eq] at hH
  rcases lt_or_eq_of_le hH with hlt | rfl
  · rw [mul_omega_eq_iSup hH1pos] at hlt
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt
    have hk_le : H ≤ H1 * ((k + 1 : ℕ) : O) :=
      hk.le.trans ((Ordinal.isNormal_mul_right hH1pos).monotone (by exact_mod_cast Nat.le_succ k))
    exact walls3_le_H1_mul_nat hR hT ha hr k H hk_le hHW
  · exact absurd hHW (not_hardWall_mul_omega hR hl hH1W hH1pos)

/-- Any least counterexample `H₀` to `HardWallConverseN 3` has its row-1 root at or above
`T * (ω * ω)`, and hence satisfies `T * (ω * ω) ≤ root (R 1) H₀ < H₀`. -/
theorem walls3_counterexample_root_ge_mul_omega_sq (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    T * (ω * ω) ≤ root (R 1) H₀ ∧ root (R 1) H₀ < H₀ := by
  have hl : 1 ≤ 3 := by decide
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have hT1 : (1 : O) < T := by
    have h1_lt_ω : (1 : O) < ω := by
      simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1
    have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    have hω_le : ω ≤ coreBound * ω := by
      simpa [one_mul] using mul_le_mul_left hcb1 ω
    exact (h1_lt_ω.trans_le hω_le).trans (hcb_mul_lt_a.trans ha)
  let H1 : O := T * (ω + 1) + 1
  have hH1_eq : H1 * ω = T * (ω * ω) := H1_mul_omega_eq_mul_omega_sq hT1
  have hH1W : HardWall R H1 := (walls3_mul_omega_add_one_succ_pos hR hT ha hr).2.1
  have hH1pos : 0 < H1 := (zero_le : (0 : O) ≤ T * (ω + 1)).trans_lt (lt_add_pos_N _ zero_lt_one)
  rw [leastNonPosWall_root_eq_sup hR hl hmin]
  refine ⟨?_, leastNonPosWall_sup_lt hR hl hmin⟩
  rw [← hH1_eq, mul_omega_eq_iSup hH1pos]
  refine ciSup_le fun k => ?_
  have hHkW : HardWall R (H1 * (k : O)) := hardWall_mul_nat hR hl hH1W k
  have hHk_lt : H1 * (k : O) < H₀ := by
    by_contra hge
    push Not at hge
    have hH₀_le : H₀ ≤ H1 * ((k + 1 : ℕ) : O) :=
      hge.trans ((Ordinal.isNormal_mul_right hH1pos).monotone (by exact_mod_cast Nat.le_succ k))
    exact hmin.2.1 (walls3_le_H1_mul_nat hR hT ha hr k H₀ hH₀_le hmin.1)
  have hA_bdd : BddAbove { H : O | HardWall R H ∧ H < H₀ } := ⟨H₀, fun _ h => h.2.le⟩
  exact le_csSup hA_bdd ⟨hHkW, hHk_lt⟩

end Walls3BarrierOmegaSq

/-! ### 6. General `Min1`-Cofinal Limit Reach and the Infinite `T · ω^(n+1) + T + (n+1)` Hierarchy (`WALLS3` Barrier to `T · ω^ω`) -/

section MulOmegaPowOmega

private lemma ord_mul_pos {a b : O} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  pos_iff_ne_zero.2 (mul_ne_zero ha.ne' hb.ne')

private lemma ord_mul_two (a : O) : a * (2 : O) = a + a := by
  rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]

/-- General `Min1`-cofinal limit-reach theorem for pure `R_level` (`level ≥ 1`):
if `H > 0` is a hard wall, `M = H * ω`, and above every `H * K` there exists a `Min1 (rows 1)`
ordinal `κ` with `κ + ρ < M` and `rows 1 κ (κ + ρ)`, then `∀ d ≤ ρ + 1, rows 1 M (M + d)`. -/
theorem rows1_limit_of_min1_reach_N
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H M ρ : O} (hH : HardWall rows H) (hHpos : 0 < H)
    (hM : M = H * ω)
    (hκ : ∀ K : ℕ, ∃ κ : O,
      H * (K : O) < κ ∧
      κ + ρ < M ∧
      Min1 (rows 1) κ ∧
      rows 1 κ (κ + ρ)) :
    ∀ d : O, d ≤ ρ + 1 → rows 1 M (M + d) := by
  have L := rowOneLaws_N hR hl
  have hM_min1 : Min1 (rows 1) M := by
    rw [hM]; exact min1_mul_omega_N hR hl hH hHpos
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
        ih b (hb.trans_lt (lt_add_pos_N c zero_lt_one)) (hb.trans (hc_le_ρ.trans le_self_add))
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
            have hex_v : ∀ i : Fin n, ∃ k : ℕ, v i.val < H * (k : O) := fun i => by
              have hlt : v i.val < H * ω := hM ▸ hv i.val i.isLt
              rw [mul_omega_eq_iSup hHpos] at hlt
              exact Ordinal.lt_iSup_iff.1 hlt
            have hex_x : ∀ t : Fin m, ∃ k : ℕ, x t < M → x t < H * (k : O) := fun t => by
              by_cases hlt : x t < M
              · have hlt' : x t < H * ω := hM ▸ hlt
                rw [mul_omega_eq_iSup hHpos] at hlt'
                obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt'
                exact ⟨k, fun _ => hk⟩
              · exact ⟨0, fun h => absurd h hlt⟩
            let Kv : ℕ := (Finset.univ : Finset (Fin n)).sup fun i => Classical.choose (hex_v i)
            let Kx : ℕ := (Finset.univ : Finset (Fin m)).sup fun t => Classical.choose (hex_x t)
            let K : ℕ := max Kv Kx
            have hv_lt_K : ∀ i < n, v i < H * (K : O) := fun i hi => by
              have h1 := Classical.choose_spec (hex_v ⟨i, hi⟩)
              have hle : Classical.choose (hex_v ⟨i, hi⟩) ≤ K :=
                (Finset.le_sup (f := fun j : Fin n => Classical.choose (hex_v j))
                  (Finset.mem_univ ⟨i, hi⟩)).trans (le_max_left _ _)
              exact h1.trans_le ((Ordinal.isNormal_mul_right hHpos).monotone (by exact_mod_cast hle))
            have hx_lt_K : ∀ t : Fin m, x t < M → x t < H * (K : O) := fun t hlt => by
              have h1 := Classical.choose_spec (hex_x t) hlt
              have hle : Classical.choose (hex_x t) ≤ K :=
                (Finset.le_sup (f := fun s : Fin m => Classical.choose (hex_x s))
                  (Finset.mem_univ t)).trans (le_max_right _ _)
              exact h1.trans_le ((Ordinal.isNormal_mul_right hHpos).monotone (by exact_mod_cast hle))
            obtain ⟨κ, hHK_lt_κ, hκρ_lt_M, hκ_min1, hκ_reach⟩ := hκ K
            let x' : Fin m → O := fun t => if x t < M then x t else κ + (x t - M)
            have hx'_lt : ∀ t : Fin m, x' t < M := fun t => by
              by_cases hlt : x t < M
              · simp [x', hlt]
              · simp only [x', hlt, if_false]
                have hge : M ≤ x t := not_lt.1 hlt
                have hsub_lt : x t - M < c + 1 := sub_lt_of_lt_add_N hge (hx t)
                have hsub_le : x t - M ≤ ρ :=
                  (Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hsub_lt)).trans hc_le_ρ
                exact ((add_le_add_iff_left κ).2 hsub_le).trans_lt hκρ_lt_M
            refine ⟨x', hx'_lt, fun hev' => hnot ?_⟩
            have hST : SameTypeN rows level (m + n) (push m x v) (push m x' v) := by
              let w := push m x v
              let w' := push m x' v
              have hw_low : ∀ i < m + n, w i < M → w i < H * (K : O) ∧ w' i = w i := by
                intro i hi hlt
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hlt ⊢
                  exact ⟨hx_lt_K ⟨i, hm⟩ hlt, by simp [x', hlt]⟩
                · simp only [w, w', push, hm, ↓reduceDIte]
                  exact ⟨hv_lt_K (i - m) (by omega), trivial⟩
              have hw_high : ∀ i < m + n, M ≤ w i →
                  w i - M ≤ c ∧ w' i = κ + (w i - M) := by
                intro i hi hge
                by_cases hm : i < m
                · simp only [w, w', push, hm, ↓reduceDIte] at hge ⊢
                  have hsub_lt : x ⟨i, hm⟩ - M < c + 1 := sub_lt_of_lt_add_N hge (hx ⟨i, hm⟩)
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
              · obtain ⟨hwiK, hwi'⟩ := hw_low i hi hLi
                obtain ⟨_, hwj'⟩ := hw_high j hj (not_lt.1 hLj)
                have hlt_ij : w i < w j := hLi.trans_le (not_lt.1 hLj)
                have hHK_lt_wj' : H * (K : O) < w' j := by
                  rw [hwj']; exact hHK_lt_κ.trans_le le_self_add
                have hlt_ij' : w' i < w' j := (hwi'.symm ▸ hwiK).trans hHK_lt_wj'
                refine ⟨iff_of_true hlt_ij.le hlt_ij'.le, fun r hr1 hrl => ?_⟩
                have hHKW : Wall (rows 1) (H * (K : O)) := hardWall_mul_nat hR hl hH K
                have hHK_lt_M : H * (K : O) < M := by
                  rw [hM]
                  exact (Ordinal.isNormal_mul_right hHpos).strictMono (Ordinal.natCast_lt_omega0 K)
                exact iff_of_false
                  (wall_not_rows_N hHKW hR hl hr1 hrl hwiK.le (hHK_lt_M.trans_le (not_lt.1 hLj)))
                  (wall_not_rows_N hHKW hR hl hr1 hrl (hwi'.symm ▸ hwiK.le) hHK_lt_wj')
              · obtain ⟨_, hwi'⟩ := hw_high i hi (not_lt.1 hLi)
                obtain ⟨hwjK, hwj'⟩ := hw_low j hj hLj
                have hlt_ji : w j < w i := hLj.trans_le (not_lt.1 hLi)
                have hlt_ji' : w' j < w' i :=
                  (hwj'.symm ▸ hwjK).trans (hwi'.symm ▸ hHK_lt_κ.trans_le le_self_add)
                exact ⟨iff_of_false (not_le_of_gt hlt_ji) (not_le_of_gt hlt_ji'),
                  fun r hr1 hrl => iff_of_false
                    (fun h => not_le_of_gt hlt_ji (rows_le_N hR hrl h))
                    (fun h => not_le_of_gt hlt_ji' (rows_le_N hR hrl h))⟩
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
                        (min1_not_rows_ge_two_N hR hl hM_min1 hr2 hrl (lt_add_pos_N M (hai0 ▸ hlt)))
                        (min1_not_rows_ge_two_N hR hl hκ_min1 hr2 hrl (lt_add_pos_N κ (hai0 ▸ hlt)))
                  · rw [min1_shift_iff_N hR hl hM_min1 aj ai hai_pos hlt.le r hr1 hrl,
                        min1_shift_iff_N hR hl hκ_min1 aj ai hai_pos hlt.le r hr1 hrl]
                · change rows r (M + ai) (M + aj) ↔ rows r (κ + ai) (κ + aj)
                  rw [heq]
                  exact iff_of_true (rows_refl_N hR hr1 hrl _) (rows_refl_N hR hr1 hrl _)
                · exact iff_of_false
                    (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left M).2 hgt))
                    (fun h => not_lt_of_ge (rows_le_N hR hrl h) ((add_lt_add_iff_left κ).2 hgt))
            exact (eval_congrN hR p (m + n) (push m x v) (push m x' v)
              (by simpa [List.sum_cons, List.sum_nil] using hs) hST).2 hev'
    · refine rowOne_right_at_limit hR hl (lt_add_pos_N M hdpos) ?_ fun z hz1 hz2 => ?_
      · intro p hp
        by_cases hp0 : p < M
        · exact ⟨M, lt_add_pos_N M hdpos, hp0⟩
        · have hp_ge : M ≤ p := not_lt.1 hp0
          have hsub_lt : p - M < d := sub_lt_of_lt_add_N hp_ge hp
          have hsucc_lt : (p - M) + 1 < d := by
            have hle : (p - M) + 1 ≤ d := by
              simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hsub_lt
            exact lt_of_le_of_ne hle fun heq => hsucc ⟨p - M, heq.symm⟩
          refine ⟨M + ((p - M) + 1), (add_lt_add_iff_left M).2 hsucc_lt, ?_⟩
          calc p = M + (p - M) := (Ordinal.add_sub_cancel_of_le hp_ge).symm
            _ < M + ((p - M) + 1) := (add_lt_add_iff_left M).2 (lt_add_pos_N (p - M) zero_lt_one)
      · have hsub_lt : z - M < d := sub_lt_of_lt_add_N hz1 hz2
        rw [← Ordinal.add_sub_cancel_of_le hz1]
        exact ih (z - M) hsub_lt (hsub_lt.le.trans hd)

/-- If `rows 1 M (M + ρ)`, then no ordinal in `[M, M + ρ)` is a hard wall. -/
theorem no_hardWall_in_min1_reach_gap_N
    {M ρ : O} (hreach : rows 1 M (M + ρ))
    {y : O} (hy1 : M ≤ y) (hy2 : y < M + ρ) :
    ¬ HardWall rows y :=
  fun hHW => hHW M hy1 (M + ρ) hy2 hreach

/-- Ordinal helper: if `ω < T`, then for any `n : ℕ`,
`(T * ω ^ (n + 1) + (T + (n + 1))) * ω = T * ω ^ (n + 2)`. -/
theorem Hn_mul_omega_eq_next {T : O} (hω_lt_T : ω < T) (n : ℕ) :
    (T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O))) * ω =
      T * ω ^ ((n + 2 : ℕ) : O) := by
  have hTpos : 0 < T := Ordinal.omega0_pos.trans hω_lt_T
  let M : O := T * ω ^ ((n + 1 : ℕ) : O)
  let ρ : O := T + ((n + 1 : ℕ) : O)
  have hρ_le_M : ρ ≤ M := by
    have hω_le_pow : ω ≤ ω ^ ((n + 1 : ℕ) : O) := by
      simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos (show (1 : O) ≤ ((n + 1 : ℕ) : O) by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hTω_le_M : T * ω ≤ M := mul_le_mul_right hω_le_pow T
    have h2ω : (2 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 2
    have hnat_lt_T : ((n + 1 : ℕ) : O) < T := (Ordinal.natCast_lt_omega0 (n + 1)).trans hω_lt_T
    have h1 : T + ((n + 1 : ℕ) : O) < T * (2 : O) := by
      rw [ord_mul_two]
      exact (add_lt_add_iff_left T).2 hnat_lt_T
    have hρ_lt_Tω : ρ < T * ω := h1.trans ((Ordinal.isNormal_mul_right hTpos).strictMono h2ω)
    exact hρ_lt_Tω.le.trans hTω_le_M
  have h2ω : (2 : O) * ω = ω := by
    apply le_antisymm
    · rw [mul_omega_eq_iSup (by norm_num : (0 : O) < 2)]
      refine ciSup_le fun k => ?_
      have h : (2 : O) * (k : O) = ((2 * k : ℕ) : O) := by norm_cast
      rw [h]; exact (Ordinal.natCast_lt_omega0 (2 * k)).le
    · have hle : (1 : O) ≤ (2 : O) := by norm_num
      simpa [one_mul] using mul_le_mul_left hle ω
  apply le_antisymm
  · calc (M + ρ) * ω
        ≤ (M + M) * ω := mul_le_mul_left (add_le_add_right hρ_le_M M) ω
      _ = (M * (2 : O)) * ω := by rw [ord_mul_two]
      _ = M * ((2 : O) * ω) := by rw [mul_assoc]
      _ = M * ω := by rw [h2ω]
      _ = T * (ω ^ ((n + 1 : ℕ) : O) * ω) := by simp [M, mul_assoc]
      _ = T * ω ^ ((n + 2 : ℕ) : O) := by
            congr 1
            rw [← Ordinal.opow_succ, Order.succ_eq_add_one,
                show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by
                  rw [show n + 2 = (n + 1) + 1 by omega, Nat.cast_succ]]
  · calc T * ω ^ ((n + 2 : ℕ) : O)
        = T * (ω ^ ((n + 1 : ℕ) : O) * ω) := by
            congr 1
            rw [show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by
                  rw [show n + 2 = (n + 1) + 1 by omega, Nat.cast_succ],
                ← Order.succ_eq_add_one, Ordinal.opow_succ]
      _ = M * ω := by simp [M, mul_assoc]
      _ ≤ (M + ρ) * ω := mul_le_mul_left le_self_add ω

/-- Ordinal helper: `T * ω ^ ω = ⨆ n : ℕ, T * ω ^ (n + 1)` for `0 < T`. -/
theorem mul_omega_pow_omega_eq_iSup {T : O} (hTpos : 0 < T) :
    T * ω ^ ω = ⨆ n : ℕ, T * ω ^ ((n + 1 : ℕ) : O) := by
  have h1 : ω ^ ω = ⨆ n : ℕ, ω ^ ((n + 1 : ℕ) : O) := by
    apply le_antisymm
    · have hN := Ordinal.isNormal_opow Ordinal.one_lt_omega0
      have hmap : ω ^ ω = ⨆ n : ℕ, ω ^ (n : O) := by
        have h := hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩
        rwa [Ordinal.iSup_natCast] at h
      rw [hmap]
      refine ciSup_le fun n => ?_
      exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos
        (show (n : O) ≤ ((n + 1 : ℕ) : O) by exact_mod_cast Nat.le_succ n)).trans
        (le_ciSup Ordinal.bddAbove_of_small n)
    · refine ciSup_le fun n => ?_
      exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.natCast_lt_omega0 (n + 1)).le
  rw [h1]
  exact (Ordinal.isNormal_mul_right hTpos).map_iSup
    ⟨ω ^ ω, by rintro _ ⟨n, rfl⟩; exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.natCast_lt_omega0 (n + 1)).le⟩

/-- The positive demand `D n` on `Fin (n + 4)` in pure `R₃`:
`x₀ < x₁ < ... < x_{n+3} ∧ R 1 x₀ x_{n+3} ∧ R 3 x₁ x₂`. -/
def posDemandD (n : ℕ) : PosDemand 3 (n + 3) := fun i j k =>
  decide ((i.val = 0 ∧ j.val = n + 3 ∧ k.val = 0) ∨ (i.val = 1 ∧ j.val = 2 ∧ k.val = 2))

/-- **Unconditional infinite `WALLS3` hierarchy (`walls3_omega_pow_tower`):**
For `presents (· ≤ 3) false R` and the first proper row-3 target `T` (`RowTargetsAbove R 3 T`,
`a < T`, `R 3 a T`), define for every `n : ℕ`:
- `M n := T * ω ^ (n + 1)`,
- `ρ n := T + (n + 1)`,
- `H n := M n + ρ n`.

Then for **every** `n : ℕ`:
1. `R 1 (M n) (H n)` (reach of `M n`),
2. `Min1 (R 1) (M n)`,
3. `H n ∈ PosMinSet R 3` (witnessed by `posDemandD n`),
4. `HardWall R (H n)` and `IsLh (R 1) (M n) (H n)` (so `H n` is the exact next hard wall above `M n`),
5. every hard wall `h ≤ H n` lies in `PosMinSet R 3`, and
6. every solution `v` of `posDemandD n` satisfies `H n ≤ v ⟨n + 3, by omega⟩`. -/
theorem walls3_omega_pow_tower (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T) :
    ∀ n : ℕ,
      let M : O := T * ω ^ ((n + 1 : ℕ) : O)
      let ρ : O := T + ((n + 1 : ℕ) : O)
      let H : O := M + ρ
      R 1 M H ∧
      Min1 (R 1) M ∧
      H ∈ PosMinSet R 3 ∧
      HardWall R H ∧
      IsLh (R 1) M H ∧
      (∀ h : O, h ≤ H → HardWall R h → h ∈ PosMinSet R 3) ∧
      (∀ v : Fin (n + 4) → O,
        (StrictMono v ∧ ∀ i j k, posDemandD n i j k = true → R (k.val + 1) (v i) (v j)) →
        H ≤ v ⟨n + 3, by omega⟩) := by
  have hl : 1 ≤ 3 := by decide
  have L := rowOneLaws_N hR hl
  have hTP : T ∈ PosMinSet R 3 := first_third_is_positive hT ha hr
  have hTW : HardWall R T :=
    signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hTP)
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have ha_pos : 0 < a := (zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb_mul_lt_a
  have hTpos : 0 < T := ha_pos.trans ha
  have hω_lt_T : ω < T := by
    have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    have h1 : ω ≤ coreBound * ω := by simpa [one_mul] using mul_le_mul_left hcb1 ω
    exact (h1.trans_lt hcb_mul_lt_a).trans ha
  have restrict_D : ∀ (m : ℕ) (v : Fin (m + 5) → O),
      (StrictMono v ∧ ∀ i j k, posDemandD (m + 1) i j k = true → R (k.val + 1) (v i) (v j)) →
      let v' : Fin (m + 4) → O := fun i => v ⟨i.val, by omega⟩
      StrictMono v' ∧ ∀ i j k, posDemandD m i j k = true → R (k.val + 1) (v' i) (v' j) := by
    intro m v hv
    refine ⟨fun i j hij => hv.1 hij, fun i j k hd => ?_⟩
    simp only [posDemandD, decide_eq_true_eq] at hd
    rcases hd with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · have hi' : (⟨i.val, by omega⟩ : Fin (m + 5)) = ⟨0, by omega⟩ := Fin.ext hi
      have hj' : (⟨j.val, by omega⟩ : Fin (m + 5)) = ⟨m + 3, by omega⟩ := Fin.ext hj
      rw [hk]
      dsimp only
      rw [hi', hj']
      have h1 : R 1 (v ⟨0, by omega⟩) (v ⟨m + 4, by omega⟩) :=
        hv.2 ⟨0, by omega⟩ ⟨m + 4, by omega⟩ ⟨0, by omega⟩ (by simp [posDemandD])
      have hle1 : v ⟨0, by omega⟩ ≤ v ⟨m + 3, by omega⟩ := (hv.1 (by show 0 < m + 3; omega)).le
      have hle2 : v ⟨m + 3, by omega⟩ ≤ v ⟨m + 4, by omega⟩ := (hv.1 (by show m + 3 < m + 4; omega)).le
      exact L.between h1 hle1 hle2
    · have hi' : (⟨i.val, by omega⟩ : Fin (m + 5)) = ⟨1, by omega⟩ := Fin.ext hi
      have hj' : (⟨j.val, by omega⟩ : Fin (m + 5)) = ⟨2, by omega⟩ := Fin.ext hj
      rw [hk]
      dsimp only
      rw [hi', hj']
      exact hv.2 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp [posDemandD])
  have mul_nat_le : ∀ (H : O), H ∈ PosMinSet R 3 →
      (∀ h : O, h ≤ H → HardWall R h → h ∈ PosMinSet R 3) →
      ∀ k : ℕ, ∀ h : O, h ≤ H * ((k + 1 : ℕ) : O) → HardWall R h → h ∈ PosMinSet R 3 := by
    intro H hHP hAll k
    have hHW : HardWall R H :=
      signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hHP)
    induction k with
    | zero => intro h hh hW; exact hAll h (by simpa using hh) hW
    | succ m ih =>
      intro h hh hW
      by_cases hle : h ≤ H * ((m + 1 : ℕ) : O)
      · exact ih h hle hW
      · have hlt : H * ((m + 1 : ℕ) : O) < h := not_le.1 hle
        have hHmP : H * ((m + 1 : ℕ) : O) ∈ PosMinSet R 3 := posMinSet_mul_nat hR hl hHP (m + 1)
        have hHmW : HardWall R (H * ((m + 1 : ℕ) : O)) :=
          signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hHmP)
        let b : O := h - H * ((m + 1 : ℕ) : O)
        have hEq : H * ((m + 1 : ℕ) : O) + b = h := Ordinal.add_sub_cancel_of_le hlt.le
        have hb_le : b ≤ H := by
          have hsum : H * ((m + 1 : ℕ) : O) + H = H * ((m + 2 : ℕ) : O) := by
            symm
            rw [show m + 2 = (m + 1) + 1 by omega, Nat.cast_succ, mul_add, mul_one]
          by_contra hbgt
          push Not at hbgt
          have h1 : H * ((m + 1 : ℕ) : O) + H < H * ((m + 1 : ℕ) : O) + b :=
            (add_lt_add_iff_left _).2 hbgt
          rw [hsum, hEq] at h1
          exact not_le_of_gt h1 hh
        have hbW : HardWall R b := (wall_add_iff_of_wall_N hR hl hHmW b).1 (by rwa [hEq])
        have hbP : b ∈ PosMinSet R 3 := hAll b hb_le hbW
        rw [← hEq]
        exact posMinSet_add_of_mem hR hl hHmP hbP
  have no_D_above_min1 : ∀ (n : ℕ) (M : O), Min1 (R 1) M →
      ∀ v : Fin (n + 4) → O,
        (StrictMono v ∧ ∀ i j k, posDemandD n i j k = true → R (k.val + 1) (v i) (v j)) →
        v ⟨n + 3, by omega⟩ ≤ M + (T + (n : O)) →
        ¬ (v ⟨0, by omega⟩ = M) := by
    intro n M hMmin1 v hv hle hv0
    have hR3_12 : R 3 (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) :=
      hv.2 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp [posDemandD])
    have hv01 : M < v ⟨1, by omega⟩ := hv0 ▸ hv.1 (show (⟨0, by omega⟩ : Fin (n + 4)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.2 Nat.zero_lt_one)
    have hv12 : v ⟨1, by omega⟩ < v ⟨2, by omega⟩ := hv.1 (show (⟨1, by omega⟩ : Fin (n + 4)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.2 (Nat.lt_succ_self 1))
    have hv2_ge_T : M + T ≤ v ⟨2, by omega⟩ := by
      let u1 := v ⟨1, by omega⟩ - M
      let u2 := v ⟨2, by omega⟩ - M
      have hrec1 : M + u1 = v ⟨1, by omega⟩ := Ordinal.add_sub_cancel_of_le hv01.le
      have hrec2 : M + u2 = v ⟨2, by omega⟩ := Ordinal.add_sub_cancel_of_le (hv01.trans hv12).le
      have hu1_pos : 0 < u1 := lt_of_le_of_ne zero_le fun h0 => by
        rw [← h0, add_zero] at hrec1; exact ne_of_lt hv01 hrec1
      have hu12 : u1 < u2 := (add_lt_add_iff_left M).1 (by rwa [hrec1, hrec2])
      have hR3_u : R 3 u1 u2 :=
        (min1_shift_iff_N hR hl hMmin1 u2 u1 hu1_pos hu12.le 3 (by decide) (by decide)).1
          (by rwa [hrec1, hrec2])
      have hT_le_u2 : T ≤ u2 := hT u1 u2 hu12 hR3_u
      rw [← hrec2]
      exact (add_le_add_iff_left M).2 hT_le_u2
    have hstep : ∀ k : ℕ, (hk : k ≤ n + 1) →
        M + (T + (k : O)) ≤ v ⟨2 + k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; simpa using hv2_ge_T
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hlt : v ⟨2 + j, by omega⟩ < v ⟨2 + (j + 1), by omega⟩ :=
          hv.1 (by show 2 + j < 2 + (j + 1); omega)
        have hle1 : M + (T + (j : O)) + 1 ≤ v ⟨2 + (j + 1), by omega⟩ := by
          simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (hprev.trans_lt hlt)
        simpa [Nat.cast_succ, add_assoc] using hle1
    have hfin : M + (T + ((n + 1 : ℕ) : O)) ≤ v ⟨n + 3, by omega⟩ := by
      simpa [show 2 + (n + 1) = n + 3 by omega] using hstep (n + 1) le_rfl
    have hcontra : M + (T + ((n + 1 : ℕ) : O)) ≤ M + (T + (n : O)) := hfin.trans hle
    have hlt_bad : M + (T + (n : O)) < M + (T + ((n + 1 : ℕ) : O)) := by
      rw [Nat.cast_succ, ← add_assoc T (n : O) 1, ← add_assoc M (T + (n : O)) 1]
      exact lt_add_pos_N (M + (T + (n : O))) zero_lt_one
    exact not_lt_of_ge hcontra hlt_bad
  intro n
  induction n with
  | zero =>
    have hM0 : T * ω ^ ((1 : ℕ) : O) = T * ω := by simp
    have hH0 : T * ω ^ ((1 : ℕ) : O) + (T + ((1 : ℕ) : O)) = T * (ω + 1) + 1 := by
      simp [mul_add, mul_one, add_assoc]
    have ⟨hpos, hHW, _, hLh⟩ := walls3_mul_omega_add_one_succ_pos hR hT ha hr
    have hTω_min1 : Min1 (R 1) (T * ω) := min1_mul_omega_N hR hl hTW hTpos
    have hAll : ∀ h ≤ T * (ω + 1) + 1, HardWall R h → h ∈ PosMinSet R 3 :=
      fun h hh hW => walls3_le_mul_omega_add_one_succ hR hT ha hr hh hW
    have hD0 : ∀ v : Fin 4 → O,
        (StrictMono v ∧ ∀ i j k, posDemandD 0 i j k = true → R (k.val + 1) (v i) (v j)) →
        T * (ω + 1) + 1 ≤ v ⟨3, by omega⟩ := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have hmul1 : T * (ω + 1) = T * ω + T := by rw [mul_add, mul_one]
      have hv3_le : v ⟨3, by omega⟩ ≤ T * ω + T :=
        Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one, hmul1] using hlt)
      have hv01 : v ⟨0, by omega⟩ < v ⟨1, by omega⟩ := hv.1 (by decide)
      have hv12 : v ⟨1, by omega⟩ < v ⟨2, by omega⟩ := hv.1 (by decide)
      have hv23 : v ⟨2, by omega⟩ < v ⟨3, by omega⟩ := hv.1 (by decide)
      have hR1_03 : R 1 (v ⟨0, by omega⟩) (v ⟨3, by omega⟩) :=
        hv.2 ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp [posDemandD])
      have hR3_12 : R 3 (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) :=
        hv.2 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp [posDemandD])
      by_cases hv3_lt : v ⟨3, by omega⟩ < T * ω
      · rw [mul_omega_eq_iSup hTpos] at hv3_lt
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hv3_lt
        have hv2_lt_ω : v ⟨2, by omega⟩ < T * ω := by
          exact hv23.trans (hk.trans_le ((Ordinal.isNormal_mul_right hTpos).monotone
            (Ordinal.natCast_lt_omega0 k).le))
        have hfind : ∃ j : ℕ, v ⟨2, by omega⟩ ≤ T * ((j + 1 : ℕ) : O) := by
          rw [mul_omega_eq_iSup hTpos] at hv2_lt_ω
          obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hv2_lt_ω
          exact ⟨j, hj.le.trans ((Ordinal.isNormal_mul_right hTpos).monotone (by exact_mod_cast Nat.le_succ j))⟩
        let j : ℕ := Nat.find hfind
        have hj_le : v ⟨2, by omega⟩ ≤ T * ((j + 1 : ℕ) : O) := Nat.find_spec hfind
        have hj_lt : T * (j : O) < v ⟨2, by omega⟩ := by
          by_cases hj0 : j = 0
          · rw [hj0]; simpa using (zero_le.trans_lt (hv01.trans hv12))
          · have hprev := Nat.find_min hfind (show j - 1 < j by omega)
            rw [show j - 1 + 1 = j by omega] at hprev
            exact not_le.1 hprev
        rcases hj_le.eq_or_lt with heq | hj_strict
        · exact hardWall_mul_nat hR hl hTW (j + 1) (v ⟨0, by omega⟩)
            ((hv01.trans hv12).le.trans heq.le) (v ⟨3, by omega⟩) (heq ▸ hv23) hR1_03
        · have hv1_gt : T * (j : O) < v ⟨1, by omega⟩ := by
            by_contra hle; push Not at hle
            exact wall_not_rows_N (hardWall_mul_nat hR hl hTW j) hR hl (by decide) (by decide)
              hle hj_lt hR3_12
          let u1 := v ⟨1, by omega⟩ - T * (j : O)
          let u2 := v ⟨2, by omega⟩ - T * (j : O)
          have hrec1 : T * (j : O) + u1 = v ⟨1, by omega⟩ := Ordinal.add_sub_cancel_of_le hv1_gt.le
          have hrec2 : T * (j : O) + u2 = v ⟨2, by omega⟩ := Ordinal.add_sub_cancel_of_le hj_lt.le
          have hu12 : u1 < u2 := (add_lt_add_iff_left (T * (j : O))).1 (by rwa [hrec1, hrec2])
          have hu2_lt : u2 < T := sub_lt_of_lt_add_N hj_lt.le (by
            have hsum : T * (j : O) + T = T * ((j + 1 : ℕ) : O) := by
              symm; rw [Nat.cast_succ, mul_add, mul_one]
            rwa [hsum])
          have hR3_u : R 3 u1 u2 :=
            (shift_iff_N hR hl (hardWall_mul_nat hR hl hTW j) u2 u1 hu12.le 3 (by decide) (by decide)).1
              (by rwa [hrec1, hrec2])
          exact not_le_of_gt hu2_lt (hT u1 u2 hu12 hR3_u)
      · have hv3_ge : T * ω ≤ v ⟨3, by omega⟩ := not_lt.1 hv3_lt
        have hv0_ge : T * ω ≤ v ⟨0, by omega⟩ := by
          by_contra hlt0
          exact min1_not_rows_lt_N hR hl hTω_min1 le_rfl hl (not_le.1 hlt0) hv3_ge hR1_03
        rcases hv0_ge.eq_or_lt with heq0 | hv0_gt
        · exact no_D_above_min1 0 (T * ω) hTω_min1 v hv (by simpa using hv3_le) heq0.symm
        · let u1 := v ⟨1, by omega⟩ - T * ω
          let u2 := v ⟨2, by omega⟩ - T * ω
          have hrec1 : T * ω + u1 = v ⟨1, by omega⟩ := Ordinal.add_sub_cancel_of_le (hv0_gt.trans hv01).le
          have hrec2 : T * ω + u2 = v ⟨2, by omega⟩ := Ordinal.add_sub_cancel_of_le ((hv0_gt.trans hv01).trans hv12).le
          have hu1_pos : 0 < u1 := lt_of_le_of_ne zero_le fun h0 => by
            rw [← h0, add_zero] at hrec1; exact ne_of_lt (hv0_gt.trans hv01) hrec1
          have hu12 : u1 < u2 := (add_lt_add_iff_left (T * ω)).1 (by rwa [hrec1, hrec2])
          have hu2_lt : u2 < T := sub_lt_of_lt_add_N ((hv0_gt.trans hv01).trans hv12).le (hv23.trans_le hv3_le)
          have hR3_u : R 3 u1 u2 :=
            (min1_shift_iff_N hR hl hTω_min1 u2 u1 hu1_pos hu12.le 3 (by decide) (by decide)).1
              (by rwa [hrec1, hrec2])
          exact not_le_of_gt hu2_lt (hT u1 u2 hu12 hR3_u)
    have hEq0 : T * (ω + 1) + 1 = T * ω + (T + 1) := by rw [mul_add, mul_one, add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hEq0] using hLh.1
    · rw [hM0]; exact hTω_min1
    · simpa [hH0, hEq0] using hpos
    · simpa [hH0, hEq0] using hHW
    · simpa [hEq0] using hLh
    · simpa [hH0, hEq0] using hAll
    · simpa [hH0, hEq0] using hD0
  | succ m ih =>
    obtain ⟨hreach_m, hMm_min1, hHP_m, hHW_m, hLh_m, hAll_m, hD_m⟩ := ih
    let Mm : O := T * ω ^ ((m + 1 : ℕ) : O)
    let ρm : O := T + ((m + 1 : ℕ) : O)
    let Hm : O := Mm + ρm
    let M1 : O := T * ω ^ ((m + 2 : ℕ) : O)
    let ρ1 : O := T + ((m + 2 : ℕ) : O)
    let H1 : O := M1 + ρ1
    have hMm_pos : 0 < Mm := ord_mul_pos hTpos (Ordinal.opow_pos _ Ordinal.omega0_pos)
    have hHm_pos : 0 < Hm := hMm_pos.trans_le le_self_add
    have hHm_mul : Hm * ω = M1 := Hn_mul_omega_eq_next hω_lt_T m
    have hM1_min1 : Min1 (R 1) M1 := by
      rw [← hHm_mul]; exact min1_mul_omega_N hR hl hHW_m hHm_pos
    have hreach_1 : R 1 M1 H1 := by
      have hρ_eq : ρ1 = ρm + 1 := by
        simp only [ρ1, ρm]
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.cast_succ, add_assoc]
      change R 1 M1 (M1 + ρ1)
      rw [hρ_eq]
      refine rows1_limit_of_min1_reach_N hR hl hHW_m hHm_pos hHm_mul.symm (fun K => ?_) (ρm + 1) le_rfl
      refine ⟨Hm * ((K + 1 : ℕ) : O) + Mm, ?_, ?_, ?_, ?_⟩
      · have h1 : Hm * (K : O) < Hm * ((K + 1 : ℕ) : O) :=
          (Ordinal.isNormal_mul_right hHm_pos).strictMono (by exact_mod_cast Nat.lt_succ_self K)
        exact h1.trans_le le_self_add
      · have hsum : Hm * ((K + 1 : ℕ) : O) + Mm + ρm = Hm * ((K + 2 : ℕ) : O) := by
          rw [add_assoc]
          change Hm * ((K + 1 : ℕ) : O) + Hm = Hm * ((K + 2 : ℕ) : O)
          symm; rw [show K + 2 = (K + 1) + 1 by omega, Nat.cast_succ, mul_add, mul_one]
        rw [hsum, ← hHm_mul]
        exact (Ordinal.isNormal_mul_right hHm_pos).strictMono (Ordinal.natCast_lt_omega0 (K + 2))
      · intro u hu hru
        have hHKW : Wall (R 1) (Hm * ((K + 1 : ℕ) : O)) := hardWall_mul_nat hR hl hHW_m (K + 1)
        by_cases hult : u < Hm * ((K + 1 : ℕ) : O)
        · exact wall_not_rows_N hHKW hR hl le_rfl hl hult.le (lt_add_pos_N _ hMm_pos) hru
        · rcases (not_lt.1 hult).eq_or_lt with rfl | hugt
          · exact hHKW _ le_rfl _ (lt_add_pos_N _ hMm_pos) hru
          · let d := u - Hm * ((K + 1 : ℕ) : O)
            have hrecd : Hm * ((K + 1 : ℕ) : O) + d = u := Ordinal.add_sub_cancel_of_le hugt.le
            have hd_lt : d < Mm := sub_lt_of_lt_add_N hugt.le hu
            have hru' : R 1 d Mm :=
              (shift_iff_N hR hl hHKW Mm d hd_lt.le 1 le_rfl hl).1 (by rwa [hrecd])
            exact hMm_min1 d hd_lt hru'
      · rw [add_assoc]
        exact (shift_iff_N hR hl (hardWall_mul_nat hR hl hHW_m (K + 1)) Hm Mm le_self_add 1 le_rfl hl).2
          hreach_m
    have hD_1 : ∀ v : Fin (m + 5) → O,
        (StrictMono v ∧ ∀ i j k, posDemandD (m + 1) i j k = true → R (k.val + 1) (v i) (v j)) →
        H1 ≤ v ⟨m + 4, by omega⟩ := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have hv_top_le : v ⟨m + 4, by omega⟩ ≤ M1 + (T + ((m + 1 : ℕ) : O)) := by
        have h1 : v ⟨m + 4, by omega⟩ < M1 + (T + ((m + 1 : ℕ) : O)) + 1 := by
          have heqH1 : H1 = M1 + (T + ((m + 1 : ℕ) : O)) + 1 := by
            simp only [H1, ρ1]
            rw [show m + 2 = (m + 1) + 1 by omega, Nat.cast_succ, add_assoc, add_assoc]
          rwa [← heqH1]
        exact Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using h1)
      by_cases hv_lt_M1 : v ⟨m + 4, by omega⟩ < M1
      · rw [← hHm_mul, mul_omega_eq_iSup hHm_pos] at hv_lt_M1
        obtain ⟨k₀, hk₀⟩ := Ordinal.lt_iSup_iff.1 hv_lt_M1
        have hfind : ∃ k : ℕ, v ⟨m + 4, by omega⟩ ≤ Hm * ((k + 1 : ℕ) : O) :=
          ⟨k₀, hk₀.le.trans ((Ordinal.isNormal_mul_right hHm_pos).monotone (by exact_mod_cast Nat.le_succ k₀))⟩
        let k : ℕ := Nat.find hfind
        have hk_le : v ⟨m + 4, by omega⟩ ≤ Hm * ((k + 1 : ℕ) : O) := Nat.find_spec hfind
        have hk_lt : Hm * (k : O) < v ⟨m + 4, by omega⟩ := by
          by_cases hk0 : k = 0
          · rw [hk0]; simpa using (zero_le.trans_lt (hv.1 (show (⟨0, by omega⟩ : Fin (m + 5)) < ⟨m + 4, by omega⟩ by change 0 < m + 4; omega)))
          · have hprev := Nat.find_min hfind (show k - 1 < k by omega)
            rw [show k - 1 + 1 = k by omega] at hprev
            exact not_le.1 hprev
        have hw_ex : ∃ w : Fin (m + 5) → O,
            (StrictMono w ∧ ∀ i j r, posDemandD (m + 1) i j r = true → R (r.val + 1) (w i) (w j)) ∧
            w ⟨m + 4, by omega⟩ ≤ Hm := by
          have hHKW : Wall (R 1) (Hm * (k : O)) := hardWall_mul_nat hR hl hHW_m k
          have hv0_gt : Hm * (k : O) ≤ v ⟨0, by omega⟩ := by
            by_contra hlt0
            have hR1_0top : R 1 (v ⟨0, by omega⟩) (v ⟨m + 4, by omega⟩) :=
              hv.2 ⟨0, by omega⟩ ⟨m + 4, by omega⟩ ⟨0, by omega⟩ (by simp [posDemandD])
            exact hHKW _ (not_le.1 hlt0).le _ hk_lt hR1_0top
          let w : Fin (m + 5) → O := fun i => v i - Hm * (k : O)
          have hrec : ∀ i : Fin (m + 5), Hm * (k : O) + w i = v i := fun i =>
            Ordinal.add_sub_cancel_of_le (hv0_gt.trans (hv.1.monotone (by exact Fin.zero_le i)))
          have hw_mono : StrictMono w := fun i j hij =>
            (add_lt_add_iff_left (Hm * (k : O))).1 (by rw [hrec i, hrec j]; exact hv.1 hij)
          have hw_sat : ∀ i j r, posDemandD (m + 1) i j r = true → R (r.val + 1) (w i) (w j) := by
            intro i j r hd
            have hv_r := hv.2 i j r hd
            have hij : w i ≤ w j :=
              (add_le_add_iff_left (Hm * (k : O))).1 (by rw [hrec i, hrec j]; exact rows_le_N hR (by omega) hv_r)
            exact (shift_iff_N hR hl hHKW (w j) (w i) hij (r.val + 1) (by omega) (by omega)).1
              (by rwa [hrec i, hrec j])
          have hw_top : w ⟨m + 4, by omega⟩ ≤ Hm := by
            have hsum : Hm * (k : O) + Hm = Hm * ((k + 1 : ℕ) : O) := by
              symm; rw [Nat.cast_succ, mul_add, mul_one]
            exact (add_le_add_iff_left (Hm * (k : O))).1 (by rwa [hrec, hsum])
          exact ⟨w, ⟨hw_mono, hw_sat⟩, hw_top⟩
        obtain ⟨w, hw, hw_top⟩ := hw_ex
        by_cases hw_lt_Mm : w ⟨m + 4, by omega⟩ < Mm
        · have hge_Hm := hD_m _ (restrict_D m w hw)
          have hlt_w : w ⟨m + 3, by omega⟩ < Mm := (hw.1 (by show m + 3 < m + 4; omega)).trans hw_lt_Mm
          exact not_lt_of_ge hge_Hm (hlt_w.trans_le le_self_add)
        · have hw_ge_Mm : Mm ≤ w ⟨m + 4, by omega⟩ := not_lt.1 hw_lt_Mm
          have hR1_0top : R 1 (w ⟨0, by omega⟩) (w ⟨m + 4, by omega⟩) :=
            hw.2 ⟨0, by omega⟩ ⟨m + 4, by omega⟩ ⟨0, by omega⟩ (by simp [posDemandD])
          have hw0_ge : Mm ≤ w ⟨0, by omega⟩ := by
            by_contra hlt0
            exact min1_not_rows_lt_N hR hl hMm_min1 le_rfl hl (not_le.1 hlt0) hw_ge_Mm hR1_0top
          rcases hw0_ge.eq_or_lt with heq0 | hw0_gt
          · exact no_D_above_min1 (m + 1) Mm hMm_min1 w hw hw_top heq0.symm
          · let u : Fin (m + 5) → O := fun i => w i - Mm
            have hrec : ∀ i : Fin (m + 5), Mm + u i = w i := fun i =>
              Ordinal.add_sub_cancel_of_le (hw0_gt.le.trans (hw.1.monotone (by exact Fin.zero_le i)))
            have hu_mono : StrictMono u := fun i j hij =>
              (add_lt_add_iff_left Mm).1 (by rw [hrec i, hrec j]; exact hw.1 hij)
            have hu_sat : ∀ i j r, posDemandD (m + 1) i j r = true → R (r.val + 1) (u i) (u j) := by
              intro i j r hd
              have hw_r := hw.2 i j r hd
              have hi_pos : 0 < u i := lt_of_le_of_ne zero_le fun h0 => by
                have hri := hrec i; rw [← h0, add_zero] at hri
                exact ne_of_lt (hw0_gt.trans_le (hw.1.monotone (by exact Fin.zero_le i))) hri
              have hij : u i ≤ u j :=
                (add_le_add_iff_left Mm).1 (by rw [hrec i, hrec j]; exact rows_le_N hR (by omega) hw_r)
              exact (min1_shift_iff_N hR hl hMm_min1 (u j) (u i) hi_pos hij (r.val + 1) (by omega) (by omega)).1
                (by rwa [hrec i, hrec j])
            have hge_Hm := hD_m _ (restrict_D m u ⟨hu_mono, hu_sat⟩)
            have hu_top_le : u ⟨m + 4, by omega⟩ ≤ ρm := (add_le_add_iff_left Mm).1 (by rwa [hrec])
            have hu_lt : u ⟨m + 3, by omega⟩ < u ⟨m + 4, by omega⟩ :=
              hu_mono (show (⟨m + 3, by omega⟩ : Fin (m + 5)) < ⟨m + 4, by omega⟩ by change m + 3 < m + 4; omega)
            have hρm_lt_Mm : ρm < Mm := by
              have hω_le_pow : ω ≤ ω ^ ((m + 1 : ℕ) : O) := by
                simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos
                  (show (1 : O) ≤ ((m + 1 : ℕ) : O) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
              have h1 : ρm < T * (2 : O) := by
                rw [ord_mul_two]; exact (add_lt_add_iff_left T).2 ((Ordinal.natCast_lt_omega0 (m + 1)).trans hω_lt_T)
              have h2ω : (2 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 2
              exact (h1.trans ((Ordinal.isNormal_mul_right hTpos).strictMono h2ω)).trans_le
                (mul_le_mul_right hω_le_pow T)
            have hlt_bad : u ⟨m + 3, by omega⟩ < Hm :=
              (LT.lt.trans_le hu_lt hu_top_le).trans (hρm_lt_Mm.trans_le le_self_add)
            exact not_lt_of_ge hge_Hm hlt_bad
      · have hv_ge_M1 : M1 ≤ v ⟨m + 4, by omega⟩ := not_lt.1 hv_lt_M1
        have hR1_0top : R 1 (v ⟨0, by omega⟩) (v ⟨m + 4, by omega⟩) :=
          hv.2 ⟨0, by omega⟩ ⟨m + 4, by omega⟩ ⟨0, by omega⟩ (by simp [posDemandD])
        have hv0_ge : M1 ≤ v ⟨0, by omega⟩ := by
          by_contra hlt0
          exact min1_not_rows_lt_N hR hl hM1_min1 le_rfl hl (not_le.1 hlt0) hv_ge_M1 hR1_0top
        rcases hv0_ge.eq_or_lt with heq0 | hv0_gt
        · exact no_D_above_min1 (m + 1) M1 hM1_min1 v hv hv_top_le heq0.symm
        · let u : Fin (m + 5) → O := fun i => v i - M1
          have hrec : ∀ i : Fin (m + 5), M1 + u i = v i := fun i =>
            Ordinal.add_sub_cancel_of_le (hv0_gt.le.trans (hv.1.monotone (by exact Fin.zero_le i)))
          have hu_mono : StrictMono u := fun i j hij =>
            (add_lt_add_iff_left M1).1 (by rw [hrec i, hrec j]; exact hv.1 hij)
          have hu_sat : ∀ i j r, posDemandD (m + 1) i j r = true → R (r.val + 1) (u i) (u j) := by
            intro i j r hd
            have hv_r := hv.2 i j r hd
            have hi_pos : 0 < u i := lt_of_le_of_ne zero_le fun h0 => by
              have hri := hrec i; rw [← h0, add_zero] at hri
              exact ne_of_lt (hv0_gt.trans_le (hv.1.monotone (by exact Fin.zero_le i))) hri
            have hij : u i ≤ u j :=
              (add_le_add_iff_left M1).1 (by rw [hrec i, hrec j]; exact rows_le_N hR (by omega) hv_r)
            exact (min1_shift_iff_N hR hl hM1_min1 (u j) (u i) hi_pos hij (r.val + 1) (by omega) (by omega)).1
              (by rwa [hrec i, hrec j])
          have hge_Hm := hD_m _ (restrict_D m u ⟨hu_mono, hu_sat⟩)
          have hu_top_le : u ⟨m + 4, by omega⟩ ≤ ρm := (add_le_add_iff_left M1).1 (by rwa [hrec])
          have hu_lt : u ⟨m + 3, by omega⟩ < u ⟨m + 4, by omega⟩ :=
            hu_mono (show (⟨m + 3, by omega⟩ : Fin (m + 5)) < ⟨m + 4, by omega⟩ by change m + 3 < m + 4; omega)
          have hρm_lt_Mm : ρm < Mm := by
            have hω_le_pow : ω ≤ ω ^ ((m + 1 : ℕ) : O) := by
              simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos
                (show (1 : O) ≤ ((m + 1 : ℕ) : O) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
            have h1 : ρm < T * (2 : O) := by
              rw [ord_mul_two]; exact (add_lt_add_iff_left T).2 ((Ordinal.natCast_lt_omega0 (m + 1)).trans hω_lt_T)
            have h2ω : (2 : O) < ω := by simpa using Ordinal.natCast_lt_omega0 2
            exact (h1.trans ((Ordinal.isNormal_mul_right hTpos).strictMono h2ω)).trans_le
              (mul_le_mul_right hω_le_pow T)
          have hlt_bad : u ⟨m + 3, by omega⟩ < Hm :=
            (LT.lt.trans_le hu_lt hu_top_le).trans (hρm_lt_Mm.trans_le le_self_add)
          exact not_lt_of_ge hge_Hm hlt_bad
    have hH1_pos : H1 ∈ PosMinSet R 3 := by
      let w : Fin (m + 5) → O := fun i =>
        if i.val = 0 then M1
        else if i.val = 1 then M1 + a
        else if i.val = 2 then M1 + T
        else M1 + (T + ((i.val - 2 : ℕ) : O))
      have hw_mono : StrictMono w := by
        intro i j hij
        by_cases hi0 : i.val = 0
        · simp only [w, hi0, ↓reduceIte, show j.val ≠ 0 by omega]
          by_cases hj1 : j.val = 1
          · simp [hj1]; exact ha_pos
          · by_cases hj2 : j.val = 2
            · simp [hj2]; exact hTpos
            · simp [hj1, hj2]; exact hTpos.trans_le le_self_add
        · by_cases hi1 : i.val = 1
          · simp only [w, hi1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
            by_cases hj2 : j.val = 2
            · simp [hj2]; exact ha
            · simp [hj2]; exact ha.trans_le le_self_add
          · by_cases hi2 : i.val = 2
            · simp only [w, hi2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
                show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show j.val ≠ 2 by omega]
              exact (add_lt_add_iff_left M1).2 (lt_add_pos_N T (by exact_mod_cast (by omega : 0 < j.val - 2)))
            · simp only [w, hi0, hi1, hi2, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
                show j.val ≠ 2 by omega, ↓reduceIte]
              exact (add_lt_add_iff_left M1).2 ((add_lt_add_iff_left T).2
                (by exact_mod_cast (by omega : i.val - 2 < j.val - 2)))
      have hw_top : w ⟨m + 4, by omega⟩ = H1 := by
        change (if m + 4 = 0 then M1 else if m + 4 = 1 then M1 + a else if m + 4 = 2 then M1 + T
          else M1 + (T + ((m + 4 - 2 : ℕ) : O))) = H1
        simp only [show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
          show m + 4 - 2 = m + 2 by omega, ↓reduceIte, H1, ρ1]
      refine ⟨m + 4, posDemandD (m + 1), ⟨w, ⟨hw_mono, ?_⟩, hw_top⟩, hD_1⟩
      intro i j k hd
      simp only [posDemandD, decide_eq_true_eq] at hd
      rcases hd with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨m + 4, by omega⟩ := Fin.ext hj
        have hwi : w i = M1 := by rw [hi']; simp [w]
        have hwj : w j = H1 := by rw [hj']; exact hw_top
        rw [hk, hwi, hwj]
        exact hreach_1
      · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨2, by omega⟩ := Fin.ext hj
        have hwi : w i = M1 + a := by rw [hi']; simp [w]
        have hwj : w j = M1 + T := by rw [hj']; simp [w]
        rw [hk, hwi, hwj]
        exact (min1_shift_iff_N hR hl hM1_min1 T a ha_pos ha.le 3 (by decide) (by decide)).2 hr
    have hH1_W : HardWall R H1 :=
      signedMinSet_subset_hardWall hR hl (posMinSet_subset_signedMinSet R 3 hH1_pos)
    have hH1_Lh : IsLh (R 1) M1 H1 := by
      refine ⟨hreach_1, fun y hy => ?_⟩
      by_contra hgt; push Not at hgt
      exact hH1_W M1 le_self_add y hgt hy
    have hAll_1 : ∀ h : O, h ≤ H1 → HardWall R h → h ∈ PosMinSet R 3 := by
      intro h hh hW
      rcases hh.eq_or_lt with rfl | hlt
      · exact hH1_pos
      · by_cases hle_M1 : h < M1
        · rw [← hHm_mul, mul_omega_eq_iSup hHm_pos] at hle_M1
          obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hle_M1
          have hk_le : h ≤ Hm * ((k + 1 : ℕ) : O) :=
            hk.le.trans ((Ordinal.isNormal_mul_right hHm_pos).monotone (by exact_mod_cast Nat.le_succ k))
          exact mul_nat_le Hm hHP_m hAll_m k h hk_le hW
        · exact absurd hW (no_hardWall_in_min1_reach_gap_N hreach_1 (not_lt.1 hle_M1) hlt)
    exact ⟨hreach_1, hM1_min1, hH1_pos, hH1_W, hH1_Lh, hAll_1, hD_1⟩

/-- **`WALLS3` unconditional `T * ω ^ ω` barrier (`walls3_le_mul_omega_pow_omega`):**
For the first proper row-3 target `T` in any pure `R_3` presentation, EVERY hard wall
`H ≤ T * ω ^ ω` lies in `PosMinSet R 3` (`= canonicalRange 3`). In particular,
`T * ω ^ ω` itself is not a hard wall. -/
theorem walls3_le_mul_omega_pow_omega (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H : O} (hH : H ≤ T * ω ^ ω) (hHW : HardWall R H) :
    H ∈ PosMinSet R 3 := by
  have hl : 1 ≤ 3 := by decide
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have hTpos : 0 < T := ((zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb_mul_lt_a).trans ha
  have hω_lt_T : ω < T := by
    have hcb1 : (1 : O) ≤ coreBound := Order.one_le_iff_pos.2 RnBeyondCore.coreBound_pos
    have h1 : ω ≤ coreBound * ω := by simpa [one_mul] using mul_le_mul_left hcb1 ω
    exact (h1.trans_lt hcb_mul_lt_a).trans ha
  have htower := walls3_omega_pow_tower hR hT ha hr
  rcases hH.eq_or_lt with rfl | hlt
  · exfalso
    refine not_hardWall_of_isLimitOfHardWalls hR hl ?_ hHW
    refine ⟨ord_mul_pos hTpos (Ordinal.opow_pos _ Ordinal.omega0_pos), fun α hα => ?_⟩
    rw [mul_omega_pow_omega_eq_iSup hTpos] at hα
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hα
    refine ⟨T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O)), hn.trans_le le_self_add, ?_,
      (htower n).2.2.2.1⟩
    have hpos : 0 < T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O)) :=
      (ord_mul_pos hTpos (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le le_self_add
    have h1 : T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O)) < T * ω ^ ((n + 2 : ℕ) : O) := by
      rw [← Hn_mul_omega_eq_next hω_lt_T n]
      have h1ω : (1 : O) < ω := by simp
      simpa [mul_one] using (Ordinal.isNormal_mul_right hpos).strictMono h1ω
    exact h1.trans_le ((mul_omega_pow_omega_eq_iSup hTpos).symm ▸
      le_ciSup Ordinal.bddAbove_of_small (n + 1))
  · rw [mul_omega_pow_omega_eq_iSup hTpos] at hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hlt
    exact (htower n).2.2.2.2.2.1 H (hn.le.trans le_self_add) hHW

/-- Any least counterexample `H₀` to `HardWallConverseN 3` satisfies
`T * ω ^ ω ≤ root (R 1) H₀ < H₀`. -/
theorem walls3_counterexample_root_ge_mul_omega_pow_omega (hR : presents (· ≤ 3) false R)
    {T a : O} (hT : RowTargetsAbove R 3 T) (ha : a < T) (hr : R 3 a T)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀) :
    T * ω ^ ω ≤ root (R 1) H₀ ∧ root (R 1) H₀ < H₀ := by
  have hl : 1 ≤ 3 := by decide
  have hcb_mul_lt_a : coreBound * ω < a := coreBound_mul_omega_lt_third_source hR ha hr
  have hTpos : 0 < T := ((zero_le : (0 : O) ≤ coreBound * ω).trans_lt hcb_mul_lt_a).trans ha
  have htower := walls3_omega_pow_tower hR hT ha hr
  rw [leastNonPosWall_root_eq_sup hR hl hmin]
  refine ⟨?_, leastNonPosWall_sup_lt hR hl hmin⟩
  rw [mul_omega_pow_omega_eq_iSup hTpos]
  refine ciSup_le fun n => ?_
  have hHnW : HardWall R (T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O))) := (htower n).2.2.2.1
  have hHn_lt : T * ω ^ ((n + 1 : ℕ) : O) + (T + ((n + 1 : ℕ) : O)) < H₀ := by
    by_contra hge; push Not at hge
    exact hmin.2.1 ((htower n).2.2.2.2.2.1 H₀ hge hmin.1)
  have hA_bdd : BddAbove { H : O | HardWall R H ∧ H < H₀ } := ⟨H₀, fun _ h => h.2.le⟩
  exact le_self_add.trans (le_csSup hA_bdd ⟨hHnW, hHn_lt⟩)

end MulOmegaPowOmega

/-! ### 7. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def c1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def c2 : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def c3 : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def cW : NONote := ⟨ONote.oadd c1.val 1 ONote.zero, by decide⟩
private def cW_1 : NONote := ⟨ONote.oadd c1.val 1 c1.val, by decide⟩
private def cW2 : NONote := ⟨ONote.oadd c2.val 1 ONote.zero, by decide⟩
private def cW2_2 : NONote := ⟨ONote.oadd c2.val 1 c2.val, by decide⟩
private def cW3 : NONote := ⟨ONote.oadd c3.val 1 ONote.zero, by decide⟩
private def cW3_3 : NONote := ⟨ONote.oadd c3.val 1 c3.val, by decide⟩
private def cWW : NONote := ⟨ONote.oadd cW.val 1 ONote.zero, by decide⟩
private def cWW_W1 : NONote := ⟨ONote.oadd cW.val 1 cW_1.val, by decide⟩

theorem r1calc_omega_endpoint : endpoint cW.val = cW_1.val := by decide
theorem r1calc_omega_sq_endpoint : endpoint cW2.val = cW2_2.val := by decide
theorem r1calc_omega_cube_endpoint : endpoint cW3.val = cW3_3.val := by decide
theorem r1calc_omega_pow_omega_endpoint : endpoint cWW.val = cWW_W1.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.rows1_limit_of_min1_reach_N
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.no_hardWall_in_min1_reach_gap_N
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.Hn_mul_omega_eq_next
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.mul_omega_pow_omega_eq_iSup
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.walls3_omega_pow_tower
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.walls3_le_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.walls3_counterexample_root_ge_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.r1calc_omega_endpoint
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.r1calc_omega_sq_endpoint
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.r1calc_omega_cube_endpoint
#print axioms LogicUnity.CrossRepo.Walls3MulOmegaPowOmega.r1calc_omega_pow_omega_endpoint
