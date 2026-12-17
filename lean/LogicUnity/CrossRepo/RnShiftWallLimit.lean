import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq
import R1Calculator

/-!
# Public `CofinalShiftWall` Limit Engine, Pure-`R₂` Boundary Laws at `coreBound * ω ^ (ω ^ 2)`,
# and Pure-`R₃` Transfer (Components 3 & 8, II-7)

Generalizes the private `WallLimit` engine of `RnBeyondCoreOmegaPowOmegaSq` into a public,
reusable `CofinalShiftWall rows L` API in pure `R₂` (`presents (· ≤ 2) false rows`):

1. **Public `CofinalShiftWall rows L` API:**
   - `CofinalShiftWall.of_mul_omega`: from any `ShiftWall rows X` with `coreBound ≤ X`,
     we get `CofinalShiftWall rows (X * ω)`.
   - `CofinalShiftWall.of_iSup`: from any sequence `W : ℕ → Ord` of `ShiftWall`s with
     `coreBound ≤ W 0` and cofinal `W n + coreBound ≤ ⨆ m, W m`, we get
     `CofinalShiftWall rows (⨆ m, W m)`.
   - `CofinalShiftWall.coreBound_le`, `CofinalShiftWall.isSuccLimit`.
   - `CofinalShiftWall.rowOne_const_above`: for every `x < L`, `rows 1 x ·` is constant on `[L, ∞)`.
   - `CofinalShiftWall.no_rowTwo_crossing`: for every `x < L` and `y ≥ L`, `¬ rows 2 x y`.
   - `CofinalShiftWall.no_rowTwo_pred`: for every `x < L`, `¬ rows 2 x L`.
   - `CofinalShiftWall.rowOne_all`: **full `<₁`-reach** `∀ y ≥ L, rows 1 L y`, proved directly
     via `RnWilken313.agree`, `R1_iff_finiteReflection`, `ShiftWall.shift`, and `finset_copy_in_core`.
2. **Unconditional instantiation at `Lω2 := coreBound * ω ^ (ω ^ 2)`:**
   - `cofinalShiftWall_Lω2 : CofinalShiftWall S2 Lω2`
   - `Lω2_isSuccLimit`, `Lω2_coreBound_le`, `Lω2_rowOne_all`, `Lω2_no_rowTwo_crossing`,
     `Lω2_no_rowTwo_pred`, `Lω2_rowOne_const_above`
3. **Unconditional transfer to every pure `R₃` presentation (`presents (· ≤ 3) false R`):**
   - `R3_Lω2_rowOne_succ`: `R 1 Lω2 (Order.succ Lω2)`
   - `R3_Lω2_no_rowTwo_pred`: `∀ x < Lω2, ¬ R 2 x Lω2`
   - `R3_Lω2_no_rowTwo_succ_pred`: `∀ x < Lω2, ¬ R 2 x (Order.succ Lω2)`
   - `R3_Lω2_rowOne_succ_iff`: `∀ x < Lω2, (R 1 x Lω2 ↔ R 1 x (Order.succ Lω2))`
4. **`R1Calculator` checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnShiftWallLimit

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection PreservesPattern)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq
  (L2 T2 T2_shiftWall T2_lt_omega_pow_omega_sq exists_T2_gt_of_lt_omega_pow_omega_sq
   coreBound_le_T2 agreement_through_coreBound_mul_omega_pow_omega_sq)
open scoped Ordinal

private abbrev O := Ordinal.{0}

private lemma one_lt_coreBound : (1 : O) < coreBound := by
  simpa using RnBeyondCore.hardWall_lt_coreBound S2_presents
    (RnBeyondCore.hardWall_add_one S2_presents (RnSerialCalibration.hardWall_zero S2_presents))

private lemma preservesPattern_of_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {F : Finset O} {f : O → O}
    (h : ∀ a ∈ F, ∀ b ∈ F, a < b →
      f a < f b ∧ (rows 1 (f a) (f b) ↔ rows 1 a b) ∧ (rows 2 (f a) (f b) ↔ rows 2 a b)) :
    PreservesPattern F f := by
  have hlt : ∀ a ∈ F, ∀ b ∈ F, f a < f b ↔ a < b := fun a ha b hb =>
    ⟨fun hfab => by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hab
      · exact absurd hfab (lt_irrefl _)
      · exact absurd ((h b hb a ha hba).1.trans hfab) (lt_irrefl _),
     fun hab => (h a ha b hb hab).1⟩
  refine ⟨?_, hlt, ?_, ?_⟩
  · intro a ha b hb
    constructor
    · intro hfab
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd hfab (h a ha b hb hab).1.ne
      · rfl
      · exact absurd hfab.symm (h b hb a ha hba).1.ne
    · rintro rfl; rfl
  · intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [← (RnWilken313.agree hR).1]; exact (h a ha b hb hab).2.1
    · exact iff_of_true
        (by rw [← (RnWilken313.agree hR).1]; exact rows_refl hR one_pos (by decide) _)
        (by rw [← (RnWilken313.agree hR).1]; exact rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun r => by
          rw [← (RnWilken313.agree hR).1] at r
          exact not_le_of_gt (h b hb a ha hba).1 (rows_le hR (by decide) r))
        (fun r => by
          rw [← (RnWilken313.agree hR).1] at r
          exact not_le_of_gt hba (rows_le hR (by decide) r))
  · intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [← (RnWilken313.agree hR).2]; exact (h a ha b hb hab).2.2
    · exact iff_of_true
        (by rw [← (RnWilken313.agree hR).2]; exact rows_refl hR two_pos le_rfl _)
        (by rw [← (RnWilken313.agree hR).2]; exact rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun r => by
          rw [← (RnWilken313.agree hR).2] at r
          exact not_le_of_gt (h b hb a ha hba).1 (rows_le hR le_rfl r))
        (fun r => by
          rw [← (RnWilken313.agree hR).2] at r
          exact not_le_of_gt hba (rows_le hR le_rfl r))

/-! ### 1. Public `CofinalShiftWall` API -/

/-- `L` is a positive ordinal below which `ShiftWall`s `W` with `coreBound ≤ W` and
`W + coreBound ≤ L` occur cofinally. -/
structure CofinalShiftWall (rows : Rows) (L : O) : Prop where
  pos : 0 < L
  cofinal : ∀ x < L, ∃ W, x < W ∧ W + coreBound ≤ L ∧ ShiftWall rows W ∧ coreBound ≤ W

theorem CofinalShiftWall.coreBound_le {rows : Rows} {L : O} (hL : CofinalShiftWall rows L) :
    coreBound ≤ L := by
  obtain ⟨W, _, hWL, _, hWc⟩ := hL.cofinal 0 hL.pos
  exact hWc.trans (le_self_add.trans hWL)

theorem CofinalShiftWall.lt_of_cofinal {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x : O} (hx : x < L) : ∃ W, x < W ∧ W < L ∧ ShiftWall rows W ∧ coreBound ≤ W := by
  obtain ⟨W, hxW, hWL, hWs, hWc⟩ := hL.cofinal x hx
  have hlt : W < W + coreBound := by
    simpa using (add_lt_add_iff_left W).2 coreBound_pos
  exact ⟨W, hxW, hlt.trans_le hWL, hWs, hWc⟩

theorem CofinalShiftWall.isSuccLimit {rows : Rows} {L : O} (hL : CofinalShiftWall rows L) :
    Order.IsSuccLimit L := by
  refine ⟨fun hmin => absurd hL.pos (not_lt_of_ge (hmin (zero_le : 0 ≤ L))), ?_⟩
  intro x hx
  obtain ⟨W, hxW, hWL, _, _⟩ := hL.lt_of_cofinal hx.lt
  exact hx.2 hxW hWL

/-- Every `x < L` has constant `rows 1 x ·` on `[L, ∞)`. -/
theorem CofinalShiftWall.rowOne_const_above {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x p q : O} (hx : x < L) (hp : L ≤ p) (hq : L ≤ q) :
    rows 1 x p ↔ rows 1 x q := by
  obtain ⟨W, hxW, hWL, hWs, _⟩ := hL.lt_of_cofinal hx
  exact (hWs x hxW.le).1 p q (hWL.trans_le hp) (hWL.trans_le hq)

/-- No `<₂`-edge crosses from below `L` to `L` or above. -/
theorem CofinalShiftWall.no_rowTwo_crossing {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x y : O} (hx : x < L) (hy : L ≤ y) : ¬ rows 2 x y := by
  obtain ⟨W, hxW, hWL, hWs, _⟩ := hL.lt_of_cofinal hx
  exact (hWs x hxW.le).2 y (hWL.trans_le hy)

/-- `L` has no proper `<₂`-predecessor. -/
theorem CofinalShiftWall.no_rowTwo_pred {rows : Rows} {L : O} (hL : CofinalShiftWall rows L)
    {x : O} (hx : x < L) : ¬ rows 2 x L :=
  hL.no_rowTwo_crossing hx le_rfl

/-- Constructor for `X * ω` from any `ShiftWall rows X` with `coreBound ≤ X`. -/
theorem CofinalShiftWall.of_mul_omega (hR : presents (· ≤ 2) false rows) {X : O}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) : CofinalShiftWall rows (X * ω) := by
  have hXpos : 0 < X := coreBound_pos.trans_le hXc
  have hpos : 0 < X * ω := mul_pos hXpos Ordinal.omega0_pos
  refine ⟨hpos, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := RnBeyondCoreOmegaPowOmega.exists_mul_nat_lt_of_lt_mul_omega hx
  let m := n + 1
  refine ⟨X * (m : O), ?_, ?_, ?_, ?_⟩
  · exact hn.trans_le (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ n)) X)
  · calc X * (m : O) + coreBound
        ≤ X * (m : O) + X := add_le_add_right hXc _
      _ = X * ((m + 1 : ℕ) : O) := by
          dsimp only [m]
          simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ ≤ X * ω := mul_le_mul_right (Ordinal.natCast_lt_omega0 (m + 1)).le X
  · clear hn hpos
    induction m with
    | zero => simpa using (RnBeyondCoreOmegaPowOmega.shiftWall_zero hR)
    | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact ih.add hR hX
  · calc coreBound ≤ X := hXc
      _ = X * 1 := (mul_one X).symm
      _ ≤ X * (m : O) := mul_le_mul_right (by exact_mod_cast (Nat.succ_pos n)) X

/-- Full `<₁`-reach at any `CofinalShiftWall`: `∀ y ≥ L, rows 1 L y`. -/
theorem CofinalShiftWall.rowOne_all (hR : presents (· ≤ 2) false rows) {L : O}
    (hL : CofinalShiftWall rows L) {y : O} (hy : L ≤ y) : rows 1 L y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < L)
  let Fhi := F.filter (fun x => L ≤ x)
  obtain ⟨W, hFlowW, hWL, hW, hWc⟩ :
      ∃ W, (∀ x ∈ Flow, x < W) ∧ W + coreBound ≤ L ∧ ShiftWall rows W ∧ coreBound ≤ W := by
    by_cases hne : Flow.Nonempty
    · let m := Flow.max' hne
      have hmL : m < L := (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
      obtain ⟨W, hmW, hWL, hWs, hWc⟩ := hL.cofinal m hmL
      exact ⟨W, fun x hx => (Finset.le_max' Flow x hx).trans_lt hmW, hWL, hWs, hWc⟩
    · obtain ⟨W, _, hWL, hWs, hWc⟩ := hL.cofinal 0 hL.pos
      exact ⟨W, fun x hx => absurd ⟨x, hx⟩ hne, hWL, hWs, hWc⟩
  have hWlt : W < L := (lt_of_lt_of_le (by simpa using (add_lt_add_iff_left W).2 coreBound_pos) hWL)
  obtain ⟨g, hg_lt, hg_match⟩ := RnBeyondCore.finset_copy_in_core hR Fhi
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  have h1_mem : (1 : O) ∈ RnUnmarkedCore313.unmarkedMaxima := by
    rw [← RnKappaIndex.canonicalRange_two_eq]
    exact (RnKappaIndex.mem_canonicalRange_iff hR).2 ⟨one_lt_coreBound, h1_wall⟩
  let f : O → O := fun x => if x < L then x else W + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < L
    · simp only [f, if_pos hxl]; exact hxl
    · simp only [f, if_neg hxl]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxl⟩
      have h1g : 1 + g x < coreBound :=
        RnUnmarkedCore313.add_lt_coreBound_of_hardWall h1_mem (hg_lt x hxhi)
      exact ((add_lt_add_iff_left W).2 h1g).trans_le hWL
  · intro x _ hxl; simp only [f, if_pos hxl]
  · apply preservesPattern_of_lt hR
    intro a ha b hb hab
    by_cases hal : a < L <;> by_cases hbl : b < L
    · simp only [f, if_pos hal, if_pos hbl]; exact ⟨hab, trivial, trivial⟩
    · simp only [f, if_pos hal, if_neg hbl]
      have haW : a < W := hFlowW a (Finset.mem_filter.2 ⟨ha, hal⟩)
      have h1g_pos : (0 : O) < 1 + g b := zero_lt_one.trans_le le_self_add
      have hfb_gt : W < W + (1 + g b) := lt_add_of_pos_right W h1g_pos
      have hb_gt : W < b := hWlt.trans_le (not_lt.1 hbl)
      exact ⟨haW.trans hfb_gt, (hW a haW.le).1 _ _ hfb_gt hb_gt,
        iff_of_false ((hW a haW.le).2 _ hfb_gt) ((hW a haW.le).2 _ hb_gt)⟩
    · exact absurd (hab.trans hbl) hal
    · simp only [f, if_neg hal, if_neg hbl]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hal⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbl⟩
      have hm := hg_match a hahi b hbhi hab
      have h1a_pos : (0 : O) < 1 + g a := zero_lt_one.trans_le le_self_add
      have h1ab : 1 + g a < 1 + g b := (add_lt_add_iff_left 1).2 hm.1
      refine ⟨(add_lt_add_iff_left W).2 h1ab, ?_, ?_⟩
      · rw [(hW.shift hR h1a_pos h1ab.le).1,
          RnSerialCalibration.shift_row hR h1_wall (Or.inl rfl) hm.1.le]
        exact hm.2.1
      · rw [(hW.shift hR h1a_pos h1ab.le).2,
          RnSerialCalibration.shift_row hR h1_wall (Or.inr rfl) hm.1.le]
        exact hm.2.2

/-- Constructor for `⨆ m, W m` from a sequence of `ShiftWall`s with `W n + coreBound ≤ ⨆ m, W m`. -/
theorem CofinalShiftWall.of_iSup {W : ℕ → O} {L : O}
    (hL0 : 0 < L)
    (hcof : ∀ x < L, ∃ n, x < W n)
    (hgap : ∀ n, W n + coreBound ≤ L)
    (hwall : ∀ n, ShiftWall rows (W n))
    (hcb : ∀ n, coreBound ≤ W n) : CofinalShiftWall rows L :=
  ⟨hL0, fun x hx => by
    obtain ⟨n, hn⟩ := hcof x hx
    exact ⟨W n, hn, hgap n, hwall n, hcb n⟩⟩

/-! ### 2. Unconditional Instantiation at `Lω2 := coreBound * ω ^ (ω ^ 2)` -/

/-- `Lω2 := coreBound * ω ^ (ω ^ 2)`. -/
noncomputable def Lω2 : O := coreBound * ω ^ (ω ^ (2 : O))

private lemma T2_add_coreBound_lt_Lω2 (k n : ℕ) :
    T2 k n + coreBound < Lω2 := by
  have hcb_le : coreBound ≤ T2 k n := coreBound_le_T2 k n
  have hTpos : 0 < T2 k n := coreBound_pos.trans_le hcb_le
  have hlt1 : T2 k n + coreBound ≤ T2 k n * 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    exact add_le_add_right hcb_le _
  have hlt2 : T2 k n * 2 < T2 k n * ω :=
    (mul_lt_mul_iff_right₀ hTpos).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
  have heq : T2 k n * ω = L2 k (n + 1) :=
    RnBeyondCoreOmegaPowOmegaSq.T2_mul_omega_eq_L2_succ k n
  have hlt3 : L2 k (n + 1) < Lω2 :=
    (RnBeyondCoreOmegaPowOmegaSq.L2_lt_T2 k (n + 1)).trans (T2_lt_omega_pow_omega_sq k (n + 1))
  exact hlt1.trans_lt ((hlt2.trans_eq heq).trans hlt3)

/-- **`Lω2 := coreBound * ω ^ (ω ^ 2)` is unconditionally a `CofinalShiftWall` in pure `R₂`.** -/
theorem cofinalShiftWall_Lω2 : CofinalShiftWall S2 Lω2 :=
  CofinalShiftWall.of_iSup
    (mul_pos coreBound_pos (Ordinal.opow_pos _ Ordinal.omega0_pos))
    (fun _ hx => exists_T2_gt_of_lt_omega_pow_omega_sq hx)
    (fun k => (T2_add_coreBound_lt_Lω2 k 0).le)
    (fun k => T2_shiftWall S2_presents k 0)
    (fun k => coreBound_le_T2 k 0)

theorem Lω2_isSuccLimit : Order.IsSuccLimit Lω2 :=
  cofinalShiftWall_Lω2.isSuccLimit

theorem Lω2_coreBound_le : coreBound ≤ Lω2 :=
  cofinalShiftWall_Lω2.coreBound_le

theorem Lω2_rowOne_all {y : O} (hy : Lω2 ≤ y) : S2 1 Lω2 y :=
  cofinalShiftWall_Lω2.rowOne_all S2_presents hy

theorem Lω2_no_rowTwo_crossing {x y : O} (hx : x < Lω2) (hy : Lω2 ≤ y) : ¬ S2 2 x y :=
  cofinalShiftWall_Lω2.no_rowTwo_crossing hx hy

theorem Lω2_no_rowTwo_pred {x : O} (hx : x < Lω2) : ¬ S2 2 x Lω2 :=
  cofinalShiftWall_Lω2.no_rowTwo_pred hx

theorem Lω2_rowOne_const_above {x p q : O} (hx : x < Lω2) (hp : Lω2 ≤ p) (hq : Lω2 ≤ q) :
    S2 1 x p ↔ S2 1 x q :=
  cofinalShiftWall_Lω2.rowOne_const_above hx hp hq

/-! ### 3. Unconditional Pure-`R₃` Transfer at `Lω2` -/

/-- In every pure `R₃` presentation `R`, `R 1 Lω2 (Order.succ Lω2)`. -/
theorem R3_Lω2_rowOne_succ {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 1 Lω2 (Order.succ Lω2) :=
  (agreement_through_coreBound_mul_omega_pow_omega_sq hR (Order.succ Lω2) le_rfl 1
    (by decide) Lω2).2 (Lω2_rowOne_all (Order.lt_succ Lω2).le)

/-- In every pure `R₃` presentation `R`, `Lω2` has no proper `<₂`-predecessor. -/
theorem R3_Lω2_no_rowTwo_pred {R : Rows} (hR : presents (· ≤ 3) false R)
    {x : O} (hx : x < Lω2) : ¬ R 2 x Lω2 := fun h =>
  Lω2_no_rowTwo_pred hx
    ((agreement_through_coreBound_mul_omega_pow_omega_sq hR Lω2 (Order.lt_succ Lω2).le 2
      le_rfl x).1 h)

/-- In every pure `R₃` presentation `R`, `Order.succ Lω2` has no `<₂`-predecessor below `Lω2`. -/
theorem R3_Lω2_no_rowTwo_succ_pred {R : Rows} (hR : presents (· ≤ 3) false R)
    {x : O} (hx : x < Lω2) : ¬ R 2 x (Order.succ Lω2) := fun h =>
  Lω2_no_rowTwo_crossing hx (Order.lt_succ Lω2).le
    ((agreement_through_coreBound_mul_omega_pow_omega_sq hR (Order.succ Lω2) le_rfl 2
      le_rfl x).1 h)

/-- In every pure `R₃` presentation `R`, for every `x < Lω2`,
`R 1 x Lω2 ↔ R 1 x (Order.succ Lω2)`. -/
theorem R3_Lω2_rowOne_succ_iff {R : Rows} (hR : presents (· ≤ 3) false R)
    {x : O} (hx : x < Lω2) : R 1 x Lω2 ↔ R 1 x (Order.succ Lω2) := by
  have h1 := agreement_through_coreBound_mul_omega_pow_omega_sq hR Lω2 (Order.lt_succ Lω2).le 1
    (by decide) x
  have h2 := agreement_through_coreBound_mul_omega_pow_omega_sq hR (Order.succ Lω2) le_rfl 1
    (by decide) x
  exact h1.trans ((Lω2_rowOne_const_above hx le_rfl (Order.lt_succ Lω2).le).trans h2.symm)

/-! ### 4. `R1Calculator` Corroboration Below `ε₀` (`by decide`) -/

private def oOne : ONote := .oadd 0 1 0
private def oTwo : ONote := .oadd 0 2 0
private def oOmega : ONote := .oadd oOne 1 0
private def oOmegaSq : ONote := .oadd oTwo 1 0

/-- Kernel-checked `R1Calculator` row-1 shadows below `ε₀`:
- `endpoint ω = ω + ω`
- `endpoint ω² = ω² + ω²`
- `intervalCheck ω (ω + ω) = true`
- `intervalCheck ω (ω + ω + ω) = false`
- `intervalCheck ω² (ω² + ω²) = true` -/
theorem r1check_shiftwall_shadows :
    R1Calculator.endpoint oOmega = .oadd oOne 1 oOne ∧
    R1Calculator.endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false ∧
    R1Calculator.intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true := by
  decide

end LogicUnity.CrossRepo.RnShiftWallLimit

#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.coreBound_le
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.isSuccLimit
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.rowOne_const_above
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.no_rowTwo_crossing
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.no_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.of_mul_omega
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.of_iSup
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.CofinalShiftWall.rowOne_all
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.cofinalShiftWall_Lω2
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_isSuccLimit
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_coreBound_le
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_rowOne_all
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_no_rowTwo_crossing
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_no_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.Lω2_rowOne_const_above
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.R3_Lω2_rowOne_succ
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.R3_Lω2_no_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.R3_Lω2_no_rowTwo_succ_pred
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.R3_Lω2_rowOne_succ_iff
#print axioms LogicUnity.CrossRepo.RnShiftWallLimit.r1check_shiftwall_shadows
