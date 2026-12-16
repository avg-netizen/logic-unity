import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnSharedExactShift
import LogicUnity.CrossRepo.RnCodedMinima

/-!
# RnBeyondCoreOmegaPowOmega: All-Finite-Power Beyond-Core `<₂`-Forks and Pure-`R₃` Bound Past `coreBound · ω^ω`

Establishes by uniform induction on `n : ℕ` the exact pure-`R₂` (`presents (· ≤ 2) false rows`)
structure of all finite-power levels `L n := coreBound * ω ^ n` and
`T n := coreBound * (ω ^ n + n)` (with `T 0 := coreBound`, `L 0 := coreBound`, where
`coreBound = υ₁ = 1^∞` in Wilken 2020/2021), and transfers the result to pure `R₃` (Lineages II-7):

1. **Global `ShiftWall` theory:**
   * `ShiftWall rows X`: for all `u ≤ X`, `rows 1 u ·` is constant on `(X, ∞)` and
     `¬ rows 2 u z` for all `z > X`.
   * `ShiftWall.shift`: global shift isomorphism `rows r (X + a) (X + b) ↔ rows r a b`
     for all `0 < a ≤ b` and `r ∈ {1, 2}`.
   * Closure under ordinal addition (`ShiftWall.add`) and finite multiples (`ShiftWall.mul_nat`).
   * Limit reach `ShiftWall.mul_omega_rowOne_all`: `coreBound ≤ X → ∀ y ≥ X * ω, rows 1 (X * ω) y`.
   * Uniform `noShort` via `RnSignedCovering313.cofinal` (`ShiftWall.noShort_above`).

2. **All-finite-power beyond-core `<₂`-forks (unconditional in pure `R₂`):**
   * `T_shiftWall`: `ShiftWall rows (T n)` and `T_shift` for every `n : ℕ`.
   * `L_rowOne_all`: `∀ y ≥ coreBound * ω ^ n, rows 1 (coreBound * ω ^ n) y` for every `n : ℕ`.
   * `L_rowTwo_targets_iff`: for every `n : ℕ` and `y > coreBound * ω ^ n`,
     `rows 2 (coreBound * ω ^ n) y ↔ ∃ i : Fin n, y = coreBound * (ω ^ n + (i.val + 1))`.
     In particular, `coreBound * ω ^ n` has **exact** proper `<₂`-targets
     `coreBound * (ω ^ n + 1), …, coreBound * (ω ^ n + n)` (an exact `n`-branch `<₂`-fork).
   * `L_target_unique_pred`: each `coreBound * (ω ^ n + i)` (`1 ≤ i ≤ n`) has
     `coreBound * ω ^ n` as its unique proper `<₂`-predecessor and no proper `<₁`-successor.

3. **Limit at `coreBound * ω ^ ω` and Pure-`R₃` transfer (Lineages II-7):**
   * `no_rowTwo_pred_coreBound_mul_omega_pow_omega`: `coreBound * ω ^ ω` has no proper
     `<₂`-predecessors.
   * `coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo`: every `y > 0` with cofinal
     `<₂`-predecessors in canonical `S2` satisfies `coreBound * ω ^ ω < y`.
   * `coreBound_mul_omega_pow_omega_lt_third_source`: in every `presents (· ≤ 3) false R`,
     every proper `<₃`-source `a` satisfies `coreBound * ω ^ ω < a`.
   * `agreement_through_coreBound_mul_omega_pow_omega`: agreement of rows 0, 1 and 2 at every
     target `≤ Order.succ (coreBound * ω ^ ω)`.
   * `fork_pairs_in_R3`: all beyond-core `n`-branch `<₂`-forks
     `R 2 (coreBound * ω ^ n) (coreBound * (ω ^ n + i))` (`1 ≤ i ≤ n`) hold in pure `R₃`.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection R2_of_finiteExtensionReflection
  PreservesPattern)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_min1 coreBound_lt_of_cofinal_rowTwo)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_congr rows1_trans mem_canonicalRange_iff
  canonicalRange_two_eq)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  hardWall_zero shift_row not_rows1_succ)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound
  add_lt_coreBound_of_hardWall)
open LogicUnity.CrossRepo.RnNu (Match preserve two_between put)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall IsoBelow)
open LogicUnity.CrossRepo.RnSharedExact (ConstAbove iso_of_zeroC)
open scoped Ordinal

variable {rows : Rows}

/-! ### 0. Base facts -/

private theorem lt_add_pos (a : Ord) {b : Ord} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb

private theorem sub_lt_of_lt_add' {a b c : Ord} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  rwa [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le hab]

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of rows2_trans
  hardWall_add_one finset_copy_in_core coreBound_rowOne_all not_rowTwo_from_coreBound)

private theorem one_lt_coreBound : (1 : Ord) < coreBound := by
  simpa using RnBeyondCore.hardWall_lt_coreBound S2_presents
    (hardWall_add_one S2_presents (hardWall_zero S2_presents))

/-! ### 1. Global `ShiftWall` theory -/

/-- A **global shift wall** `X` in pure `R₂`: for every `u ≤ X`, `rows 1 u ·` is constant on
`(X, ∞)` and no `<₂`-edge crosses from `u ≤ X` to any `z > X`. -/
def ShiftWall (rows : Rows) (X : Ord) : Prop :=
  ∀ u ≤ X, (∀ p q, X < p → X < q → (rows 1 u p ↔ rows 1 u q)) ∧
    (∀ z, X < z → ¬ rows 2 u z)

theorem ShiftWall.constAbove {X : Ord} (hX : ShiftWall rows X) (d : Ord) :
    ConstAbove rows (X + 1) d := by
  intro u hu p q hp _ hq _
  have hu' : u ≤ X := Order.lt_add_one_iff.1 hu
  have hp' : X < p := Order.add_one_le_iff.1 hp
  have hq' : X < q := Order.add_one_le_iff.1 hq
  have h := hX u hu'
  exact ⟨h.1 p q hp' hq', iff_of_false (h.2 p hp') (h.2 q hq')⟩

/-- **Local interval shift from constancy on `(B, B + b]`:** if every `u ≤ B` has constant
`rows 1` and `rows 2` on `(B, B + b]`, then `rows r (B + a) (B + b) ↔ rows r a b` for all
`0 < a ≤ b`. -/
theorem shift_of_const_on (hR : presents (· ≤ 2) false rows) {B a b : Ord}
    (ha : 0 < a) (hab : a ≤ b)
    (hC : ∀ u ≤ B, ∀ p q, B < p → p ≤ B + b → B < q → q ≤ B + b →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    (rows 1 (B + a) (B + b) ↔ rows 1 a b) ∧ (rows 2 (B + a) (B + b) ↔ rows 2 a b) := by
  have a1 : (1 : Ord) ≤ a := Order.one_le_iff_pos.2 ha
  have b1 : (1 : Ord) ≤ b := a1.trans hab
  have ea : 1 + (a - 1) = a := Ordinal.add_sub_cancel_of_le a1
  have eb : 1 + (b - 1) = b := Ordinal.add_sub_cancel_of_le b1
  have hO : OpenWall rows 1 := fun u hu z hz =>
    hardWall_zero hR u (Order.lt_one_iff.1 hu).le z (zero_lt_one.trans_le hz)
  have hCA : ConstAbove rows (B + 1) (b - 1 + 1) := by
    intro u hu p q hp hp' hq hq'
    have hu' : u ≤ B := Order.lt_add_one_iff.1 hu
    have hp1 : B < p := Order.add_one_le_iff.1 hp
    have hq1 : B < q := Order.add_one_le_iff.1 hq
    have htop : (B + 1) + (b - 1 + 1) = (B + b) + 1 := by
      rw [← add_assoc, add_assoc B 1 (b - 1), eb]
    rw [htop] at hp' hq'
    exact hC u hu' p q hp1 (Order.lt_add_one_iff.1 hp') hq1 (Order.lt_add_one_iff.1 hq')
  have hI : IsoBelow rows (B + 1) 1 (b - 1 + 1 + 1) := by
    apply iso_of_zeroC hR hCA (RnSharedExact.OpenWall.constAbove hR hO (b - 1 + 1))
    intro c _ _
    rcases eq_zero_or_pos c with rfl | hc
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have n1 := not_rows1_succ hR (lt_add_pos (B + 1) hc)
      have n2 : ¬ rows 1 1 (1 + c) := by
        simpa using not_rows1_succ hR (lt_add_pos ((0 : Ord) + 1) hc)
      exact ⟨iff_of_false n1 n2,
        iff_of_false (fun r => n1 (rows2_rows1 hR r)) (fun r => n2 (rows2_rows1 hR r))⟩
  have hle : a - 1 ≤ b - 1 := by
    rw [← add_le_add_iff_left (1 : Ord), ea, eb]; exact hab
  have hh := hI (a - 1) (b - 1) hle ((lt_add_one _).trans (lt_add_one _))
  rwa [add_assoc, add_assoc, ea, eb] at hh

/-- **Global shift isomorphism for any `ShiftWall`:** for all `0 < a ≤ b` in `Ord`,
`rows r (X + a) (X + b) ↔ rows r a b` (`r = 1, 2`). -/
theorem ShiftWall.shift (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : ShiftWall rows X)
    {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (X + a) (X + b) ↔ rows 1 a b) ∧ (rows 2 (X + a) (X + b) ↔ rows 2 a b) :=
  shift_of_const_on hR ha hab fun u hu p q hp _ hq _ =>
    ⟨(hX u hu).1 p q hp hq, iff_of_false ((hX u hu).2 p hp) ((hX u hu).2 q hq)⟩

theorem shiftWall_zero (hR : presents (· ≤ 2) false rows) : ShiftWall rows 0 := by
  intro u hu
  have hu0 : u = 0 := le_antisymm hu zero_le
  subst hu0
  refine ⟨fun p q hp hq => iff_of_false (hardWall_zero hR 0 le_rfl p hp)
      (hardWall_zero hR 0 le_rfl q hq),
    fun z hz h2 => hardWall_zero hR 0 le_rfl z hz (rows2_rows1 hR h2)⟩

theorem shiftWall_coreBound (hR : presents (· ≤ 2) false rows) : ShiftWall rows coreBound := by
  intro u hu
  rcases hu.lt_or_eq with hlt | rfl
  · have hno : ∀ z, coreBound < z → ¬ rows 1 u z := fun z hz hr =>
      coreBound_min1_of hR u hlt (rows1_between hR hlt.le hz.le hr)
    exact ⟨fun p q hp hq => iff_of_false (hno p hp) (hno q hq),
      fun z hz h2 => hno z hz (rows2_rows1 hR h2)⟩
  · exact ⟨fun p q hp hq => iff_of_true (coreBound_rowOne_all hR hp.le)
        (coreBound_rowOne_all hR hq.le),
      fun z hz => not_rowTwo_from_coreBound hR hz⟩

/-- **`ShiftWall` is closed under ordinal addition.** -/
theorem ShiftWall.add (hR : presents (· ≤ 2) false rows) {X Y : Ord}
    (hX : ShiftWall rows X) (hY : ShiftWall rows Y) : ShiftWall rows (X + Y) := by
  intro u hu
  rcases le_or_gt u X with huX | hXu
  · exact ⟨fun p q hp hq => (hX u huX).1 p q (le_self_add.trans_lt hp) (le_self_add.trans_lt hq),
      fun z hz => (hX u huX).2 z (le_self_add.trans_lt hz)⟩
  · let u' := u - X
    have hu_eq : X + u' = u := Ordinal.add_sub_cancel_of_le hXu.le
    have hu'_pos : 0 < u' := by
      rw [← add_lt_add_iff_left X, add_zero, hu_eq]; exact hXu
    have hu'_le : u' ≤ Y := by
      rw [← add_le_add_iff_left X, hu_eq]; exact hu
    refine ⟨fun p q hp hq => ?_, fun z hz => ?_⟩
    · let p' := p - X
      let q' := q - X
      have hp_eq : X + p' = p := Ordinal.add_sub_cancel_of_le (le_self_add.trans hp.le)
      have hq_eq : X + q' = q := Ordinal.add_sub_cancel_of_le (le_self_add.trans hq.le)
      have hp'_gt : Y < p' := by rw [← add_lt_add_iff_left X, hp_eq]; exact hp
      have hq'_gt : Y < q' := by rw [← add_lt_add_iff_left X, hq_eq]; exact hq
      rw [← hu_eq, ← hp_eq, ← hq_eq,
        (hX.shift hR hu'_pos (hu'_le.trans hp'_gt.le)).1,
        (hX.shift hR hu'_pos (hu'_le.trans hq'_gt.le)).1]
      exact (hY u' hu'_le).1 p' q' hp'_gt hq'_gt
    · let z' := z - X
      have hz_eq : X + z' = z := Ordinal.add_sub_cancel_of_le (le_self_add.trans hz.le)
      have hz'_gt : Y < z' := by rw [← add_lt_add_iff_left X, hz_eq]; exact hz
      rw [← hu_eq, ← hz_eq, (hX.shift hR hu'_pos (hu'_le.trans hz'_gt.le)).2]
      exact (hY u' hu'_le).2 z' hz'_gt

/-- **`ShiftWall` is closed under finite natural multiples.** -/
theorem ShiftWall.mul_nat (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : ShiftWall rows X) :
    ∀ k : ℕ, ShiftWall rows (X * (k : Ord))
  | 0 => by simpa using shiftWall_zero hR
  | k + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact (hX.mul_nat hR k).add hR hX

theorem ShiftWall.mul_nat_shift (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (k : ℕ) {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (X * (k : Ord) + a) (X * (k : Ord) + b) ↔ rows 1 a b) ∧
    (rows 2 (X * (k : Ord) + a) (X * (k : Ord) + b) ↔ rows 2 a b) :=
  (hX.mul_nat hR k).shift hR ha hab

theorem exists_mul_nat_lt_of_lt_mul_omega {X x : Ord} (hx : x < X * ω) :
    ∃ k : ℕ, x < X * (k : Ord) := by
  have hmul : X * ω = ⨆ n : ℕ, X * (n : Ord) := by simp
  rwa [hmul, Ordinal.lt_iSup_iff] at hx

theorem exists_block_of_lt_mul_omega {X x : Ord} (hx : x < X * ω) :
    ∃ k : ℕ, X * (k : Ord) ≤ x ∧ x < X * ((k + 1 : ℕ) : Ord) := by
  have hex := exists_mul_nat_lt_of_lt_mul_omega hx
  let n := Nat.find hex
  have hn : x < X * (n : Ord) := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h0
    have heq : n = 0 := by omega
    rw [heq] at hn; simp at hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  refine ⟨k, not_lt.1 (Nat.find_min hex (by omega)), by simpa [hk] using hn⟩

theorem mul_nat_lt_mul_omega {X : Ord} (hX : 0 < X) (k : ℕ) : X * (k : Ord) < X * ω :=
  mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 k) hX

theorem ShiftWall.mul_omega_const_lt (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hX0 : 0 < X)
    {u p q : Ord} (hu : u < X * ω) (hp : X * ω ≤ p) (hq : X * ω ≤ q) :
    rows 1 u p ↔ rows 1 u q := by
  obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega hu
  have hkw : X * (k : Ord) < X * ω := mul_nat_lt_mul_omega hX0 k
  exact ((hX.mul_nat hR k) u hk.le).1 p q (hkw.trans_le hp) (hkw.trans_le hq)

theorem ShiftWall.mul_omega_no_rowTwo_crossing (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hX0 : 0 < X)
    {u z : Ord} (hu : u < X * ω) (hz : X * ω ≤ z) : ¬ rows 2 u z := by
  obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega hu
  exact ((hX.mul_nat hR k) u hk.le).2 z ((mul_nat_lt_mul_omega hX0 k).trans_le hz)

/-- **Global `≤₁`-reach of `X * ω`:** for any `ShiftWall rows X` with `coreBound ≤ X`,
`rows 1 (X * ω) y` holds for every `y ≥ X * ω`. -/
theorem ShiftWall.mul_omega_rowOne_all (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) {y : Ord} (hy : X * ω ≤ y) :
    rows 1 (X * ω) y := by
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < X * ω)
  let Fhi := F.filter (fun x => X * ω ≤ x)
  have hex_k : ∃ k : ℕ, ∀ x ∈ Flow, x < X * (k : Ord) := by
    by_cases hne : Flow.Nonempty
    · let m := Flow.max' hne
      have hm : m < X * ω := (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
      obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega hm
      exact ⟨k, fun x hx => (Finset.le_max' Flow x hx).trans_lt hk⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨k, hk⟩ := hex_k
  obtain ⟨g, hg_lt, hg_match⟩ := finset_copy_in_core hR Fhi
  have h1_mem : (1 : Ord) ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq]
    exact (mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using hardWall_add_one hR (hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  let f : Ord → Ord := fun x => if x < X * ω then x else X * (k : Ord) + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < X * ω
    · simp only [f, if_pos hxl]; exact hxl
    · simp only [f, if_neg hxl]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxl⟩
      have h1g : 1 + g x < coreBound := add_lt_coreBound_of_hardWall h1_mem (hg_lt x hxhi)
      have hstep : X * (k : Ord) + (1 + g x) < X * ((k + 1 : ℕ) : Ord) := by
        rw [Nat.cast_succ, mul_add_one]
        exact (add_lt_add_iff_left _).2 (h1g.trans_le hXc)
      exact hstep.trans (mul_nat_lt_mul_omega hX0 (k + 1))
  · intro x _ hxl
    simp only [f, if_pos hxl]
  · apply preserve hR
    intro a ha b hb hab
    by_cases hal : a < X * ω <;> by_cases hbl : b < X * ω
    · simp only [f, if_pos hal, if_pos hbl]
      exact ⟨hab, Iff.rfl, Iff.rfl⟩
    · simp only [f, if_pos hal, if_neg hbl]
      have hak : a < X * (k : Ord) := hk a (Finset.mem_filter.2 ⟨ha, hal⟩)
      have h1g_pos : (0 : Ord) < 1 + g b := zero_lt_one.trans_le le_self_add
      have hfb_gt : X * (k : Ord) < X * (k : Ord) + (1 + g b) := lt_add_pos _ h1g_pos
      have hb_gt : X * (k : Ord) < b := (mul_nat_lt_mul_omega hX0 k).trans_le (not_lt.1 hbl)
      have hwk := hX.mul_nat hR k a hak.le
      exact ⟨hak.trans hfb_gt, hwk.1 _ _ hfb_gt hb_gt,
        iff_of_false (hwk.2 _ hfb_gt) (hwk.2 _ hb_gt)⟩
    · exact absurd (hab.trans hbl) hal
    · simp only [f, if_neg hal, if_neg hbl]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hal⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbl⟩
      have hm := hg_match a hahi b hbhi hab
      have h1a_pos : (0 : Ord) < 1 + g a := zero_lt_one.trans_le le_self_add
      have h1ab : 1 + g a < 1 + g b := (add_lt_add_iff_left 1).2 hm.1
      refine ⟨(add_lt_add_iff_left _).2 h1ab, ?_, ?_⟩
      · rw [(hX.mul_nat_shift hR k h1a_pos h1ab.le).1,
          shift_row hR h1_wall (Or.inl rfl) hm.1.le]
        exact hm.2.1
      · rw [(hX.mul_nat_shift hR k h1a_pos h1ab.le).2,
          shift_row hR h1_wall (Or.inr rfl) hm.1.le]
        exact hm.2.2

/-- **Uniform `noShort` via `RnSignedCovering313.cofinal`:** for any `ShiftWall rows X` with
`coreBound ≤ X`, if `X * ω ≤ base < d < base + coreBound` and every `u ≤ base` has constant
`rows 1` and `rows 2` on `(base, d)`, then `¬ rows 2 (X * ω) d`. -/
theorem ShiftWall.noShort_above (hR : presents (· ≤ 2) false rows) {X base d : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X)
    (hbd : base < d) (hdt : d < base + coreBound)
    (hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    ¬ rows 2 (X * ω) d := by
  intro h2
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  let δ := d - base
  have hbd_eq : base + δ = d := Ordinal.add_sub_cancel_of_le hbd.le
  have hδ_lt : δ < coreBound := by
    rw [← add_lt_add_iff_left base, hbd_eq]; exact hdt
  obtain ⟨H, hHmem, hδH⟩ := unmarkedMaxima_cofinal_coreBound hδ_lt
  obtain ⟨c, hc, hHc⟩ := hHmem
  have hval : valueIs rows 2 c (RnCarlson313.value c) :=
    RnCarlson313.transfer (fun k hk x y _ hy => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hR.1 x y
      · rw [(RnWilken313.agree hR).1]; exact (RnCoreConverse313.agreement x y hy).1
      · rw [(RnWilken313.agree hR).2]; exact (RnCoreConverse313.agreement x y hy).2) hc
  have hH_lt_core : RnCarlson313.value c < coreBound := by
    rw [hHc]
    exact RnKappaIndex.canonical_lt_coreBound
      ⟨H, by rw [canonicalRange_two_eq]; exact ⟨c, hc, hHc⟩⟩
  have h1_mem : (1 : Ord) ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq]
    exact (mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using hardWall_add_one hR (hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  -- Obtain a canonical 2-cover of `c` inside `[0, value c]`
  obtain ⟨g0, hg0_cov, hg0_max⟩ := hval.1
  let n := size c
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hval0 : RnCarlson313.value c = 0 := by
      have hge := hg0_max.1
      obtain ⟨i, hi⟩ := hge
      exact absurd i.isLt (by omega)
    rw [hHc] at hval0
    have hδ0 : 0 < δ := by
      rw [← add_lt_add_iff_left base, add_zero, hbd_eq]; exact hbd
    exact (hδ0.trans_le hδH).ne' hval0
  let P : Fin n → Fin n → Prop := fun i j => rel c 1 i.val j.val
  let Q : Fin n → Fin n → Prop := fun i j => rel c 2 i.val j.val
  have h2w : Alexander313.Wilken.PureRelations.R2 (X * ω) d := by
    rwa [(RnWilken313.agree hR).2] at h2
  have hcof : ∀ w < X * ω, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < X * ω) ∧
      ∃ hcard : (∅ ∪ Y).card = n,
        ∀ i j : Fin n,
          (P i j → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (Q i j → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega hw
    let f : Fin n → Ord := fun i => X * (k : Ord) + (1 + g0 i)
    have hf_mono : StrictMono f := fun i j hij =>
      (add_lt_add_iff_left _).2 ((add_lt_add_iff_left 1).2 (hg0_cov.1 hij))
    let Y := Finset.univ.image f
    refine ⟨Y, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨i, -, rfl⟩
      have h1g_pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
      have hgi_lt : g0 i < coreBound := (hg0_max.2 ⟨i, rfl⟩).trans_lt hH_lt_core
      have h1g_lt : 1 + g0 i < coreBound := add_lt_coreBound_of_hardWall h1_mem hgi_lt
      refine ⟨hk.trans (lt_add_pos _ h1g_pos), ?_⟩
      have hstep : X * (k : Ord) + (1 + g0 i) < X * ((k + 1 : ℕ) : Ord) := by
        rw [Nat.cast_succ, mul_add_one]
        exact (add_lt_add_iff_left _).2 (h1g_lt.trans_le hXc)
      exact hstep.trans (mul_nat_lt_mul_omega hX0 (k + 1))
    · have hcard : (∅ ∪ Y).card = n := by
        simp [Y, Finset.card_image_of_injective _ hf_mono.injective]
      refine ⟨hcard, fun i j => ?_⟩
      have hev : ∀ t : Fin n, (∅ ∪ Y).orderEmbOfFin hcard t = f t := fun t => by
        have := Finset.orderEmbOfFin_unique hcard (f := f)
          (fun s => by simp [Y]) hf_mono
        exact (congrArg (fun e => e t) this).symm
      rw [hev i, hev j, ← (RnWilken313.agree hR).1, ← (RnWilken313.agree hR).2]
      constructor
      · intro hP
        have hr := hg0_cov.2 1 (by decide) i j hP
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hX.mul_nat_shift hR k h1pos h1le).1, shift_row hR h1_wall (Or.inl rfl) hle]
        exact hr
      · intro hQ
        have hr := hg0_cov.2 2 le_rfl i j hQ
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hX.mul_nat_shift hR k h1pos h1le).2, shift_row hR h1_wall (Or.inr rfl) hle]
        exact hr
  obtain ⟨Y, hY, hcard, hrel⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp))
      n P Q hcof base hbd
  let emb := (∅ ∪ Y).orderEmbOfFin hcard
  have hemb_mem : ∀ i : Fin n, emb i ∈ Y := fun i =>
    (Finset.mem_union.1 ((∅ ∪ Y).orderEmbOfFin_mem hcard i)).resolve_left (by simp)
  let g1 : Fin n → Ord := fun i => emb i - base
  have hg1_cov : covers rows 2 c g1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      exact RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hij)
    · intro k hk i j hrel_c
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      have hbj : base < emb j := (hY _ (hemb_mem j)).1
      have hdj : emb j < d := (hY _ (hemb_mem j)).2
      have hei : base + g1 i = emb i := Ordinal.add_sub_cancel_of_le hbi.le
      have hej : base + g1 j = emb j := Ordinal.add_sub_cancel_of_le hbj.le
      have ha0 : 0 < g1 i := by
        rw [← add_lt_add_iff_left base, add_zero, hei]; exact hbi
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]
        have hr0 := hg0_cov.2 0 (by decide) i j hrel_c
        rw [hR.1] at hr0
        have hij_le : i ≤ j := by
          by_contra hlt
          exact (hg0_cov.1 (not_le.1 hlt)).not_ge hr0
        rcases hij_le.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hlt)).le
      · have hr1 : rows 1 (emb i) (emb j) := by
          rw [(RnWilken313.agree hR).1]
          exact (hrel i j).1 hrel_c
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]
          exact rows_le hR (by decide) hr1
        have hsh := shift_of_const_on hR ha0 hle (fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (by rwa [hej])) hq (hq'.trans_lt (by rwa [hej])))
        rw [hei, hej] at hsh
        exact hsh.1.1 hr1
      · have hr2 : rows 2 (emb i) (emb j) := by
          rw [(RnWilken313.agree hR).2]
          exact (hrel i j).2 hrel_c
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]
          exact rows_le hR (by decide) hr2
        have hsh := shift_of_const_on hR ha0 hle (fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (by rwa [hej])) hq (hq'.trans_lt (by rwa [hej])))
        rw [hei, hej] at hsh
        exact hsh.2.1 hr2
  let imax : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  have hmax_g1 : IsGreatest (Set.range g1) (g1 imax) := by
    refine ⟨⟨imax, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hle : i ≤ imax := by show i.val ≤ n - 1; omega
    have hbi : base < emb i := (hY _ (hemb_mem i)).1
    have hbm : base < emb imax := (hY _ (hemb_mem imax)).1
    rw [← add_le_add_iff_left base, Ordinal.add_sub_cancel_of_le hbi.le,
      Ordinal.add_sub_cancel_of_le hbm.le]
    exact emb.monotone hle
  have hMδ : g1 imax < δ := by
    rw [← add_lt_add_iff_left base,
      Ordinal.add_sub_cancel_of_le (hY _ (hemb_mem imax)).1.le, hbd_eq]
    exact (hY _ (hemb_mem imax)).2
  have hle_M : RnCarlson313.value c ≤ g1 imax := hval.2 ⟨g1, hg1_cov, hmax_g1⟩
  rw [hHc] at hle_M
  exact (hMδ.trans_le hδH).not_ge hle_M

/-! ### 2. Finite-power sequence `L n`, `T n` and ordinal arithmetic -/

/-- The `n`-th beyond-core limit level `L n = coreBound * ω ^ n`. -/
noncomputable def L (n : ℕ) : Ord := coreBound * ω ^ (n : Ord)

/-- The `n`-th beyond-core shift wall `T n`: `T 0 = coreBound` and
`T (n + 1) = coreBound * (ω ^ (n + 1) + (n + 1))`. -/
noncomputable def T : ℕ → Ord
  | 0 => coreBound
  | n + 1 => coreBound * (ω ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord))

theorem L_zero : L 0 = coreBound := by simp [L]

theorem T_zero : T 0 = coreBound := rfl

theorem L_succ_eq (n : ℕ) : L (n + 1) = coreBound * ω ^ ((n + 1 : ℕ) : Ord) := rfl

theorem T_succ_eq (n : ℕ) : T (n + 1) = L (n + 1) + coreBound * ((n + 1 : ℕ) : Ord) := by
  simp [T, L, mul_add]

theorem coreBound_le_T : ∀ n : ℕ, coreBound ≤ T n
  | 0 => le_rfl
  | n + 1 => by
    rw [T_succ_eq]
    have h1 : (1 : Ord) ≤ ω ^ ((n + 1 : ℕ) : Ord) :=
      Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
    have hcb : coreBound ≤ L (n + 1) := by
      simpa [L] using mul_le_mul_of_nonneg_left h1 coreBound_pos.le
    exact hcb.trans le_self_add

theorem T_pos (n : ℕ) : (0 : Ord) < T n :=
  coreBound_pos.trans_le (coreBound_le_T n)

theorem L_pos (n : ℕ) : (0 : Ord) < L n :=
  mul_pos coreBound_pos (opow_pos _ omega0_pos)

theorem T_mul_omega_eq_L_succ : ∀ n : ℕ, T n * ω = L (n + 1)
  | 0 => by simp [T, L]
  | n + 1 => by
    simp only [T, L, mul_assoc]
    congr 1
    have h1 : ω ^ ((n + 1 : ℕ) : Ord) * ω = ω ^ ((n + 2 : ℕ) : Ord) := by
      rw [show ((n + 2 : ℕ) : Ord) = ((n + 1 : ℕ) : Ord) + 1 by norm_cast, opow_add, opow_one]
    apply le_antisymm
    · have hle : ω ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord) ≤ ω ^ ((n + 1 : ℕ) : Ord) * 2 := by
        rw [show ω ^ ((n + 1 : ℕ) : Ord) * (2 : Ord) =
          ω ^ ((n + 1 : ℕ) : Ord) + ω ^ ((n + 1 : ℕ) : Ord) by
          rw [← one_add_one_eq_two, mul_add, mul_one]]
        rw [add_le_add_iff_left]
        have hlt : ((n + 1 : ℕ) : Ord) < ω := Ordinal.natCast_lt_omega0 (n + 1)
        have h1le : (1 : Ord) ≤ ((n + 1 : ℕ) : Ord) := by exact_mod_cast Nat.succ_pos n
        have hwle : ω ≤ ω ^ ((n + 1 : ℕ) : Ord) := by
          simpa [opow_one] using Ordinal.opow_le_opow_right omega0_pos h1le
        exact hlt.le.trans hwle
      calc (ω ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord)) * ω
          ≤ (ω ^ ((n + 1 : ℕ) : Ord) * 2) * ω := mul_le_mul_left hle ω
        _ = ω ^ ((n + 1 : ℕ) : Ord) * ((2 : Ord) * ω) := mul_assoc _ _ _
        _ = ω ^ ((n + 1 : ℕ) : Ord) * ω := by
            rw [show (2 : Ord) * ω = ω from Ordinal.natCast_mul_omega0 (by norm_num)]
        _ = ω ^ ((n + 2 : ℕ) : Ord) := h1
    · rw [← h1]
      exact mul_le_mul_left le_self_add ω

theorem T_lt_L_succ (n : ℕ) : T n < L (n + 1) := by
  rw [← T_mul_omega_eq_L_succ n]
  simpa [mul_one] using mul_lt_mul_of_pos_left (by simp : (1 : Ord) < ω) (T_pos n)

theorem T_strictMono : StrictMono T := strictMono_nat_of_lt_succ fun n =>
  (T_lt_L_succ n).trans_le (by rw [T_succ_eq]; exact le_self_add)

theorem L_lt_mul_omega_pow_omega (n : ℕ) : L n < coreBound * ω ^ ω :=
  mul_lt_mul_of_pos_left ((Ordinal.isNormal_opow (by simp : (1 : Ord) < ω)).strictMono
    (Ordinal.natCast_lt_omega0 n)) coreBound_pos

theorem T_lt_mul_omega_pow_omega (n : ℕ) : T n < coreBound * ω ^ ω :=
  (T_lt_L_succ n).trans (L_lt_mul_omega_pow_omega (n + 1))

theorem exists_T_gt_of_lt_omega_pow_omega {x : Ord} (hx : x < coreBound * ω ^ ω) :
    ∃ n : ℕ, x < T n := by
  have hsup : coreBound * ω ^ ω = ⨆ n : ℕ, L n := by
    simp only [L]
    rw [← Ordinal.mul_iSup]
    congr 1
    have hlim : (ω : Ord) ^ ω = ⨆ n : ℕ, ω ^ (n : Ord) := by
      have h1 : (ω : Ord) = ⨆ n : ℕ, (n : Ord) := by simp
      conv_lhs => arg 2; rw [h1]
      exact (Ordinal.isNormal_opow (by simp : (1 : Ord) < ω)).map_iSup
        (g := fun n : ℕ => (n : Ord)) Ordinal.bddAbove_of_small
    exact hlim
  rw [hsup, Ordinal.lt_iSup_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, hn.trans_le (by cases n <;> simp [L, T, mul_add])⟩


theorem T_eq_L_add : ∀ n : ℕ, T n = L n + coreBound * (n : Ord)
  | 0 => by simp [T, L]
  | n + 1 => T_succ_eq n

/-! ### 3. Strong induction on `n : ℕ`: `Stage rows n` -/

private theorem block_no_rowOne_above (hR : presents (· ≤ 2) false rows) {B a z : Ord}
    (hsh : ∀ {p q}, 0 < p → p ≤ q → q < coreBound → (rows 1 (B + p) (B + q) ↔ rows 1 p q))
    (ha0 : 0 < a) (hac : a < coreBound) (hz : B + coreBound ≤ z) :
    ¬ rows 1 (B + a) z := by
  obtain ⟨H, hHmem, haH⟩ := unmarkedMaxima_cofinal_coreBound hac
  have hH_wall : HardWall rows H := by
    have hH' : H ∈ canonicalRange 2 := by rwa [canonicalRange_two_eq]
    exact ((mem_canonicalRange_iff hR).1 hH').2
  have hH1_lt : H + 1 < coreBound := add_lt_coreBound_of_hardWall hHmem one_lt_coreBound
  have hno : ¬ rows 1 a (H + 1) := hH_wall a haH (H + 1) (lt_add_one H)
  have hnoB : ¬ rows 1 (B + a) (B + (H + 1)) := by
    rwa [hsh ha0 (haH.trans (lt_add_one H).le) hH1_lt]
  intro h1
  exact hnoB (rows1_between hR ((add_le_add_iff_left B).2 (haH.trans (lt_add_one H).le))
    (((add_lt_add_iff_left B).2 hH1_lt).le.trans hz) h1)

private theorem decompose_blocks {B : Ord} :
    ∀ (m : ℕ) {x : Ord}, B < x → x ≤ B + coreBound * (m : Ord) →
      (∃ j : Fin m, x = B + coreBound * ((j.val + 1 : ℕ) : Ord)) ∨
      (∃ j : Fin m, ∃ a : Ord, 0 < a ∧ a < coreBound ∧ x = B + coreBound * (j.val : Ord) + a)
  | 0, x, hlt, hle => by simp at hle; exact absurd (hlt.trans_le hle) (lt_irrefl _)
  | m + 1, x, hlt, hle => by
    have hstep : B + coreBound * ((m + 1 : ℕ) : Ord) = B + coreBound * (m : Ord) + coreBound := by
      rw [Nat.cast_succ, mul_add_one, add_assoc]
    rcases le_or_gt x (B + coreBound * (m : Ord)) with h1 | h2
    · rcases decompose_blocks m hlt h1 with ⟨j, hj⟩ | ⟨j, a, ha0, hac, hxa⟩
      · exact Or.inl ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨j.castSucc, a, ha0, hac, hxa⟩
    · rw [hstep] at hle
      rcases hle.eq_or_lt with rfl | hlt'
      · exact Or.inl ⟨⟨m, Nat.lt_succ_self m⟩, hstep.symm⟩
      · refine Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, x - (B + coreBound * (m : Ord)), ?_, ?_, ?_⟩
        · rw [← add_lt_add_iff_left (B + coreBound * (m : Ord)), add_zero,
            Ordinal.add_sub_cancel_of_le h2.le]
          exact h2
        · exact sub_lt_of_lt_add' h2.le hlt'
        · exact (Ordinal.add_sub_cancel_of_le h2.le).symm

private theorem preservesPattern_of_lt (hR : presents (· ≤ 2) false rows)
    {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ x ∈ F, ∀ y ∈ F, x < y →
      f x < f y ∧ (rows 1 (f x) (f y) ↔ rows 1 x y) ∧ (rows 2 (f x) (f y) ↔ rows 2 x y)) :
    PreservesPattern F f := by
  have hlt : ∀ x ∈ F, ∀ y ∈ F, f x < f y ↔ x < y := fun x hx y hy =>
    ⟨fun hlt' => by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hxy
      · exact absurd hlt' (lt_irrefl _)
      · exact absurd ((h y hy x hx hyx).1.trans hlt') (lt_irrefl _),
     fun hxy => (h x hx y hy hxy).1⟩
  refine ⟨fun x hx y hy => ?_, hlt, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · constructor
    · intro heq
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact absurd (h x hx y hy hxy).1 (by rw [heq]; exact lt_irrefl _)
      · rfl
      · exact absurd (h y hy x hx hyx).1 (by rw [heq]; exact lt_irrefl _)
    · rintro rfl; rfl
  · rw [← (RnWilken313.agree hR).1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.1
    · exact iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun hr => (h y hy x hx hyx).1.not_ge (rows_le hR (by decide) hr))
        (fun hr => hyx.not_ge (rows_le hR (by decide) hr))
  · rw [← (RnWilken313.agree hR).2]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.2
    · exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun hr => (h y hy x hx hyx).1.not_ge (rows_le hR le_rfl hr))
        (fun hr => hyx.not_ge (rows_le hR le_rfl hr))

private structure Stage (rows : Rows) (n : ℕ) : Prop where
  wall : ShiftWall rows (T n)
  reach_all : ∀ y, L n ≤ y → rows 1 (L n) y
  targets : ∀ {y}, L n < y →
    (rows 2 (L n) y ↔ ∃ i : Fin n, y = L n + coreBound * ((i.val + 1 : ℕ) : Ord))
  no_rowOne_endpoint : ∀ (i : Fin n) {y},
    L n + coreBound * ((i.val + 1 : ℕ) : Ord) < y →
    ¬ rows 1 (L n + coreBound * ((i.val + 1 : ℕ) : Ord)) y
  block_shift : ∀ (j : Fin n) {a b}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L n + coreBound * (j.val : Ord) + a) (L n + coreBound * (j.val : Ord) + b) ↔
      rows 1 a b) ∧
    (rows 2 (L n + coreBound * (j.val : Ord) + a) (L n + coreBound * (j.val : Ord) + b) ↔
      rows 2 a b)
  unique_pred : ∀ (i : Fin n) {u}, u < L n + coreBound * ((i.val + 1 : ℕ) : Ord) →
    (rows 2 u (L n + coreBound * ((i.val + 1 : ℕ) : Ord)) ↔ u = L n)
  bound_targets : ∀ {u}, u ≤ T n → rows 1 u (T n + 1) →
    ∀ (t : Fin (n + 1) → Ord), StrictMono t → u < t 0 → ¬ (∀ j, rows 2 u (t j))

private theorem stage_zero (hR : presents (· ≤ 2) false rows) : Stage rows 0 where
  wall := shiftWall_coreBound hR
  reach_all := fun y hy => by rw [L_zero] at hy ⊢; exact coreBound_rowOne_all hR hy
  targets := fun {y} hy => by
    simp only [L_zero] at hy ⊢
    exact ⟨fun h2 => absurd h2 (not_rowTwo_from_coreBound hR hy), fun ⟨i, _⟩ => i.elim0⟩
  no_rowOne_endpoint := fun i => i.elim0
  block_shift := fun j => j.elim0
  unique_pred := fun i => i.elim0
  bound_targets := fun {u} hu h1 t _ hut ht => by
    simp only [T_zero] at hu h1
    rcases hu.eq_or_lt with rfl | hlt
    · exact not_rowTwo_from_coreBound hR hut (ht 0)
    · exact coreBound_min1_of hR u hlt (rows1_between hR hlt.le (lt_add_one coreBound).le h1)

/-- In `Stage rows m`, any `u ∈ (L m, T m]` has `¬ rows 1 u z` for all `z > T m`. -/
private theorem Stage.no_rowOne_above_T (hR : presents (· ≤ 2) false rows) {m : ℕ}
    (hm : Stage rows m) {u z : Ord} (hLu : L m < u) (huT : u ≤ T m) (hTz : T m < z) :
    ¬ rows 1 u z := by
  rw [T_eq_L_add] at huT hTz
  rcases decompose_blocks m hLu huT with ⟨j, rfl⟩ | ⟨j, a, ha0, hac, rfl⟩
  · have hj_le : L m + coreBound * ((j.val + 1 : ℕ) : Ord) ≤ L m + coreBound * (m : Ord) :=
      (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
    exact hm.no_rowOne_endpoint j (hj_le.trans_lt hTz)
  · have hj_le : L m + coreBound * (j.val : Ord) + coreBound ≤ L m + coreBound * (m : Ord) := by
      rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
      exact (add_le_add_iff_left _).2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
    exact block_no_rowOne_above hR (fun ha hab hb => (hm.block_shift j ha hab hb).1)
      ha0 hac (hj_le.trans hTz.le)

/-- For every `m`, any `u < L m` has constant `rows 1 u ·` on `[L m, ∞)` and `¬ rows 2 u z`
for all `z ≥ L m`. -/
private theorem L_below_const_and_no_rowTwo (hR : presents (· ≤ 2) false rows)
    {m : ℕ} (ih : ∀ i < m, Stage rows i) {u : Ord} (hu : u < L m) :
    (∀ p q, L m ≤ p → L m ≤ q → (rows 1 u p ↔ rows 1 u q)) ∧
    (∀ p, L m ≤ p → ¬ rows 2 u p) := by
  cases m with
  | zero =>
    rw [L_zero] at hu ⊢
    refine ⟨fun p q hp hq => iff_of_false ?_ ?_, fun p hp h2 => ?_⟩
    · exact fun h1 => coreBound_min1_of hR u hu (rows1_between hR hu.le hp h1)
    · exact fun h1 => coreBound_min1_of hR u hu (rows1_between hR hu.le hq h1)
    · exact coreBound_min1_of hR u hu (rows1_between hR hu.le hp (rows2_rows1 hR h2))
  | succ k =>
    have hk := ih k (Nat.lt_succ_self k)
    rw [← T_mul_omega_eq_L_succ k] at hu ⊢
    exact ⟨fun p q hp hq => hk.wall.mul_omega_const_lt hR (T_pos k) hu hp hq,
      fun p hp => hk.wall.mul_omega_no_rowTwo_crossing hR (T_pos k) hu hp⟩
private structure Inner (rows : Rows) (n m : ℕ) : Prop where
  targets_le : ∀ {y}, L (n + 1) < y → y ≤ L (n + 1) + coreBound * (m : Ord) →
    (rows 2 (L (n + 1)) y ↔ ∃ i : Fin m, y = L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord))
  no_rowOne_ep : ∀ (i : Fin m) {y},
    L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) < y →
    ¬ rows 1 (L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord)) y
  blk_shift : ∀ (j : Fin m) {a b}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L (n + 1) + coreBound * (j.val : Ord) + a)
        (L (n + 1) + coreBound * (j.val : Ord) + b) ↔ rows 1 a b) ∧
    (rows 2 (L (n + 1) + coreBound * (j.val : Ord) + a)
        (L (n + 1) + coreBound * (j.val : Ord) + b) ↔ rows 2 a b)
  uniq_pred : ∀ (i : Fin m) {u}, u < L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) →
    (rows 2 u (L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord)) ↔ u = L (n + 1))

private theorem Inner.no_rowOne_above (hR : presents (· ≤ 2) false rows) {n m : ℕ}
    (hI : Inner rows n m) {u z : Ord}
    (hLu : L (n + 1) < u) (huB : u ≤ L (n + 1) + coreBound * (m : Ord))
    (hBz : L (n + 1) + coreBound * (m : Ord) < z) :
    ¬ rows 1 u z := by
  rcases decompose_blocks m hLu huB with ⟨j, rfl⟩ | ⟨j, a, ha0, hac, rfl⟩
  · have hj_le : L (n + 1) + coreBound * ((j.val + 1 : ℕ) : Ord) ≤
        L (n + 1) + coreBound * (m : Ord) :=
      (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
    exact hI.no_rowOne_ep j (hj_le.trans_lt hBz)
  · have hj_le : L (n + 1) + coreBound * (j.val : Ord) + coreBound ≤
        L (n + 1) + coreBound * (m : Ord) := by
      rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
      exact (add_le_add_iff_left _).2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
    exact block_no_rowOne_above hR (fun ha hab hb => (hI.blk_shift j ha hab hb).1)
      ha0 hac (hj_le.trans hBz.le)

private theorem inner_zero (n : ℕ) : Inner rows n 0 where
  targets_le := fun {y} hlt hle => by simp at hle; exact absurd (hlt.trans_le hle) (lt_irrefl _)
  no_rowOne_ep := fun i => i.elim0
  blk_shift := fun j => j.elim0
  uniq_pred := fun i => i.elim0

private theorem inner_step (hR : presents (· ≤ 2) false rows) {n m : ℕ}
    (ih : ∀ i ≤ n, Stage rows i) (hmn : m ≤ n) (hI : Inner rows n m) :
    Inner rows n (m + 1) := by
  have hn : Stage rows n := ih n le_rfl
  have hm : Stage rows m := ih m hmn
  let base : Ord := L (n + 1) + coreBound * (m : Ord)
  let top : Ord := base + coreBound
  have htop_eq : top = L (n + 1) + coreBound * ((m + 1 : ℕ) : Ord) := by
    simp only [top, base, Nat.cast_succ, mul_add_one, add_assoc]
  have hreach : ∀ y, L (n + 1) ≤ y → rows 1 (L (n + 1)) y := fun y hy => by
    rw [← T_mul_omega_eq_L_succ n] at hy ⊢
    exact hn.wall.mul_omega_rowOne_all hR (coreBound_le_T n) hy
  have hbase_ge : L (n + 1) ≤ base := le_self_add
  -- (a) No `<₂`-target of `L (n + 1)` in `(base, top)`
  have hnoShort : ∀ y, base < y → y < top → ¬ rows 2 (L (n + 1)) y := by
    intro y hby hyt h2y
    let D : Set Ord := {d | base < d ∧ rows 2 (L (n + 1)) d}
    have hDne : D.Nonempty := ⟨y, hby, h2y⟩
    let d := sInf D
    have hd : base < d ∧ rows 2 (L (n + 1)) d := csInf_mem hDne
    have hdt : d < top := (csInf_le' (s := D) ⟨hby, h2y⟩).trans_lt hyt
    have hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
        (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
      intro u hu p q hbp hpd hbq hqd
      rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
      · have hLp : L (n + 1) ≤ p := hbase_ge.trans hbp.le
        have hLq : L (n + 1) ≤ q := hbase_ge.trans hbq.le
        rw [← T_mul_omega_eq_L_succ n] at huL hLp hLq
        exact ⟨hn.wall.mul_omega_const_lt hR (T_pos n) huL hLp hLq,
          iff_of_false (hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLp)
            (hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLq)⟩
      · exact ⟨iff_of_true (hreach p (hbase_ge.trans hbp.le)) (hreach q (hbase_ge.trans hbq.le)),
          iff_of_false (fun r => hpd.not_ge (csInf_le' (s := D) ⟨hbp, r⟩))
            (fun r => hqd.not_ge (csInf_le' (s := D) ⟨hbq, r⟩))⟩
      · have np := hI.no_rowOne_above hR hLu hu hbp
        have nq := hI.no_rowOne_above hR hLu hu hbq
        exact ⟨iff_of_false np nq,
          iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
    have h2' : rows 2 (T n * ω) d := by rw [T_mul_omega_eq_L_succ n]; exact hd.2
    exact hn.wall.noShort_above hR (coreBound_le_T n) hd.1 hdt hC h2'
  -- (b) Constant on `(base, top)` from `≤ base`, hence block shift on `(base, top)`
  have hC_top : ∀ u ≤ base, ∀ p q, base < p → p < top → base < q → q < top →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
    intro u hu p q hbp hpt hbq hqt
    rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
    · have hLp : L (n + 1) ≤ p := hbase_ge.trans hbp.le
      have hLq : L (n + 1) ≤ q := hbase_ge.trans hbq.le
      rw [← T_mul_omega_eq_L_succ n] at huL hLp hLq
      exact ⟨hn.wall.mul_omega_const_lt hR (T_pos n) huL hLp hLq,
        iff_of_false (hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLp)
          (hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLq)⟩
    · exact ⟨iff_of_true (hreach p (hbase_ge.trans hbp.le)) (hreach q (hbase_ge.trans hbq.le)),
        iff_of_false (hnoShort p hbp hpt) (hnoShort q hbq hqt)⟩
    · have np := hI.no_rowOne_above hR hLu hu hbp
      have nq := hI.no_rowOne_above hR hLu hu hbq
      exact ⟨iff_of_false np nq,
        iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
  have hblk_m : ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b) :=
    fun ha hab hb => shift_of_const_on hR ha hab fun u hu p q hp hp' hq hq' =>
      hC_top u hu p q hp (hp'.trans_lt ((add_lt_add_iff_left base).2 hb))
        hq (hq'.trans_lt ((add_lt_add_iff_left base).2 hb))
  -- (c) Prefix isomorphism `[L (n + 1), top) ≃ [L m, T m + coreBound)`
  have hiso : ∀ {α β : Ord}, α < β → β < coreBound * ((m + 1 : ℕ) : Ord) →
      (rows 1 (L (n + 1) + α) (L (n + 1) + β) ↔ rows 1 (L m + α) (L m + β)) ∧
      (rows 2 (L (n + 1) + α) (L (n + 1) + β) ↔ rows 2 (L m + α) (L m + β)) := by
    intro α β hαβ hβtop
    have hstep_c : coreBound * ((m + 1 : ℕ) : Ord) = coreBound * (m : Ord) + coreBound := by
      rw [Nat.cast_succ, mul_add_one]
    rcases eq_zero_or_pos α with rfl | hα0
    · simp only [add_zero]
      have h1 : rows 1 (L (n + 1)) (L (n + 1) + β) ↔ rows 1 (L m) (L m + β) :=
        iff_of_true (hreach _ le_self_add) (hm.reach_all _ le_self_add)
      refine ⟨h1, ?_⟩
      rcases le_or_gt β (coreBound * (m : Ord)) with hβm | hmβ
      · rw [hI.targets_le (lt_add_pos _ hαβ) ((add_le_add_iff_left _).2 hβm),
          hm.targets (lt_add_pos _ hαβ)]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, by rw [add_left_cancel hi]⟩
        · rintro ⟨i, hi⟩
          exact ⟨i, by rw [add_left_cancel hi]⟩
      · have hno1 : ¬ rows 2 (L (n + 1)) (L (n + 1) + β) :=
          hnoShort _ ((add_lt_add_iff_left _).2 hmβ) (by rwa [htop_eq, add_lt_add_iff_left])
        have hno2 : ¬ rows 2 (L m) (L m + β) := by
          have hTlt : T m < L m + β := by rw [T_eq_L_add]; exact (add_lt_add_iff_left _).2 hmβ
          exact (hm.wall (L m) (by rw [T_eq_L_add]; exact le_self_add)).2 _ hTlt
        exact iff_of_false hno1 hno2
    · rcases le_or_gt α (coreBound * (m : Ord)) with hαm | hmα
      · have hα_pos' : (0 : Ord) < α := hα0
        have hαm' : α ≤ 0 + coreBound * (m : Ord) := by simpa using hαm
        rcases decompose_blocks (B := 0) m hα_pos' hαm' with ⟨j, rfl⟩ | ⟨j, a, ha0, hac, rfl⟩
        · simp only [zero_add] at hαβ ⊢
          have n1 : ¬ rows 1 (L (n + 1) + coreBound * ((j.val + 1 : ℕ) : Ord)) (L (n + 1) + β) :=
            hI.no_rowOne_ep j ((add_lt_add_iff_left _).2 hαβ)
          have n2 : ¬ rows 1 (L m + coreBound * ((j.val + 1 : ℕ) : Ord)) (L m + β) :=
            hm.no_rowOne_endpoint j ((add_lt_add_iff_left _).2 hαβ)
          exact ⟨iff_of_false n1 n2,
            iff_of_false (fun r => n1 (rows2_rows1 hR r)) (fun r => n2 (rows2_rows1 hR r))⟩
        · simp only [zero_add] at hαβ ⊢
          rcases lt_or_ge β (coreBound * ((j.val + 1 : ℕ) : Ord)) with hβj | hjβ
          · have hβ_gt : coreBound * (j.val : Ord) < β :=
              (lt_add_pos _ ha0).trans hαβ
            let b := β - coreBound * (j.val : Ord)
            have hβ_eq : coreBound * (j.val : Ord) + b = β := Ordinal.add_sub_cancel_of_le hβ_gt.le
            have hab : a < b := by
              rw [← add_lt_add_iff_left (coreBound * (j.val : Ord)), hβ_eq]; exact hαβ
            have hbc : b < coreBound := by
              rw [← add_lt_add_iff_left (coreBound * (j.val : Ord)), hβ_eq, ← mul_add_one,
                ← Nat.cast_succ]
              exact hβj
            rw [← hβ_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
            have s1 := hI.blk_shift j ha0 hab.le hbc
            have s2 := hm.block_shift j ha0 hab.le hbc
            exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
          · have hj_eq : coreBound * (j.val : Ord) + coreBound =
                coreBound * ((j.val + 1 : ℕ) : Ord) := by rw [Nat.cast_succ, mul_add_one]
            have n1 : ¬ rows 1 (L (n + 1) + (coreBound * (j.val : Ord) + a)) (L (n + 1) + β) := by
              rw [← add_assoc]
              exact block_no_rowOne_above hR (fun ha hab hb => (hI.blk_shift j ha hab hb).1)
                ha0 hac (by rw [add_assoc, hj_eq]; exact (add_le_add_iff_left _).2 hjβ)
            have n2 : ¬ rows 1 (L m + (coreBound * (j.val : Ord) + a)) (L m + β) := by
              rw [← add_assoc]
              exact block_no_rowOne_above hR (fun ha hab hb => (hm.block_shift j ha hab hb).1)
                ha0 hac (by rw [add_assoc, hj_eq]; exact (add_le_add_iff_left _).2 hjβ)
            exact ⟨iff_of_false n1 n2,
              iff_of_false (fun r => n1 (rows2_rows1 hR r)) (fun r => n2 (rows2_rows1 hR r))⟩
      · let a := α - coreBound * (m : Ord)
        let b := β - coreBound * (m : Ord)
        have hα_eq : coreBound * (m : Ord) + a = α := Ordinal.add_sub_cancel_of_le hmα.le
        have hβ_eq : coreBound * (m : Ord) + b = β :=
          Ordinal.add_sub_cancel_of_le (hmα.le.trans hαβ.le)
        have ha0 : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * (m : Ord)), add_zero, hα_eq]; exact hmα
        have hab : a < b := by
          rw [← add_lt_add_iff_left (coreBound * (m : Ord)), hα_eq, hβ_eq]; exact hαβ
        have hbc : b < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (m : Ord)), hβ_eq, ← hstep_c]; exact hβtop
        rw [← hα_eq, ← hβ_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc,
          ← T_eq_L_add m]
        have s1 := hblk_m ha0 hab.le hbc
        have s2 := hm.wall.shift hR ha0 hab.le
        exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
  -- (d) Prove `rows 2 (L (n + 1)) top` via `R2_of_finiteExtensionReflection`
  have h2_top : rows 2 (L (n + 1)) top := by
    rw [(RnWilken313.agree hR).2]
    apply R2_of_finiteExtensionReflection _ _ (hbase_ge.trans le_self_add)
    intro F hF
    -- Choose `k` so all `x ∈ F ∩ (< L (n + 1))` satisfy `x < T n * (k + 1)`
    let Fl := F.filter (· < L (n + 1))
    have hFl_lt : Fl.sup id < T n * ω := by
      rw [T_mul_omega_eq_L_succ n]
      exact (Finset.sup_lt_iff (L_pos (n + 1) : (⊥ : Ord) < L (n + 1))).2
        fun _ h => (Finset.mem_filter.1 h).2
    obtain ⟨k, hk_sup⟩ := exists_mul_nat_lt_of_lt_mul_omega hFl_lt
    let W : Ord := T n * ((k + 1 : ℕ) : Ord)
    have hW : ShiftWall rows W := hn.wall.mul_nat hR (k + 1)
    have hkF : ∀ x ∈ F, x < L (n + 1) → x < W := fun x hx hxl => by
      have hle : x ≤ Fl.sup id := Finset.le_sup (s := Fl) (f := id) (Finset.mem_filter.2 ⟨hx, hxl⟩)
      have hstep : T n * (k : Ord) < W :=
        mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self k) (T_pos n)
      exact (hle.trans_lt hk_sup).trans hstep
    have hTm_le_Tn : T m ≤ T n := T_strictMono.monotone hmn
    have hW_top_lt : W + (T m + coreBound) < L (n + 1) := by
      rw [← T_mul_omega_eq_L_succ n]
      have h1 : W + (T m + coreBound) ≤ T n * ((k + 3 : ℕ) : Ord) := by
        calc W + (T m + coreBound)
            ≤ T n * ((k + 1 : ℕ) : Ord) + (T n + T n) :=
              (add_le_add_iff_left _).2 (add_le_add hTm_le_Tn (coreBound_le_T n))
          _ = T n * ((k + 3 : ℕ) : Ord) := by
              rw [show ((k + 3 : ℕ) : Ord) = ((k + 1 : ℕ) : Ord) + (1 + 1) by norm_cast,
                mul_add, mul_add, mul_one]
      exact h1.trans_lt (mul_nat_lt_mul_omega (T_pos n) (k + 3))
    let fold : Ord → Ord := fun x =>
      if x < L (n + 1) then x else W + (L m + (x - L (n + 1)))
    have hfold_lt : ∀ x ∈ F, fold x < L (n + 1) := fun x hx => by
      dsimp only [fold]
      split_ifs with h
      · exact h
      · have hxl : L (n + 1) ≤ x := not_lt.1 h
        have hδ : x - L (n + 1) < coreBound * ((m + 1 : ℕ) : Ord) :=
          sub_lt_of_lt_add' hxl (by rw [← htop_eq]; exact hF x hx)
        have hLmδ : L m + (x - L (n + 1)) < T m + coreBound := by
          rw [T_eq_L_add m, add_assoc, ← mul_add_one, ← Nat.cast_succ]
          exact (add_lt_add_iff_left _).2 hδ
        exact ((add_lt_add_iff_left W).2 hLmδ).trans hW_top_lt
    have hfold_pres : PreservesPattern F fold := by
      apply preservesPattern_of_lt hR
      intro x hx y hy hxy
      dsimp only [fold]
      by_cases hxL : x < L (n + 1) <;> by_cases hyL : y < L (n + 1)
      · simp only [if_pos hxL, if_pos hyL]; exact ⟨hxy, trivial, trivial⟩
      · simp only [if_pos hxL, if_neg hyL]
        have hxW : x < W := hkF x hx hxL
        have hWlt : W < W + (L m + (y - L (n + 1))) :=
          lt_add_pos W ((L_pos m).trans_le le_self_add)
        have hWlt_y : W < y :=
          (mul_nat_lt_mul_omega (T_pos n) (k + 1)).trans_le (by rw [T_mul_omega_eq_L_succ]; exact not_lt.1 hyL)
        exact ⟨hxW.trans hWlt, (hW x hxW.le).1 _ _ hWlt hWlt_y,
          iff_of_false ((hW x hxW.le).2 _ hWlt) ((hW x hxW.le).2 _ hWlt_y)⟩
      · exact absurd (hxy.trans hyL) hxL
      · simp only [if_neg hxL, if_neg hyL]
        have hxl : L (n + 1) ≤ x := not_lt.1 hxL
        have hyl : L (n + 1) ≤ y := hxl.trans hxy.le
        have hαβ : x - L (n + 1) < y - L (n + 1) := RnAnFamily.sub_lt_sub_of_le hxl hxy
        have hβtop : y - L (n + 1) < coreBound * ((m + 1 : ℕ) : Ord) :=
          sub_lt_of_lt_add' hyl (by rw [← htop_eq]; exact hF y hy)
        have hsh := hW.shift hR ((L_pos m).trans_le le_self_add) ((add_le_add_iff_left _).2 hαβ.le)
        have hiso' := hiso hαβ hβtop
        rw [Ordinal.add_sub_cancel_of_le hxl, Ordinal.add_sub_cancel_of_le hyl] at hiso'
        exact ⟨(add_lt_add_iff_left W).2 ((add_lt_add_iff_left (L m)).2 hαβ),
          hsh.1.trans hiso'.1.symm, hsh.2.trans hiso'.2.symm⟩
    refine ⟨fold, hfold_lt, fun x _ h => if_pos h, hfold_pres, ?_⟩
    -- Unfold any `G ⊆ (< L (n + 1))` containing `fold(F)` back into `(< top)`
    intro G hG hinc
    let WT : Ord := W + T m
    have hWT_wall : ShiftWall rows WT := hW.add hR hm.wall
    have hWLm_le_WT : W + L m ≤ WT := by
      simp only [WT, T_eq_L_add m]; exact (add_le_add_iff_left W).2 le_self_add
    let D : Finset Ord := insert 0 ((G.filter (WT ≤ ·)).image (fun x => x - WT))
    have hD0 : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
    have hDm : ∀ x ∈ G, WT ≤ x → x - WT ∈ D := fun x hx hWTx =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hWTx⟩))
    have hD_lt : ∀ d ∈ D, d < L (n + 1) := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd'
      · exact L_pos (n + 1)
      · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
        exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
    have hcL : coreBound ≤ L (n + 1) := (coreBound_le_T n).trans (T_lt_L_succ n).le
    have hr1 : rows 1 coreBound (L (n + 1)) := coreBound_rowOne_all hR hcL
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hr1
    obtain ⟨p, hp_lt, hp_fix, hp_pres⟩ := hr1.2 D hD_lt
    have hp0 : p 0 = 0 := hp_fix 0 hD0 coreBound_pos
    let unf : Ord → Ord := fun x =>
      if x < W + L m then x
      else if x ≤ WT then L (n + 1) + (x - (W + L m))
      else base + p (x - WT)
    have hunf_lt : ∀ x ∈ G, unf x < top := fun x hx => by
      dsimp only [unf]
      split_ifs with h1 h2
      · exact (hG x hx).trans (hbase_ge.trans_lt (lt_add_pos base coreBound_pos))
      · have hsub : x - (W + L m) ≤ coreBound * (m : Ord) := by
          rw [← add_le_add_iff_left (W + L m), Ordinal.add_sub_cancel_of_le (not_lt.1 h1),
            add_assoc, ← T_eq_L_add m]
          exact h2
        exact ((add_le_add_iff_left _).2 hsub).trans_lt (lt_add_pos base coreBound_pos)
      · exact (add_lt_add_iff_left base).2 (hp_lt _ (hDm x hx (not_le.1 h2).le))
    have hunf_fix : ∀ x ∈ F, unf (fold x) = x := fun x hx => by
      by_cases hxL : x < L (n + 1)
      · have hxW : x < W := hkF x hx hxL
        have hxWL : x < W + L m := hxW.trans (lt_add_pos W (L_pos m))
        simp only [fold, if_pos hxL, unf, if_pos hxWL]
      · have hxl : L (n + 1) ≤ x := not_lt.1 hxL
        have hfx : fold x = W + L m + (x - L (n + 1)) := by
          simp only [fold, if_neg hxL, add_assoc]
        have hfx_ge : W + L m ≤ fold x := by rw [hfx]; exact le_self_add
        dsimp only [unf]
        rw [if_neg (not_lt.2 hfx_ge)]
        by_cases hfx_le : fold x ≤ WT
        · rw [if_pos hfx_le, hfx, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hxl]
        · rw [if_neg hfx_le]
          have hWT_lt : WT < fold x := not_le.1 hfx_le
          have hbase_lt : base < x := by
            have h1 : W + L m + coreBound * (m : Ord) = WT := by
              simp only [WT, T_eq_L_add m, add_assoc]
            rw [← h1, hfx] at hWT_lt
            have h2 := (add_lt_add_iff_left (W + L m)).1 hWT_lt
            have h3 := (add_lt_add_iff_left (L (n + 1))).2 h2
            rwa [Ordinal.add_sub_cancel_of_le hxl] at h3
          have hsub_eq : fold x - WT = x - base := by
            have h1 : WT + (x - base) = fold x := by
              rw [hfx]
              calc WT + (x - base)
                  = (W + L m + coreBound * (m : Ord)) + (x - base) := by
                      simp only [WT, T_eq_L_add m, add_assoc]
                _ = W + L m + (coreBound * (m : Ord) + (x - base)) := by rw [add_assoc]
                _ = W + L m + (x - L (n + 1)) := by
                      congr 1
                      apply add_left_cancel (a := L (n + 1))
                      rw [← add_assoc, Ordinal.add_sub_cancel_of_le hbase_lt.le,
                        Ordinal.add_sub_cancel_of_le hxl]
            rw [← h1, Ordinal.add_sub_cancel]
          have hsub_lt : fold x - WT < coreBound := by
            rw [hsub_eq]; exact sub_lt_of_lt_add' hbase_lt.le (hF x hx)
          rw [hp_fix _ (hDm _ (hinc x hx) hWT_lt.le) hsub_lt, hsub_eq,
            Ordinal.add_sub_cancel_of_le hbase_lt.le]
    -- Helper: cross-relations from `x < W + L m` to any `z ≥ W + L m` and `w ≥ L (n + 1)`
    have hcross_R1 : ∀ {x z w : Ord}, x < W + L m → W + L m ≤ z → L (n + 1) ≤ w →
        (rows 1 x w ↔ rows 1 x z) ∧ (rows 2 x w ↔ rows 2 x z) := by
      intro x z w hx hz hw
      have hWL_lt_w : W + L m < w :=
        ((add_lt_add_iff_left W).2
          (by rw [T_eq_L_add m]; exact le_self_add.trans_lt (lt_add_pos _ coreBound_pos))).trans
          (hW_top_lt.trans_le hw)
      rcases lt_or_ge x W with hxW | hWx
      · have hWz : W < z := (lt_add_pos W (L_pos m)).trans_le hz
        have hWw : W < w := (lt_add_pos W (L_pos m)).trans hWL_lt_w
        exact ⟨(hW x hxW.le).1 w z hWw hWz,
          iff_of_false ((hW x hxW.le).2 w hWw) ((hW x hxW.le).2 z hWz)⟩
      · rcases hWx.eq_or_lt with rfl | hWx_lt
        · have hWz : W < z := (lt_add_pos W (L_pos m)).trans_le hz
          have hWw : W < w := (lt_add_pos W (L_pos m)).trans hWL_lt_w
          exact ⟨(hW W le_rfl).1 w z hWw hWz,
            iff_of_false ((hW W le_rfl).2 w hWw) ((hW W le_rfl).2 z hWz)⟩
        · let a := x - W
          have hWa : W + a = x := Ordinal.add_sub_cancel_of_le hWx_lt.le
          have ha0 : 0 < a := by rw [← add_lt_add_iff_left W, add_zero, hWa]; exact hWx_lt
          have haL : a < L m := by rw [← add_lt_add_iff_left W, hWa]; exact hx
          have hW_le_z : W ≤ z := le_self_add.trans hz
          have hW_le_w : W ≤ w := le_self_add.trans hWL_lt_w.le
          let z' := z - W
          let w' := w - W
          have hz' : W + z' = z := Ordinal.add_sub_cancel_of_le hW_le_z
          have hw' : W + w' = w := Ordinal.add_sub_cancel_of_le hW_le_w
          have hLz' : L m ≤ z' := by rw [← add_le_add_iff_left W, hz']; exact hz
          have hLw' : L m ≤ w' := by rw [← add_le_add_iff_left W, hw']; exact hWL_lt_w.le
          have shw := hW.shift hR ha0 (haL.le.trans hLw')
          have shz := hW.shift hR ha0 (haL.le.trans hLz')
          rw [hWa, hw'] at shw
          rw [hWa, hz'] at shz
          have hcb := L_below_const_and_no_rowTwo hR
            (fun i hi => ih i (hi.le.trans hmn)) haL
          exact ⟨(shw.1.trans (hcb.1 w' z' hLw' hLz')).trans shz.1.symm,
            iff_of_false (fun r => hcb.2 w' hLw' (shw.2.1 r))
              (fun r => hcb.2 z' hLz' (shz.2.1 r))⟩
    have hunf_ge_L : ∀ {y : Ord}, y ∈ G → W + L m ≤ y → L (n + 1) ≤ unf y := by
      intro y hy hyl
      dsimp only [unf]
      rw [if_neg (not_lt.2 hyl)]
      split_ifs
      · exact le_self_add
      · exact hbase_ge.trans le_self_add
    have hunf_pres : PreservesPattern G unf := by
      apply preservesPattern_of_lt hR
      intro x hx y hy hxy
      -- Split on the 3 regions for `x` and `y`: R1 (< W + L m), R2 ([W + L m, WT]), R3 (> WT)
      by_cases hx1 : x < W + L m
      · by_cases hy1 : y < W + L m
        · simp only [unf, if_pos hx1, if_pos hy1]
          exact ⟨hxy, trivial, trivial⟩
        · have hyl : W + L m ≤ y := not_lt.1 hy1
          have hge := hunf_ge_L hy hyl
          have hlt' : x < unf y := (hG x hx).trans_le hge
          have hcr := hcross_R1 hx1 hyl hge
          simp only [unf, if_pos hx1]
          exact ⟨hlt', hcr.1, hcr.2⟩
      · have hxl : W + L m ≤ x := not_lt.1 hx1
        have hyl : W + L m ≤ y := hxl.trans hxy.le
        have hy1 : ¬ y < W + L m := not_lt.2 hyl
        by_cases hx2 : x ≤ WT
        · by_cases hy2 : y ≤ WT
          · -- R2, R2
            simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_pos hy2]
            have hαβ : x - (W + L m) < y - (W + L m) := RnAnFamily.sub_lt_sub_of_le hxl hxy
            have hβm : y - (W + L m) ≤ coreBound * (m : Ord) := by
              rw [← add_le_add_iff_left (W + L m), Ordinal.add_sub_cancel_of_le hyl,
                add_assoc, ← T_eq_L_add m]
              exact hy2
            have hβtop : y - (W + L m) < coreBound * ((m + 1 : ℕ) : Ord) :=
              hβm.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self m) coreBound_pos)
            have hiso' := hiso hαβ hβtop
            have hsh := hW.shift hR ((L_pos m).trans_le le_self_add)
              ((add_le_add_iff_left (L m)).2 hαβ.le)
            rw [← add_assoc, ← add_assoc, Ordinal.add_sub_cancel_of_le hxl,
              Ordinal.add_sub_cancel_of_le hyl] at hsh
            exact ⟨(add_lt_add_iff_left _).2 hαβ, hiso'.1.trans hsh.1.symm, hiso'.2.trans hsh.2.symm⟩
          · -- R2, R3
            have hWTy : WT < y := not_le.1 hy2
            have hdy_pos : 0 < y - WT := by
              rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTy.le]; exact hWTy
            have hp_pos : 0 < p (y - WT) := by
              rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm y hy hWTy.le)).2 hdy_pos
            have hp_lt' : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
            have hux_le_base : L (n + 1) + (x - (W + L m)) ≤ base := by
              have hsub : x - (W + L m) ≤ coreBound * (m : Ord) := by
                rw [← add_le_add_iff_left (W + L m), Ordinal.add_sub_cancel_of_le hxl,
                  add_assoc, ← T_eq_L_add m]
                exact hx2
              exact (add_le_add_iff_left _).2 hsub
            simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_neg hy2]
            refine ⟨hux_le_base.trans_lt (lt_add_pos base hp_pos), ?_, ?_⟩
            · rcases hxl.eq_or_lt with rfl | hWLx
              · simp only [Ordinal.sub_self, add_zero]
                have hr_src : rows 1 (W + L m) y := by
                  have h1 : rows 1 (L m) (y - W) :=
                    hm.reach_all _ (by
                      rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                      exact hyl)
                  have hsh := hW.shift hR (L_pos m) (by
                    rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                    exact hyl)
                  rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)] at hsh
                  exact hsh.1.2 h1
                exact iff_of_true (hreach _ (hbase_ge.trans le_self_add)) hr_src
              · have hL_ux : L (n + 1) < L (n + 1) + (x - (W + L m)) :=
                  lt_add_pos _ (by
                    rw [← add_lt_add_iff_left (W + L m), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                    exact hWLx)
                have n1 : ¬ rows 1 (L (n + 1) + (x - (W + L m))) (base + p (y - WT)) :=
                  hI.no_rowOne_above hR hL_ux hux_le_base (lt_add_pos base hp_pos)
                have n2 : ¬ rows 1 x y := by
                  have hWx : W < x := (lt_add_pos W (L_pos m)).trans hWLx
                  have hLx' : L m < x - W := by
                    rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hWLx
                  have hx'T : x - W ≤ T m := by
                    rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hx2
                  have hTy' : T m < y - W := by
                    rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)]
                    exact hWTy
                  have hsh := hW.shift hR ((L_pos m).trans hLx') (hx'T.trans hTy'.le)
                  rw [Ordinal.add_sub_cancel_of_le hWx.le,
                    Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)] at hsh
                  exact fun r => hm.no_rowOne_above_T hR hLx' hx'T hTy' (hsh.1.1 r)
                exact iff_of_false n1 n2
            · have n_src : ¬ rows 2 x y := (hWT_wall x hx2).2 y hWTy
              have n_tgt : ¬ rows 2 (L (n + 1) + (x - (W + L m))) (base + p (y - WT)) := by
                rcases hxl.eq_or_lt with rfl | hWLx
                · simp only [Ordinal.sub_self, add_zero]
                  exact hnoShort _ (lt_add_pos base hp_pos) ((add_lt_add_iff_left base).2 hp_lt')
                · have hL_ux : L (n + 1) < L (n + 1) + (x - (W + L m)) :=
                    lt_add_pos _ (by
                      rw [← add_lt_add_iff_left (W + L m), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                      exact hWLx)
                  exact fun r => hI.no_rowOne_above hR hL_ux hux_le_base
                    (lt_add_pos base hp_pos) (rows2_rows1 hR r)
              exact iff_of_false n_tgt n_src
        · -- R3, R3
          have hWTx : WT < x := not_le.1 hx2
          have hWTy : WT < y := hWTx.trans hxy
          have hy2 : ¬ y ≤ WT := not_le.2 hWTy
          simp only [unf, if_neg hx1, if_neg hy1, if_neg hx2, if_neg hy2]
          have hdx_pos : 0 < x - WT := by
            rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTx.le]; exact hWTx
          have hdx_lt_dy : x - WT < y - WT := RnAnFamily.sub_lt_sub_of_le hWTx.le hxy
          have hpx_pos : 0 < p (x - WT) := by
            rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm x hx hWTx.le)).2 hdx_pos
          have hpx_lt_py : p (x - WT) < p (y - WT) :=
            (hp_pres.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)).2 hdx_lt_dy
          have hpy_lt : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
          have hsh1 := hblk_m hpx_pos hpx_lt_py.le hpy_lt
          have hsh2 := hWT_wall.shift hR hdx_pos hdx_lt_dy.le
          rw [Ordinal.add_sub_cancel_of_le hWTx.le, Ordinal.add_sub_cancel_of_le hWTy.le] at hsh2
          have hp1 : rows 1 (p (x - WT)) (p (y - WT)) ↔ rows 1 (x - WT) (y - WT) := by
            rw [(RnWilken313.agree hR).1]
            exact hp_pres.2.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
          have hp2 : rows 2 (p (x - WT)) (p (y - WT)) ↔ rows 2 (x - WT) (y - WT) := by
            rw [(RnWilken313.agree hR).2]
            exact hp_pres.2.2.2 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
          exact ⟨(add_lt_add_iff_left base).2 hpx_lt_py,
            (hsh1.1.trans hp1).trans hsh2.1.symm, (hsh1.2.trans hp2).trans hsh2.2.symm⟩
    exact ⟨unf, hunf_lt, hunf_fix, hunf_pres⟩
  -- (e) `¬ rows 1 top y` for `y > top`
  have hno_rowOne_top : ∀ {y}, top < y → ¬ rows 1 top y := by
    intro y hty h1
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
    let F : Finset Ord := {L (n + 1), base, top}
    have hF_lt : ∀ x ∈ F, x < y := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hbase_ge.trans_lt (lt_add_pos base coreBound_pos)).trans hty
      · exact (lt_add_pos base coreBound_pos).trans hty
      · exact hty
    obtain ⟨f, hf_lt, hf_fix, hf_pres⟩ := h1.2 F hF_lt
    have hL_in : L (n + 1) ∈ F := by simp [F]
    have hb_in : base ∈ F := by simp [F]
    have ht_in : top ∈ F := by simp [F]
    have hfL : f (L (n + 1)) = L (n + 1) :=
      hf_fix _ hL_in (hbase_ge.trans_lt (lt_add_pos base coreBound_pos))
    have hfb : f base = base := hf_fix _ hb_in (lt_add_pos base coreBound_pos)
    have hft_gt : base < f top := by
      rw [← hfb]
      exact (hf_pres.2.1 _ hb_in _ ht_in).2 (lt_add_pos base coreBound_pos)
    have hft_lt : f top < top := hf_lt _ ht_in
    have h2_ft : rows 2 (L (n + 1)) (f top) := by
      rw [← hfL, (RnWilken313.agree hR).2]
      exact (hf_pres.2.2.2 _ hL_in _ ht_in).2 (by rwa [← (RnWilken313.agree hR).2])
    exact hnoShort (f top) hft_gt hft_lt h2_ft
  -- (f) Unique `<₂`-pred of `top` is `L (n + 1)`
  have huniq_top : ∀ {u}, u < top → (rows 2 u top ↔ u = L (n + 1)) := by
    intro u hu
    refine ⟨fun h2 => ?_, fun h => h ▸ h2_top⟩
    rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
    · have hLtop : L (n + 1) ≤ top := hbase_ge.trans le_self_add
      rw [← T_mul_omega_eq_L_succ n] at huL hLtop
      exact absurd h2 (hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLtop)
    · rfl
    · rcases le_or_gt u base with hub | hbu
      · exact absurd (rows2_rows1 hR h2) (hI.no_rowOne_above hR hLu hub (lt_add_pos base coreBound_pos))
      · let a := u - base
        have hua : base + a = u := Ordinal.add_sub_cancel_of_le hbu.le
        have ha0 : 0 < a := by rw [← add_lt_add_iff_left base, add_zero, hua]; exact hbu
        have hac : a < coreBound := sub_lt_of_lt_add' hbu.le hu
        have hno := block_no_rowOne_above hR (fun ha hab hb => (hblk_m ha hab hb).1) ha0 hac le_rfl
        rw [hua] at hno
        exact absurd (rows2_rows1 hR h2) hno
  -- Assemble `Inner rows n (m + 1)`
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hLy hy_le
    rw [← htop_eq] at hy_le
    rcases le_or_gt y base with hyb | hby
    · rw [hI.targets_le hLy hyb]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩
      · rintro ⟨i, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
        · exact ⟨⟨i.val, hilt⟩, rfl⟩
        · exfalso
          have htop_le : top ≤ base := by rwa [htop_eq, ← hieq]
          exact (lt_add_pos base coreBound_pos).not_ge htop_le
    · rcases hy_le.eq_or_lt with rfl | hyt
      · exact iff_of_true h2_top ⟨⟨m, Nat.lt_succ_self m⟩, htop_eq⟩
      · refine iff_of_false (hnoShort y hby hyt) ?_
        rintro ⟨i, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
        · have hle : L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) ≤ base :=
            (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hilt) coreBound_pos.le)
          exact hby.not_ge hle
        · rw [hieq, ← htop_eq] at hyt
          exact (lt_irrefl _) hyt
  · intro i y hy
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
    · exact hI.no_rowOne_ep ⟨i.val, hilt⟩ hy
    · rw [hieq, ← htop_eq] at hy ⊢
      exact hno_rowOne_top hy
  · intro j a b ha hab hb
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hjlt | hjeq
    · exact hI.blk_shift ⟨j.val, hjlt⟩ ha hab hb
    · rw [hjeq]
      exact hblk_m ha hab hb
  · intro i u hu
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
    · exact hI.uniq_pred ⟨i.val, hilt⟩ hu
    · rw [hieq, ← htop_eq] at hu ⊢
      exact huniq_top hu
private theorem stage_succ (hR : presents (· ≤ 2) false rows) {n : ℕ}
    (ih : ∀ i ≤ n, Stage rows i) : Stage rows (n + 1) := by
  have hn : Stage rows n := ih n le_rfl
  -- Run the inner induction from `m = 0` up to `m = n + 1`
  have hInner : ∀ m ≤ n + 1, Inner rows n m := by
    intro m
    induction m with
    | zero => intro _; exact inner_zero n
    | succ k ihk =>
      intro hk
      exact inner_step hR ih (Nat.le_of_succ_le_succ hk) (ihk (Nat.le_of_succ_le hk))
  have hI : Inner rows n (n + 1) := hInner (n + 1) le_rfl
  have hreach : ∀ y, L (n + 1) ≤ y → rows 1 (L (n + 1)) y := fun y hy => by
    rw [← T_mul_omega_eq_L_succ n] at hy ⊢
    exact hn.wall.mul_omega_rowOne_all hR (coreBound_le_T n) hy
  -- No `<₂`-target of `L (n + 1)` above `T (n + 1)` via `RnSignedCovering313.linked`
  have hno_above : ∀ {y}, T (n + 1) < y → ¬ rows 2 (L (n + 1)) y := by
    intro y hy h2y
    have h2w : Alexander313.Wilken.PureRelations.R2 (L (n + 1)) y := by
      rwa [(RnWilken313.agree hR).2] at h2y
    let z : Fin (n + 1) → Ord := fun j => L (n + 1) + coreBound * ((j.val + 1 : ℕ) : Ord)
    let F : Finset Ord := insert (L (n + 1)) (Finset.univ.image z)
    have hF_lt : ∀ x ∈ F, x < y := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact (by rw [T_succ_eq]; exact le_self_add : L (n + 1) ≤ T (n + 1)).trans_lt hy
      · rcases Finset.mem_image.1 hx' with ⟨j, -, rfl⟩
        have hle : z j ≤ T (n + 1) := by
          rw [T_succ_eq]
          exact (add_le_add_iff_left _).2
            (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
        exact hle.trans_lt hy
    obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF_lt
    have hL_in : L (n + 1) ∈ F := Finset.mem_insert_self _ _
    have hz_in : ∀ j : Fin (n + 1), z j ∈ F := fun j =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    let u := f (L (n + 1))
    let t : Fin (n + 1) → Ord := fun j => f (z j)
    have hu_lt : u < L (n + 1) := hf_cov.1 _ hL_in
    have hu1 : rows 1 u (L (n + 1)) := by
      rw [(RnWilken313.agree hR).1]
      exact hf_link _ hL_in le_rfl (by rw [← (RnWilken313.agree hR).1]; exact rows2_rows1 hR h2y)
    have ht_mono : StrictMono t := fun i j hij =>
      hf_cov.2.2.1 _ (hz_in i) _ (hz_in j)
        ((add_lt_add_iff_left _).2
          (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hij) coreBound_pos))
    have hut0 : u < t 0 := hf_cov.2.2.1 _ hL_in _ (hz_in 0)
      (lt_add_pos _ (by simpa using coreBound_pos))
    have ht2 : ∀ j : Fin (n + 1), rows 2 u (t j) := fun j => by
      have hz2 : rows 2 (L (n + 1)) (z j) := by
        have hz_gt : L (n + 1) < z j :=
          lt_add_pos _ (mul_pos coreBound_pos (by exact_mod_cast Nat.succ_pos j.val))
        have hz_le : z j ≤ L (n + 1) + coreBound * ((n + 1 : ℕ) : Ord) :=
          (add_le_add_iff_left _).2
            (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) coreBound_pos.le)
        exact (hI.targets_le hz_gt hz_le).2 ⟨j, rfl⟩
      rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 _ hL_in _ (hz_in j) (by rwa [← (RnWilken313.agree hR).2])
    -- Locate `u` in a `T n`-block below `L (n + 1) = T n * ω`
    have hu_lt' : u < T n * ω := by rwa [T_mul_omega_eq_L_succ n]
    obtain ⟨k, hku, huk⟩ := exists_block_of_lt_mul_omega hu_lt'
    rcases hku.eq_or_lt with hku_eq | hku_lt
    · exact (hn.wall.mul_nat hR k u hku_eq.ge).2 (t 0) (hku_eq.symm ▸ hut0) (ht2 0)
    · let u' := u - T n * (k : Ord)
      have hu_eq : T n * (k : Ord) + u' = u := Ordinal.add_sub_cancel_of_le hku_lt.le
      have hu'_pos : 0 < u' := by rw [← add_lt_add_iff_left (T n * (k : Ord)), add_zero, hu_eq]; exact hku_lt
      have hu'_lt : u' < T n := by
        rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, ← mul_add_one, ← Nat.cast_succ]; exact huk
      -- Every `t j` lies in `(T n * k, T n * (k + 1)]`
      have ht_le : ∀ j : Fin (n + 1), t j ≤ T n * ((k + 1 : ℕ) : Ord) := fun j => by
        by_contra hgt
        exact (hn.wall.mul_nat hR (k + 1) u huk.le).2 (t j) (not_le.1 hgt) (ht2 j)
      let t' : Fin (n + 1) → Ord := fun j => t j - T n * (k : Ord)
      have ht'_eq : ∀ j, T n * (k : Ord) + t' j = t j := fun j =>
        Ordinal.add_sub_cancel_of_le (hku_lt.le.trans (hut0.le.trans (ht_mono.monotone (Fin.zero_le j))))
      have ht'_mono : StrictMono t' := fun i j hij => by
        rw [← add_lt_add_iff_left (T n * (k : Ord)), ht'_eq i, ht'_eq j]
        exact ht_mono hij
      have hu't0 : u' < t' 0 := by
        rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, ht'_eq 0]; exact hut0
      have ht'2 : ∀ j, rows 2 u' (t' j) := fun j => by
        have hle : u' ≤ t' j := hu't0.le.trans (ht'_mono.monotone (Fin.zero_le j))
        have hsh := hn.wall.mul_nat_shift hR k hu'_pos hle
        rw [hu_eq, ht'_eq j] at hsh
        exact hsh.2.1 (ht2 j)
      have hu'1 : rows 1 u' (T n + 1) := by
        have hstep_lt : T n * ((k + 1 : ℕ) : Ord) + 1 < L (n + 1) := by
          rw [← T_mul_omega_eq_L_succ n]
          have h1 : T n * ((k + 1 : ℕ) : Ord) + 1 ≤ T n * ((k + 2 : ℕ) : Ord) := by
            rw [Nat.cast_succ (k + 1), mul_add_one]
            exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 (T_pos n))
          exact h1.trans_lt (mul_nat_lt_mul_omega (T_pos n) (k + 2))
        have hu1_step : rows 1 u (T n * ((k + 1 : ℕ) : Ord) + 1) :=
          rows1_between hR (huk.le.trans (lt_add_one _).le) hstep_lt.le hu1
        have hsh := hn.wall.mul_nat_shift hR k hu'_pos (hu'_lt.le.trans (lt_add_one _).le)
        rw [hu_eq, show T n * (k : Ord) + (T n + 1) = T n * ((k + 1 : ℕ) : Ord) + 1 by
          rw [Nat.cast_succ, mul_add_one, add_assoc]] at hsh
        exact hsh.1.1 hu1_step
      exact hn.bound_targets hu'_lt.le hu'1 t' ht'_mono hu't0 ht'2
  -- Full `targets` characterization for `L (n + 1)`
  have htargets : ∀ {y}, L (n + 1) < y →
      (rows 2 (L (n + 1)) y ↔ ∃ i : Fin (n + 1), y = L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord)) := by
    intro y hy
    rcases le_or_gt y (T (n + 1)) with hyT | hTy
    · exact hI.targets_le hy (by rwa [T_succ_eq] at hyT)
    · refine iff_of_false (hno_above hTy) ?_
      rintro ⟨i, rfl⟩
      have hle : L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) ≤ T (n + 1) := by
        rw [T_succ_eq]
        exact (add_le_add_iff_left _).2
          (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
      exact hTy.not_ge hle
  -- `ShiftWall rows (T (n + 1))`
  have hwall : ShiftWall rows (T (n + 1)) := by
    intro u hu
    rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
    · have hLT : L (n + 1) ≤ T (n + 1) := by rw [T_succ_eq]; exact le_self_add
      refine ⟨fun p q hp hq => ?_, fun p hp => ?_⟩
      · have hLp : L (n + 1) ≤ p := hLT.trans hp.le
        have hLq : L (n + 1) ≤ q := hLT.trans hq.le
        rw [← T_mul_omega_eq_L_succ n] at huL hLp hLq
        exact hn.wall.mul_omega_const_lt hR (T_pos n) huL hLp hLq
      · have hLp : L (n + 1) ≤ p := hLT.trans hp.le
        rw [← T_mul_omega_eq_L_succ n] at huL hLp
        exact hn.wall.mul_omega_no_rowTwo_crossing hR (T_pos n) huL hLp
    · have hLT : L (n + 1) ≤ T (n + 1) := by rw [T_succ_eq]; exact le_self_add
      exact ⟨fun p q hp hq => iff_of_true (hreach p (hLT.trans hp.le)) (hreach q (hLT.trans hq.le)),
        fun p hp => hno_above hp⟩
    · have huB : u ≤ L (n + 1) + coreBound * ((n + 1 : ℕ) : Ord) := by rwa [← T_succ_eq]
      refine ⟨fun p q hp hq => ?_, fun p hp => ?_⟩
      · rw [T_succ_eq] at hp hq
        exact iff_of_false (hI.no_rowOne_above hR hLu huB hp) (hI.no_rowOne_above hR hLu huB hq)
      · rw [T_succ_eq] at hp
        exact fun r => hI.no_rowOne_above hR hLu huB hp (rows2_rows1 hR r)
  -- `bound_targets` for `Stage rows (n + 1)`
  have hbound : ∀ {u}, u ≤ T (n + 1) → rows 1 u (T (n + 1) + 1) →
      ∀ (t : Fin (n + 2) → Ord), StrictMono t → u < t 0 → ¬ (∀ j, rows 2 u (t j)) := by
    intro u hu hu1 t ht_mono hut0 ht2
    rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
    · have hu_lt' : u < T n * ω := by rwa [T_mul_omega_eq_L_succ n]
      obtain ⟨k, hku, huk⟩ := exists_block_of_lt_mul_omega hu_lt'
      rcases hku.eq_or_lt with rfl | hku_lt
      · exact (hn.wall.mul_nat hR k (T n * (k : Ord)) le_rfl).2 (t 0) hut0 (ht2 0)
      · let u' := u - T n * (k : Ord)
        have hu_eq : T n * (k : Ord) + u' = u := Ordinal.add_sub_cancel_of_le hku_lt.le
        have hu'_pos : 0 < u' := by rw [← add_lt_add_iff_left (T n * (k : Ord)), add_zero, hu_eq]; exact hku_lt
        have hu'_lt : u' < T n := by
          rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, ← mul_add_one, ← Nat.cast_succ]; exact huk
        let t' : Fin (n + 1) → Ord := fun j => t j.castSucc - T n * (k : Ord)
        have ht'_eq : ∀ j : Fin (n + 1), T n * (k : Ord) + t' j = t j.castSucc := fun j =>
          Ordinal.add_sub_cancel_of_le
            (hku_lt.le.trans (hut0.le.trans (ht_mono.monotone (Fin.zero_le _))))
        have ht'_mono : StrictMono t' := fun i j hij => by
          rw [← add_lt_add_iff_left (T n * (k : Ord)), ht'_eq i, ht'_eq j]
          exact ht_mono (Fin.castSucc_lt_castSucc_iff.2 hij)
        have hu't0 : u' < t' 0 := by
          rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, ht'_eq 0]; exact hut0
        have ht'2 : ∀ j : Fin (n + 1), rows 2 u' (t' j) := fun j => by
          have hle : u' ≤ t' j := hu't0.le.trans (ht'_mono.monotone (Fin.zero_le j))
          have hsh := hn.wall.mul_nat_shift hR k hu'_pos hle
          rw [hu_eq, ht'_eq j] at hsh
          exact hsh.2.1 (ht2 j.castSucc)
        have hu'1 : rows 1 u' (T n + 1) := by
          have hstep_le : T n * ((k + 1 : ℕ) : Ord) + 1 ≤ T (n + 1) + 1 := by
            have h1 : T n * ((k + 1 : ℕ) : Ord) + 1 ≤ L (n + 1) := by
              rw [← T_mul_omega_eq_L_succ n]
              have h2 : T n * ((k + 1 : ℕ) : Ord) + 1 ≤ T n * ((k + 2 : ℕ) : Ord) := by
                rw [Nat.cast_succ (k + 1), mul_add_one]
                exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 (T_pos n))
              exact h2.trans (mul_nat_lt_mul_omega (T_pos n) (k + 2)).le
            exact h1.trans ((by rw [T_succ_eq]; exact le_self_add : L (n + 1) ≤ T (n + 1)).trans (lt_add_one _).le)
          have hu1_step : rows 1 u (T n * ((k + 1 : ℕ) : Ord) + 1) :=
            rows1_between hR (huk.le.trans (lt_add_one _).le) hstep_le hu1
          have hsh := hn.wall.mul_nat_shift hR k hu'_pos (hu'_lt.le.trans (lt_add_one _).le)
          rw [hu_eq, show T n * (k : Ord) + (T n + 1) = T n * ((k + 1 : ℕ) : Ord) + 1 by
            rw [Nat.cast_succ, mul_add_one, add_assoc]] at hsh
          exact hsh.1.1 hu1_step
        exact hn.bound_targets hu'_lt.le hu'1 t' ht'_mono hu't0 ht'2
    · -- `u = L (n + 1)`: pigeonhole `Fin (n + 2) → Fin (n + 1)`
      have hex : ∀ j : Fin (n + 2), ∃ i : Fin (n + 1),
          t j = L (n + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) := fun j =>
        (htargets (hut0.trans_le (ht_mono.monotone (Fin.zero_le j)))).1 (ht2 j)
      choose idx hidx using hex
      have hinj : Function.Injective idx := fun j1 j2 h => by
        apply ht_mono.injective
        rw [hidx j1, hidx j2, h]
      have hcard := Fintype.card_le_of_injective idx hinj
      simp at hcard
    · exact hI.no_rowOne_above hR hLu (by rwa [← T_succ_eq]) (by rw [← T_succ_eq]; exact lt_add_one _) hu1
  exact ⟨hwall, hreach, htargets, hI.no_rowOne_ep, hI.blk_shift, hI.uniq_pred, hbound⟩

private theorem stage_all (hR : presents (· ≤ 2) false rows) : ∀ n : ℕ, Stage rows n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact stage_zero hR
    | succ k => exact stage_succ hR (fun i hi => ih i (Nat.lt_succ_of_le hi))

/-- **Global `ShiftWall` at every finite-power wall `T n = coreBound * (ω^n + n)`.** -/
theorem T_shiftWall (hR : presents (· ≤ 2) false rows) (n : ℕ) : ShiftWall rows (T n) :=
  (stage_all hR n).wall

/-- **Global shift isomorphism past `T n`:** for every `n : ℕ` and `0 < a ≤ b`,
`rows r (T n + a) (T n + b) ↔ rows r a b` (`r = 1, 2`). -/
theorem T_shift (hR : presents (· ≤ 2) false rows) (n : ℕ) {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (T n + a) (T n + b) ↔ rows 1 a b) ∧ (rows 2 (T n + a) (T n + b) ↔ rows 2 a b) :=
  (T_shiftWall hR n).shift hR ha hab

/-- **Full `<₁`-reach from every `L n = coreBound * ω^n`:**
`∀ y ≥ coreBound * ω ^ n, rows 1 (coreBound * ω ^ n) y`. -/
theorem L_rowOne_all (hR : presents (· ≤ 2) false rows) (n : ℕ) {y : Ord}
    (hy : coreBound * ω ^ (n : Ord) ≤ y) :
    rows 1 (coreBound * ω ^ (n : Ord)) y :=
  (stage_all hR n).reach_all y hy

/-- **Exact `n`-branch `<₂`-fork at `coreBound * ω^n` (unconditional in pure `R₂`):**
for every `n : ℕ` and `y > coreBound * ω ^ n`,
`rows 2 (coreBound * ω ^ n) y ↔ ∃ i : Fin n, y = coreBound * (ω ^ n + (i.val + 1))`. -/
theorem L_rowTwo_targets_iff (hR : presents (· ≤ 2) false rows) (n : ℕ) {y : Ord}
    (hy : coreBound * ω ^ (n : Ord) < y) :
    rows 2 (coreBound * ω ^ (n : Ord)) y ↔
      ∃ i : Fin n, y = coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord)) := by
  simpa [L, mul_add] using (stage_all hR n).targets hy

/-- Every branch target `coreBound * (ω ^ n + (i + 1))` (`i : Fin n`) is a proper `<₂`-target
of `coreBound * ω ^ n`. -/
theorem L_rowTwo_branch (hR : presents (· ≤ 2) false rows) (n : ℕ) (i : Fin n) :
    rows 2 (coreBound * ω ^ (n : Ord)) (coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord))) := by
  have hlt : coreBound * ω ^ (n : Ord) < coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord)) := by
    rw [mul_add]
    exact lt_add_pos _ (mul_pos coreBound_pos (by exact_mod_cast Nat.succ_pos i.val))
  exact (L_rowTwo_targets_iff hR n hlt).2 ⟨i, rfl⟩

/-- **Unique `<₂`-predecessor of each branch target:** for every `n : ℕ`, `i : Fin n`, and
`u < coreBound * (ω ^ n + (i + 1))`, `rows 2 u (coreBound * (ω ^ n + (i + 1))) ↔ u = coreBound * ω ^ n`. -/
theorem L_target_unique_pred (hR : presents (· ≤ 2) false rows) (n : ℕ) (i : Fin n) {u : Ord}
    (hu : u < coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord))) :
    rows 2 u (coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord))) ↔ u = coreBound * ω ^ (n : Ord) := by
  simpa [L, mul_add] using (stage_all hR n).unique_pred i (by simpa [L, mul_add] using hu)

/-- **No proper `<₁`-successor of any branch target:** for every `n : ℕ`, `i : Fin n`, and
`y > coreBound * (ω ^ n + (i + 1))`, `¬ rows 1 (coreBound * (ω ^ n + (i + 1))) y`. -/
theorem L_target_not_rowOne (hR : presents (· ≤ 2) false rows) (n : ℕ) (i : Fin n) {y : Ord}
    (hy : coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord)) < y) :
    ¬ rows 1 (coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord))) y := by
  simpa [L, mul_add] using (stage_all hR n).no_rowOne_endpoint i (by simpa [L, mul_add] using hy)

/-! ### 4. Limit at `coreBound * ω ^ ω` and Pure-`R₃` transfer (Lineages II-7) -/

/-- `coreBound * ω ^ ω` has no proper `<₂`-predecessors in any pure-`R₂` presentation. -/
theorem no_rowTwo_pred_coreBound_mul_omega_pow_omega (hR : presents (· ≤ 2) false rows)
    {x : Ord} (hx : x < coreBound * ω ^ ω) :
    ¬ rows 2 x (coreBound * ω ^ ω) := by
  obtain ⟨n, hn⟩ := exists_T_gt_of_lt_omega_pow_omega hx
  exact (T_shiftWall hR n x hn.le).2 _ (T_lt_mul_omega_pow_omega n)

private theorem T_lt_of_cofinal_rowTwo :
    ∀ (n : ℕ) {y : Ord}, 0 < y → (∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) → T n < y
  | 0, y, hy0, hcof => coreBound_lt_of_cofinal_rowTwo hy0 hcof
  | n + 1, y, hy0, hcof => by
    by_contra hle
    have hyT : y ≤ T (n + 1) := not_lt.1 hle
    rcases lt_trichotomy y (L (n + 1)) with hyL | rfl | hLy
    · have hyL' : y < T n * ω := by rwa [T_mul_omega_eq_L_succ n]
      have hex : ∃ k : ℕ, y ≤ T n * ((k + 1 : ℕ) : Ord) := by
        obtain ⟨k, -, hk⟩ := exists_block_of_lt_mul_omega hyL'
        exact ⟨k, hk.le⟩
      let k := Nat.find hex
      have hk_le : y ≤ T n * ((k + 1 : ℕ) : Ord) := Nat.find_spec hex
      cases hk_eq : k with
      | zero =>
        rw [hk_eq] at hk_le
        simp only [zero_add, Nat.cast_one, mul_one] at hk_le
        exact (T_lt_of_cofinal_rowTwo n hy0 hcof).not_ge hk_le
      | succ m =>
        have hm_lt : T n * ((m + 1 : ℕ) : Ord) < y :=
          not_le.1 (Nat.find_min hex (show m < Nat.find hex by
            change m < k; rw [hk_eq]; exact Nat.lt_succ_self m))
        rw [hk_eq] at hk_le
        let b := y - T n * ((m + 1 : ℕ) : Ord)
        have hyb : T n * ((m + 1 : ℕ) : Ord) + b = y := Ordinal.add_sub_cancel_of_le hm_lt.le
        have hb0 : 0 < b := by
          rw [← add_lt_add_iff_left (T n * ((m + 1 : ℕ) : Ord)), add_zero, hyb]; exact hm_lt
        have hbT : b ≤ T n := by
          rw [← add_le_add_iff_left (T n * ((m + 1 : ℕ) : Ord)), hyb, ← mul_add_one, ← Nat.cast_succ]
          exact hk_le
        have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
          intro q hqb
          have hqlt : T n * ((m + 1 : ℕ) : Ord) + q < y := by
            rw [← hyb]; exact (add_lt_add_iff_left _).2 hqb
          obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (T n * ((m + 1 : ℕ) : Ord) + q) hqlt
          let a := x - T n * ((m + 1 : ℕ) : Ord)
          have hxa : T n * ((m + 1 : ℕ) : Ord) + a = x :=
            Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
          have hqa : q < a := by
            rw [← add_lt_add_iff_left (T n * ((m + 1 : ℕ) : Ord)), hxa]; exact hxgt
          have hab : a < b := by
            rw [← add_lt_add_iff_left (T n * ((m + 1 : ℕ) : Ord)), hxa, hyb]; exact hxlt
          have ha0 : 0 < a := lt_of_le_of_lt zero_le hqa
          rw [← hxa, ← hyb] at hx2
          exact ⟨a, hqa, hab, ((T_shiftWall S2_presents n).mul_nat_shift S2_presents (m + 1) ha0 hab.le).2.1 hx2⟩
        exact (T_lt_of_cofinal_rowTwo n hb0 hbcof).not_ge hbT
    · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 (L_pos (n + 1))
      rw [← T_mul_omega_eq_L_succ n] at hxlt hx2
      exact (T_shiftWall S2_presents n).mul_omega_no_rowTwo_crossing S2_presents (T_pos n) hxlt le_rfl hx2
    · rw [T_succ_eq] at hyT
      rcases decompose_blocks (n + 1) hLy hyT with ⟨j, rfl⟩ | ⟨j, b, hb0, hbc, rfl⟩
      · obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (L (n + 1)) hLy
        have hEq := ((stage_all S2_presents (n + 1)).unique_pred j hxlt).1 hx2
        exact hxgt.ne' hEq
      · let B := L (n + 1) + coreBound * (j.val : Ord)
        have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
          intro q hqb
          have hqlt : B + q < B + b := (add_lt_add_iff_left B).2 hqb
          obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (B + q) hqlt
          let a := x - B
          have hxa : B + a = x := Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
          have hqa : q < a := by rw [← add_lt_add_iff_left B, hxa]; exact hxgt
          have hab : a < b := by rw [← add_lt_add_iff_left B, hxa]; exact hxlt
          have ha0 : 0 < a := lt_of_le_of_lt zero_le hqa
          rw [← hxa] at hx2
          exact ⟨a, hqa, hab, ((stage_all S2_presents (n + 1)).block_shift j ha0 hab.le hbc).2.1 hx2⟩
        exact (coreBound_lt_of_cofinal_rowTwo hb0 hbcof).not_ge hbc.le

/-- **Pure-`R₂` bound past `coreBound * ω ^ ω`:** every `y > 0` with cofinal `<₂`-predecessors
in canonical pure `R₂` (`S2`) satisfies `coreBound * ω ^ ω < y`. -/
theorem coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound * ω ^ ω < y := by
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
  · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 hy0
    exact no_rowTwo_pred_coreBound_mul_omega_pow_omega S2_presents hxlt hx2
  · obtain ⟨n, hn⟩ := exists_T_gt_of_lt_omega_pow_omega hlt
    exact (T_lt_of_cofinal_rowTwo n hy0 hcof).not_ge hn.le

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * ω ^ ω` (Lineages II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * ω ^ ω < a`. -/
theorem coreBound_mul_omega_pow_omega_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * ω ^ ω < a := by
  have hge : Order.succ (coreBound * ω ^ ω) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt
      ((coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact Order.succ_le_iff.1 hge

/-- No `<₃`-target lies at or below `Order.succ (coreBound * ω ^ ω)`. -/
theorem rowTargets3_above_coreBound_mul_omega_pow_omega {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (coreBound * ω ^ ω)) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_mul_omega_pow_omega_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * ω ^ ω)` (Lineages II-7):**
in every pure-`R₃` presentation `R`, rows `0, 1, 2` agree with canonical pure `R₂` (`S2`) at every
target `b ≤ Order.succ (coreBound * ω ^ ω)`. -/
theorem agreement_through_coreBound_mul_omega_pow_omega {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (coreBound * ω ^ ω) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound_mul_omega_pow_omega hR)

/-- **All beyond-core `n`-branch `<₂`-forks hold in every pure-`R₃` presentation (II-7):**
for every `n : ℕ` and `i : Fin n`,
`R 2 (coreBound * ω ^ n) (coreBound * (ω ^ n + (i.val + 1)))`. -/
theorem fork_pairs_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (n : ℕ) (i : Fin n) :
    R 2 (coreBound * ω ^ (n : Ord)) (coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord))) := by
  have hle : coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord)) ≤
      Order.succ (coreBound * ω ^ ω) := by
    have hT : coreBound * (ω ^ (n : Ord) + ((i.val + 1 : ℕ) : Ord)) ≤ T n := by
      cases n with
      | zero => exact i.elim0
      | succ k =>
        rw [T_succ_eq, L_succ_eq, mul_add]
        exact (add_le_add_iff_left _).2
          (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
    exact (hT.trans (T_lt_mul_omega_pow_omega n).le).trans (Order.le_succ _)
  exact (agreement_through_coreBound_mul_omega_pow_omega hR _ hle 2 le_rfl _).2
    (L_rowTwo_branch S2_presents n i)

end LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega

#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.ShiftWall.shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.ShiftWall.add
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.ShiftWall.mul_nat
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.ShiftWall.mul_omega_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.ShiftWall.noShort_above
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.T_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.T_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.L_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.L_rowTwo_targets_iff
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.L_rowTwo_branch
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.L_target_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.L_target_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.no_rowTwo_pred_coreBound_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.coreBound_mul_omega_pow_omega_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.rowTargets3_above_coreBound_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.agreement_through_coreBound_mul_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega.fork_pairs_in_R3
