import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3PureBlockReduction
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import R1Calculator.Correctness

/-!
# Walls3IsoCoreAnatomy: General `row_between_N`, Unconditional `IsoCoreN` Limit Dichotomy, Root-Rebased Negative Witnesses, and 4-Point Pure-Block Classification

Advances Queue Target 2 (`WALLS3`: `HardWallConverseN 3`, components 1, 3, 6, 9) in `ROADMAP.md`:

1. **General Higher-Row Betweenness (`row_between_N`):**
   For any presentation `presents allowed additive rows`, any `k ≥ 2` with `allowed k` and
   `allowed (k - 1)`, and `a ≤ b ≤ c`:
   `rows k a c → rows (k - 1) b c → rows k a b`.
   In particular, in pure `R_n`, if `a ≤ b ≤ c` and `rows n b c`, then `rows k a b ↔ rows k a c`
   for every `1 ≤ k ≤ n`.

2. **Unconditional `IsoCoreN` Closure & Complete Limit-Ordinal Dichotomy at `leastOutsideIsoCore`:**
   - `zero_mem_isoCoreN`, `succ_mem_isoCoreN`, `hardWall_add_mem_isoCoreN`,
     `hardWall_mul_nat_mem_isoCoreN`.
   - `leastOutside_isSuccLimit`: the least ordinal `α₀` outside `IsoCoreN rows n` is always a
     limit ordinal (`Order.IsSuccLimit α₀`).
   - `min1_iff_isLimitOfHardWalls_of_isSuccLimit`: for EVERY limit ordinal `α`, unconditionally
     `Min1 (rows 1) α ↔ IsLimitOfHardWalls rows α`.
   - `leastOutside_dichotomy`: without assuming `IsLimitOfHardWalls rows α₀`, either:
     (a) `Min1 (rows 1) α₀ ∧ IsLimitOfHardWalls rows α₀ ∧ ¬ HardWall rows α₀ ∧
          Ordinal.IsPrincipal (· + ·) α₀ ∧ ∀ y ∈ [α₀, α₀ * ω), y ∉ IsoCoreN rows n`, or
     (b) `root (rows 1) α₀ < α₀`, `root (rows 1) α₀ ∈ IsoCoreN rows n`,
         `IsLimitOfHardWalls rows (root (rows 1) α₀)`, `rows 1 (root (rows 1) α₀) α₀`,
         no hard wall lies in `[root (rows 1) α₀, α₀)`, and `∃ H, IsLh (rows 1) (root (rows 1) α₀) H ∧ α₀ ≤ H`.
   - `leastNonPosWall_sup_desert_of_not_mem_isoCoreN`: for any `IsLeastNonPosWall rows n H₀`
     with `δ := prevWallSup rows H₀`, if `δ ∉ IsoCoreN rows n`, then `IsoCoreN rows n` is
     completely disjoint from `[δ, δ * ω)`.
   - `leastOutside_le_leastNonPosWall` and `leastOutside_isLeastNonPosWall_of_hardWall`.

3. **Exact Root-Rebased Interior Negative-Edge Witness Theorem:**
   For every `level ≥ 1`, every `IsLeastNonPosWall rows level H₀`, every pure-block signed table
   `(m', T', w')` starting at `prevWallSup rows H₀`, and EVERY `u` satisfying `posPart T'` with
   `u (Fin.last m') < H₀`, there exists an interior pair `0 < i < j` and `r : Fin level` such
   that `¬ rows (r.val + 1) (w' i) (w' j)` yet `rows (r.val + 1) (u i) (u j)`.

4. **Exact 15-Profile Classification of 4-Point Pure-Block Signed Tables in `WALLS3` (`R_3`):**
   Using `row_between_N`, `rowOne_between`, transitivity, the `R 3`-edge requirement, and the
   interior negative-edge requirement, eliminates 49 of the 64 interior `(1,2),(1,3),(2,3)` level
   profiles unconditionally, leaving an explicit 15-element set of surviving 4-point profiles.

5. **`R1Calculator` `< ε₀` Verification (`by decide`):**
   Verifies 4-point `R₁` pure-block realizations at `ω³` and `ω^ω`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreAnatomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnKappaIndex
  (Wall Min1 IsLh BoundedReach root root_mem root_le root_min exists_isLh wall_of_isLh)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3PureBlockReduction
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma rows_down_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows)
    {k j : ℕ} (hkl : k ≤ level) (hjk : j ≤ k) {a b : O}
    (h : rows k a b) : rows j a b :=
  Proofs.N61.presented_row_down hR (hjk.trans hkl) hkl hjk h

private lemma rows_trans_pres {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    {a b c : O} (hab : rows k a b) (hbc : rows k b c) : rows k a c := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hab' := (hR.2 k hk0 hkl a b).1 hab
  have hbc' := (hR.2 k hk0 hkl b c).1 hbc
  refine (hR.2 k hk0 hkl a c).2 ⟨hab'.1.trans hbc'.1, ?_⟩
  intro blocks hbl n p hp v hv
  have hv_b : ∀ i < n, v i < b := fun i hi => (hv i hi).trans_le hab'.1
  exact (hab'.2 blocks hbl n p hp v hv).trans (hbc'.2 blocks hbl n p hp v hv_b)

/-! ### 1. General Pure-`R_n` Higher-Row Betweenness (`row_between_N`) -/

section RowBetween

/-- **General higher-row betweenness (`row_between_N`):**
In any presentation `presents allowed additive rows`, for any `k ≥ 2` with `allowed k` and
`allowed (k - 1)`, if `a ≤ b ≤ c`, `rows k a c`, and `rows (k - 1) b c`, then `rows k a b`. -/
theorem row_between_N {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : allowed k) (hk1 : allowed (k - 1))
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c)
    (hac : rows k a c) (hbc_row : rows (k - 1) b c) :
    rows k a b := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hac' := (hR.2 k hk_pos hk a c).1 hac
  have hbc' := (hR.2 (k - 1) hk1_pos hk1 b c).1 hbc_row
  refine (hR.2 k hk_pos hk a b).2 ⟨hab, ?_⟩
  intro blocks hbl n p hp v hv
  cases blocks with
  | nil =>
    exact Iff.rfl
  | cons m ks =>
    have hks_le : ks.length ≤ k - 1 := by
      simp only [List.length_cons] at hbl; omega
    have hscope : p.inScope (ks.sum + (m + n)) := by
      have hsum : (m :: ks).sum + n = ks.sum + (m + n) := by
        simp only [List.sum_cons]; omega
      rwa [← hsum]
    constructor
    · rintro ⟨x, hx_lt, hnsig⟩
      refine ⟨x, fun i => (hx_lt i).trans_le hab, ?_⟩
      let v' : ℕ → O := fun i => if h : i < m then x ⟨i, h⟩ else v (i - m)
      have hv'_a : ∀ i < m + n, v' i < a := by
        intro i hi
        by_cases hm : i < m
        · simp only [v', hm, ↓reduceDIte]; exact hx_lt ⟨i, hm⟩
        · simp only [v', hm, ↓reduceDIte]; exact hv (i - m) (by omega)
      have hv'_b : ∀ i < m + n, v' i < b := fun i hi => (hv'_a i hi).trans_le hab
      have h1 : sigma rows allowed additive a p ks v' ↔ sigma rows allowed additive c p ks v' :=
        hac'.2 ks (hks_le.trans (Nat.sub_le k 1)) (m + n) p hscope v' hv'_a
      have h2 : sigma rows allowed additive b p ks v' ↔ sigma rows allowed additive c p ks v' :=
        hbc'.2 ks hks_le (m + n) p hscope v' hv'_b
      intro hsb
      exact hnsig (h1.mpr (h2.mp hsb))
    · rintro ⟨x, hx_lt, hnsig⟩
      let v' : ℕ → O := fun i => if h : i < m then x ⟨i, h⟩ else v (i - m)
      have hv'_b : ∀ i < m + n, v' i < b := by
        intro i hi
        by_cases hm : i < m
        · simp only [v', hm, ↓reduceDIte]; exact hx_lt ⟨i, hm⟩
        · simp only [v', hm, ↓reduceDIte]; exact (hv (i - m) (by omega)).trans_le hab
      have h2 : sigma rows allowed additive b p ks v' ↔ sigma rows allowed additive c p ks v' :=
        hbc'.2 ks hks_le (m + n) p hscope v' hv'_b
      have hsc : sigma rows allowed additive c p (m :: ks) v :=
        ⟨x, fun i => (hx_lt i).trans_le hbc, fun h => hnsig (h2.mpr h)⟩
      exact (hac'.2 (m :: ks) hbl n p hp v hv).mpr hsc

theorem row2_between_of_row1 {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 2 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 2 a c) (hbc1 : rows 1 b c) :
    rows 2 a b :=
  row_between_N hR (by decide) hl (by omega) hab hbc hac hbc1

theorem row3_between_of_row2 {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 3 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 3 a c) (hbc2 : rows 2 b c) :
    rows 3 a b :=
  row_between_N hR (by decide) hl (by omega) hab hbc hac hbc2

/-- If `a ≤ b ≤ c` and `rows level b c`, then `rows k a b ↔ rows k a c` for all `1 ≤ k ≤ level`. -/
theorem row_between_iff_of_top {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (htop : rows level b c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) :
    rows k a b ↔ rows k a c := by
  constructor
  · intro h
    exact rows_trans_pres hR hk1 hkl h (rows_down_pres hR le_rfl hkl htop)
  · intro hac
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · exact Proofs.N61.rowOne_between hR hl hab hbc hac
    · exact row_between_N hR hk2 hkl (by omega) hab hbc hac
        (rows_down_pres hR le_rfl (by omega) htop)

end RowBetween

/-! ### 2. Unconditional `IsoCoreN` Closure & Complete Limit-Ordinal Dichotomy -/

section IsoCoreAnatomy

variable {rows : Rows} {n : ℕ}

/-- `0` always lies in `IsoCoreN rows n`, witnessed by `{0}`. -/
theorem zero_mem_isoCoreN : (0 : O) ∈ IsoCoreN rows n :=
  ⟨{0}, Finset.mem_singleton_self 0, fun f _ x hx => by
    rw [Finset.mem_singleton.mp hx]; exact zero_le⟩

/-- `IsoCoreN rows n` is unconditionally closed under successor `β ↦ β + 1`. -/
theorem succ_mem_isoCoreN {β : O} (hβ : β ∈ IsoCoreN rows n) :
    β + 1 ∈ IsoCoreN rows n := by
  obtain ⟨U, hβU, hU⟩ := hβ
  refine ⟨insert (β + 1) U, Finset.mem_insert_self _ _, fun f hf x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have hβ_le : β ≤ f β := hU f (hf.mono (Finset.subset_insert _ _)) β hβU
    have hlt : f β < f (β + 1) :=
      hf.1 β (Finset.mem_insert_of_mem hβU) (β + 1) (Finset.mem_insert_self _ _) (lt_add_one β)
    exact Order.add_one_le_of_lt (hβ_le.trans_lt hlt)
  · exact hU f (hf.mono (Finset.subset_insert _ _)) x hxU

/-- Hard-wall shift closure of `IsominimalN` without requiring `0 ∉ U`. -/
private theorem isominimalN_shift_union_of_hardWall_any
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H)
    {V U : Finset O} (hV : IsominimalN rows n V) (hHV : H ∈ V)
    (hU : IsominimalN rows n U) :
    IsominimalN rows n (V ∪ U.image (H + ·)) := by
  let W : Finset O := V ∪ U.image (H + ·)
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hH_le : H ≤ f H := hfV H hHV
  have hH_le_fHu : ∀ u ∈ U, H ≤ f (H + u) := by
    intro u hu
    rcases eq_zero_or_pos u with rfl | hu0
    · simpa using hH_le
    · have hlt : H < H + u := lt_add_of_pos_right H hu0
      have hmem : H + u ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) hu)
      exact (hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + u) hmem hlt)).le
  let g : O → O := fun u => f (H + u) - H
  have hg_eq : ∀ u ∈ U, H + g u = f (H + u) :=
    fun u hu => Ordinal.add_sub_cancel_of_le (hH_le_fHu u hu)
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hflt : f (H + x) < f (H + y) :=
        hf.1 (H + x) hHx (H + y) hHy ((add_lt_add_iff_left H).mpr hxy)
      rw [← hg_eq x hx, ← hg_eq y hy] at hflt
      exact (add_lt_add_iff_left H).mp hflt
    · intro x hx y hy k hk1 hkn hr
      have hxy : x ≤ y := rows_le_pres hR hkn hr
      have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hx)
      have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hy)
      have hHr : rows k (H + x) (H + y) :=
        (shift_iff_N hR hn hHW y x hxy k hk1 hkn).mpr hr
      have hfr : rows k (f (H + x)) (f (H + y)) := hf.2 (H + x) hHx (H + y) hHy k hk1 hkn hHr
      rw [← hg_eq x hx, ← hg_eq y hy] at hfr
      have hg_le : g x ≤ g y :=
        (add_le_add_iff_left H).mp (rows_le_pres hR hkn hfr)
      exact (shift_iff_N hR hn hHW (g y) (g x) hg_le k hk1 hkn).mp hfr
  have hg_ge : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro x hx
  rcases Finset.mem_union.mp hx with hxV | hxImg
  · exact hfV x hxV
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxImg
    rw [← hg_eq u hu]
    exact (add_le_add_iff_left H).mpr (hg_ge u hu)

/-- `IsoCoreN rows n` is closed under adding any `x ∈ IsoCoreN` above a hard wall `H ∈ IsoCoreN`. -/
theorem hardWall_add_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H x : O} (hHW : HardWall rows H) (hH : H ∈ IsoCoreN rows n) (hx : x ∈ IsoCoreN rows n) :
    H + x ∈ IsoCoreN rows n := by
  obtain ⟨V, hHV, hV⟩ := hH
  obtain ⟨U, hxU, hU⟩ := hx
  exact ⟨V ∪ U.image (H + ·),
    Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) hxU),
    isominimalN_shift_union_of_hardWall_any hR hn hHW hV hHV hU⟩

/-- `IsoCoreN rows n` is closed under right-multiplication of hard walls by finite naturals. -/
theorem hardWall_mul_nat_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H) (hH : H ∈ IsoCoreN rows n) :
    ∀ k : ℕ, H * (k : O) ∈ IsoCoreN rows n
  | 0 => by simpa using zero_mem_isoCoreN
  | k + 1 => by
    have hEq : H * ((k + 1 : ℕ) : O) = H * (k : O) + H := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [hEq]
    exact hardWall_add_mem_isoCoreN hR hn (hardWall_mul_nat hR hn hHW k)
      (hardWall_mul_nat_mem_isoCoreN hR hn hHW hH k) hH

/-- The least ordinal `α₀` outside `IsoCoreN rows n` is always a limit ordinal (`0 < α₀`,
`Order.IsSuccLimit α₀`). -/
theorem leastOutside_isSuccLimit
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n) :
    Order.IsSuccLimit α₀ := by
  have hne0 : α₀ ≠ 0 := fun h => hnot (h ▸ zero_mem_isoCoreN)
  refine ⟨fun hmin => hne0 (le_antisymm (hmin (zero_le : 0 ≤ α₀)) zero_le), ?_⟩
  intro β hβ
  have hβ_lt : β < α₀ := hβ.lt
  have hsucc : β + 1 = α₀ :=
    le_antisymm (by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hβ_lt)
      (not_lt.mp fun h => hβ.2 (lt_add_one β) h)
  exact hnot (hsucc ▸ succ_mem_isoCoreN (hbelow β hβ_lt))

/-- **Unconditional characterization of `Min1` at limit ordinals:**
In any pure `R_n` (`1 ≤ n`), for EVERY limit ordinal `α`,
`Min1 (rows 1) α ↔ IsLimitOfHardWalls rows α`. -/
theorem min1_iff_isLimitOfHardWalls_of_isSuccLimit
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α : O} (hlim : Order.IsSuccLimit α) :
    Min1 (rows 1) α ↔ IsLimitOfHardWalls rows α := by
  constructor
  · intro hmin1
    have hα0 : 0 < α := lt_of_le_of_ne zero_le (Ne.symm fun h0 =>
      hlim.ne_bot (by simpa [Ordinal.bot_eq_zero] using h0))
    refine ⟨hα0, fun γ hγ => ?_⟩
    have hγ1 : γ + 1 < α := by
      have hsucc := hlim.succ_lt hγ
      simpa [Order.succ_eq_add_one] using hsucc
    let L := lawsN hn hR
    let hC := closedN hn hR
    let κ : O := root (rows 1) (γ + 1)
    have hκ_le : κ ≤ γ + 1 := root_le L (γ + 1)
    have hκ_lt : κ < α := hκ_le.trans_lt hγ1
    have hκ_min : Min1 (rows 1) κ := root_min L (γ + 1)
    have hκ_mem : rows 1 κ (γ + 1) := root_mem L (γ + 1)
    have hnot_reach : ¬ rows 1 κ α := hmin1 κ hκ_lt
    have hb : BoundedReach (rows 1) κ := ⟨α, hκ_lt, hnot_reach⟩
    obtain ⟨H, hH_lh⟩ := exists_isLh L hC hb
    have hHW : HardWall rows H := wall_of_isLh L hκ_min hH_lh
    have hγH : γ < H := (lt_add_one γ).trans_le (hH_lh.2 hκ_mem)
    have hHα : H < α := by
      by_contra hge
      push Not at hge
      exact hnot_reach (Proofs.N61.rowOne_between hR hn hκ_lt.le hge hH_lh.1)
    exact ⟨H, hγH, hHα, hHW⟩
  · intro hlimW u hu hr
    obtain ⟨H, huH, hHα, hHW⟩ := hlimW.2 u hu
    exact hHW u huH.le α hHα hr

/-- Helper: for an additively principal ordinal `α₀`, every `H < α₀` and `d < α₀ * ω` satisfy
`H + d < α₀ + d`. -/
private lemma add_lt_add_right_of_principal_mul_omega
    {α₀ H d : O} (hP : Ordinal.IsPrincipal (· + ·) α₀) (hH : H < α₀) (hd : d < α₀ * ω) :
    H + d < α₀ + d := by
  have hα0 : 0 < α₀ := (zero_le : 0 ≤ H).trans_lt hH
  have hN := Ordinal.isNormal_mul_right hα0
  have hsup : α₀ * ω = ⨆ k : ℕ, α₀ * (k : O) := by
    rw [← Ordinal.iSup_natCast]
    exact hN.map_iSup ⟨ω, by rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
  rw [hsup] at hd
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hd
  clear hd
  have hmul_comm_one : ∀ m : ℕ, α₀ * ((m + 1 : ℕ) : O) = α₀ + α₀ * (m : O) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 : α₀ * ((m + 1 + 1 : ℕ) : O) = α₀ * ((m + 1 : ℕ) : O) + α₀ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have h2 : α₀ * ((m + 1 : ℕ) : O) = α₀ * (m : O) + α₀ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [h1, ihm, add_assoc, ← h2, ihm]
  revert d
  induction k with
  | zero =>
    intro d hd
    simp only [Nat.cast_zero, mul_zero] at hd
    exact absurd hd (not_lt_of_ge (zero_le : 0 ≤ d))
  | succ k ih =>
    intro d hd
    rcases lt_or_ge d α₀ with hdα | hαd
    · exact (hP hH hdα).trans_le le_self_add
    · have hHα : H + α₀ = α₀ := (Ordinal.isPrincipal_add_iff_add_left_eq_self.1 hP) H hH
      let d' : O := d - α₀
      have hd_eq : α₀ + d' = d := Ordinal.add_sub_cancel_of_le hαd
      have hd'_lt : d' < α₀ * (k : O) := by
        rw [hmul_comm_one k, ← hd_eq] at hd
        exact (add_lt_add_iff_left α₀).mp hd
      have h1 : H + d = d := by
        calc H + d = H + (α₀ + d') := by rw [hd_eq]
          _ = (H + α₀) + d' := (add_assoc H α₀ d').symm
          _ = α₀ + d' := by rw [hHα]
          _ = d := hd_eq
      rw [h1, ← hd_eq]
      have h2 : d' < α₀ + d' := le_add_self.trans_lt (ih hd'_lt)
      exact (add_lt_add_iff_left α₀).mpr h2

/-- Helper: desert `[α₀, α₀ * ω)` disjoint from `IsoCoreN rows n` for any additively principal
limit of hard walls `α₀ ∉ IsoCoreN rows n`. -/
private theorem isoCoreN_disjoint_Ico_mul_omega_aux
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n)
    (hlim : IsLimitOfHardWalls rows α₀) (hP : Ordinal.IsPrincipal (· + ·) α₀) :
    ∀ y : O, α₀ ≤ y → y < α₀ * ω → y ∉ IsoCoreN rows n := by
  have hmin1 : Min1 (rows 1) α₀ := fun u hu hr => by
    obtain ⟨H, huH, hHα, hHW⟩ := hlim.2 u hu
    exact hHW u huH.le α₀ hHα hr
  intro y hαy hyω hyCore
  rcases hαy.eq_or_lt with rfl | hαy_lt
  · exact hnot hyCore
  · obtain ⟨U, hyU, hIso⟩ := hyCore
    have hα_not_U : α₀ ∉ U := fun h => hnot ⟨U, h, hIso⟩
    let Ulow : Finset O := U.filter (· < α₀)
    have hH_ex : ∃ H : O, (∀ x ∈ Ulow, x < H) ∧ H < α₀ ∧ HardWall rows H := by
      by_cases hne : Ulow.Nonempty
      · let M : O := Ulow.max' hne
        have hM_lt : M < α₀ := (Finset.max'_lt_iff Ulow hne).mpr fun x hx =>
          (Finset.mem_filter.mp hx).2
        obtain ⟨H, hMH, hHα, hHW⟩ := hlim.2 M hM_lt
        exact ⟨H, fun x hx => (Finset.le_max' Ulow x hx).trans_lt hMH, hHα, hHW⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨H, _, hHα, hHW⟩ := hlim.2 0 hlim.1
        exact ⟨H, fun x hx => absurd (hne ▸ hx) (Finset.notMem_empty x), hHα, hHW⟩
    obtain ⟨H, hUlow_H, hHα, hHW⟩ := hH_ex
    let g : O → O := fun z => if z < α₀ then z else H + (z - α₀)
    have hg_cov : IsCoveringN rows n U g := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        by_cases haα : a < α₀ <;> by_cases hbα : b < α₀
        · simp only [g, haα, hbα, ↓reduceIte]; exact hab
        · simp only [g, haα, hbα, ↓reduceIte]
          have haH : a < H := hUlow_H a (Finset.mem_filter.mpr ⟨ha, haα⟩)
          exact haH.trans_le le_self_add
        · exact absurd (hab.trans hbα) haα
        · simp only [g, haα, hbα, ↓reduceIte]
          have hαa : α₀ < a := lt_of_le_of_ne (le_of_not_gt haα) (fun h => hα_not_U (h ▸ ha))
          have hαb : α₀ < b := hαa.trans hab
          have hsub_lt : a - α₀ < b - α₀ := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hab
            exact (add_lt_add_iff_left α₀).mp hab
          exact (add_lt_add_iff_left H).mpr hsub_lt
      · intro a ha b hb k hk1 hkn hr
        have hab : a ≤ b := rows_le_pres hR hkn hr
        by_cases haα : a < α₀ <;> by_cases hbα : b < α₀
        · simp only [g, haα, hbα, ↓reduceIte]; exact hr
        · exfalso
          exact min1_not_rows_lt_N hR hn hmin1 hk1 hkn haα (le_of_not_gt hbα) hr
        · exact absurd (hab.trans_lt hbα) haα
        · simp only [g, haα, hbα, ↓reduceIte]
          have hαa : α₀ < a := lt_of_le_of_ne (le_of_not_gt haα) (fun h => hα_not_U (h ▸ ha))
          have hαb : α₀ < b := hαa.trans_le hab
          have hda_pos : 0 < a - α₀ := by
            by_contra h0
            have hEq : a - α₀ = 0 := le_antisymm (le_of_not_gt h0) (zero_le : 0 ≤ a - α₀)
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            rw [hEq, add_zero] at h1
            exact hαa.ne h1
          have hsub_le : a - α₀ ≤ b - α₀ := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hab
            exact (add_le_add_iff_left α₀).mp hab
          have hr_raw : rows k (a - α₀) (b - α₀) := by
            have h1 := Ordinal.add_sub_cancel_of_le hαa.le
            have h2 := Ordinal.add_sub_cancel_of_le hαb.le
            rw [← h1, ← h2] at hr
            exact (min1_shift_iff_N hR hn hmin1 (b - α₀) (a - α₀) hda_pos hsub_le k hk1 hkn).mp hr
          exact (shift_iff_N hR hn hHW (b - α₀) (a - α₀) hsub_le k hk1 hkn).mpr hr_raw
    have hy_le : y ≤ g y := hIso g hg_cov y hyU
    have hgy_eq : g y = H + (y - α₀) := by simp [g, hαy_lt.not_gt]
    rw [hgy_eq] at hy_le
    have hdy_lt : y - α₀ < α₀ * ω := (Ordinal.sub_le_self y α₀).trans_lt hyω
    have hlt := add_lt_add_right_of_principal_mul_omega hP hHα hdy_lt
    rw [Ordinal.add_sub_cancel_of_le hαy_lt.le] at hlt
    exact hlt.not_ge hy_le

/-- **Unconditional complete dichotomy at `α₀ = leastOutsideIsoCore`:**
Without assuming `IsLimitOfHardWalls rows α₀`, if `α₀` is the least ordinal outside
`IsoCoreN rows n`, then `Order.IsSuccLimit α₀` and either:
- **Branch 1 (limit-of-hard-walls gap):** `Min1 (rows 1) α₀`, `IsLimitOfHardWalls rows α₀`,
  `¬ HardWall rows α₀`, `Ordinal.IsPrincipal (· + ·) α₀`, and `IsoCoreN rows n` is disjoint
  from `[α₀, α₀ * ω)`; OR
- **Branch 2 (interior-of-block gap):** `δ := root (rows 1) α₀ < α₀`, `δ ∈ IsoCoreN rows n`,
  `IsLimitOfHardWalls rows δ`, `rows 1 δ α₀`, no hard wall lies in `[δ, α₀)`, and
  `∃ H, IsLh (rows 1) δ H ∧ α₀ ≤ H`. -/
theorem leastOutside_dichotomy
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hnot : α₀ ∉ IsoCoreN rows n) (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n) :
    Order.IsSuccLimit α₀ ∧
    ((Min1 (rows 1) α₀ ∧ IsLimitOfHardWalls rows α₀ ∧ ¬ HardWall rows α₀ ∧
        Ordinal.IsPrincipal (· + ·) α₀ ∧
        ∀ y : O, α₀ ≤ y → y < α₀ * ω → y ∉ IsoCoreN rows n) ∨
     (root (rows 1) α₀ < α₀ ∧ root (rows 1) α₀ ∈ IsoCoreN rows n ∧
        IsLimitOfHardWalls rows (root (rows 1) α₀) ∧
        rows 1 (root (rows 1) α₀) α₀ ∧
        (∀ H : O, root (rows 1) α₀ ≤ H → H < α₀ → ¬ HardWall rows H) ∧
        ∃ H : O, IsLh (rows 1) (root (rows 1) α₀) H ∧ α₀ ≤ H)) := by
  have hlim : Order.IsSuccLimit α₀ := leastOutside_isSuccLimit hnot hbelow
  refine ⟨hlim, ?_⟩
  by_cases hmin1 : Min1 (rows 1) α₀
  · left
    have hlimW : IsLimitOfHardWalls rows α₀ :=
      (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hn hlim).mp hmin1
    have hnotW : ¬ HardWall rows α₀ := not_hardWall_of_isLimitOfHardWalls hR hn hlimW
    have hP : Ordinal.IsPrincipal (· + ·) α₀ := by
      rw [Ordinal.isPrincipal_add_iff_add_left_eq_self]
      intro x hx
      obtain ⟨H, hxH, hHα, hHW⟩ := hlimW.2 x hx
      have hsub_ge : α₀ ≤ α₀ - H := by
        by_contra hlt
        push Not at hlt
        have hmem := hardWall_add_mem_isoCoreN hR hn hHW (hbelow H hHα) (hbelow (α₀ - H) hlt)
        rw [Ordinal.add_sub_cancel_of_le hHα.le] at hmem
        exact hnot hmem
      have hH_add : H + α₀ = α₀ := by
        have h1 : H + (α₀ - H) = α₀ := Ordinal.add_sub_cancel_of_le hHα.le
        have h2 : α₀ - H = α₀ := le_antisymm (Ordinal.sub_le_self α₀ H) hsub_ge
        rwa [h2] at h1
      exact le_antisymm ((add_le_add hxH.le le_rfl).trans hH_add.le) le_add_self
    exact ⟨hmin1, hlimW, hnotW, hP,
      isoCoreN_disjoint_Ico_mul_omega_aux hR hn hnot hlimW hP⟩
  · right
    let L := lawsN hn hR
    let hC := closedN hn hR
    let δ : O := root (rows 1) α₀
    have hδ_le : δ ≤ α₀ := root_le L α₀
    have hδ_lt : δ < α₀ := by
      refine lt_of_le_of_ne hδ_le fun hEq => hmin1 ?_
      rw [← hEq]
      exact root_min L α₀
    have hδ_core : δ ∈ IsoCoreN rows n := hbelow δ hδ_lt
    have hδ_min1 : Min1 (rows 1) δ := root_min L α₀
    have hδ_row1 : rows 1 δ α₀ := root_mem L α₀
    have hno_wall : ∀ H : O, δ ≤ H → H < α₀ → ¬ HardWall rows H := fun H hδH hHα hHW =>
      hHW δ hδH α₀ hHα hδ_row1
    have hδ_lim : Order.IsSuccLimit δ := by
      have hδ_ne0 : δ ≠ 0 := by
        intro h0
        have h0W : HardWall rows 0 := hardWall_zero hR hn
        exact h0W 0 le_rfl α₀ (h0 ▸ hδ_lt) (h0 ▸ hδ_row1)
      refine ⟨fun hmin => hδ_ne0 (le_antisymm (hmin (zero_le : 0 ≤ δ)) zero_le), ?_⟩
      intro β hβ
      have hsucc : β + 1 = δ :=
        le_antisymm (by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hβ.lt)
          (not_lt.mp fun h => hβ.2 (lt_add_one β) h)
      -- A successor ordinal cannot have `rows 1 (β + 1) α₀` with `β + 1 < α₀`
      exact not_rows_succ_left_N hR hn le_rfl hn (hsucc ▸ hδ_lt) (hsucc ▸ hδ_row1)
    have hδ_limW : IsLimitOfHardWalls rows δ :=
      (min1_iff_isLimitOfHardWalls_of_isSuccLimit hR hn hδ_lim).mp hδ_min1
    have hδ_lt_wallSup : δ < wallSup rows :=
      (isoCoreN_subset_Iio_coreBoundN hR hn hδ_core).trans_le (coreBoundN_le_wallSup hR hn)
    have hδ_bdd : BoundedReach (rows 1) δ := by
      obtain ⟨W, hδW, _, hWW⟩ := (isLimitOfHardWalls_wallSup hR hn).2 δ hδ_lt_wallSup
      exact ⟨W + 1, hδW.trans (lt_add_one W), fun hr =>
        hWW δ hδW.le (W + 1) (lt_add_one W) hr⟩
    obtain ⟨H, hH_lh⟩ := exists_isLh L hC hδ_bdd
    exact ⟨hδ_lt, hδ_core, hδ_limW, hδ_row1, hno_wall, ⟨H, hH_lh, hH_lh.2 hδ_row1⟩⟩

/-- **Unconditional `[δ, δ * ω)` desert at a least non-positive hard wall:**
For any `IsLeastNonPosWall rows n H₀` with `δ := prevWallSup rows H₀`, if `δ ∉ IsoCoreN rows n`,
then `IsoCoreN rows n` has zero elements in `[δ, δ * ω)`. -/
theorem leastNonPosWall_sup_desert_of_not_mem_isoCoreN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀)
    (hnot : prevWallSup rows H₀ ∉ IsoCoreN rows n) :
    ∀ y : O, prevWallSup rows H₀ ≤ y → y < prevWallSup rows H₀ * ω → y ∉ IsoCoreN rows n :=
  isoCoreN_disjoint_Ico_mul_omega_aux hR hn hnot
    (leastNonPosWall_sup_isLimitOfHardWalls hR hn hmin)
    (leastNonPosWall_sup_isPrincipal hR hn hmin)

/-- `leastOutsideIsoCore ≤ H₀` for any least non-positive hard wall `H₀`, and if `α₀` itself
is a hard wall outside `PosMinSet rows n`, then `α₀` is the least non-positive hard wall. -/
theorem leastOutside_le_leastNonPosWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ H₀ : O} (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    (hmin : IsLeastNonPosWall rows n H₀) :
    α₀ ≤ H₀ := by
  by_contra hlt
  push Not at hlt
  exact leastNonPosWall_not_mem_isoCoreN hR hn hmin (hbelow H₀ hlt)

theorem leastOutside_isLeastNonPosWall_of_hardWall
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α₀ : O} (hbelow : ∀ x < α₀, x ∈ IsoCoreN rows n)
    (hHW : HardWall rows α₀) (hnotPos : α₀ ∉ PosMinSet rows n) :
    IsLeastNonPosWall rows n α₀ :=
  ⟨hHW, hnotPos, fun H hHlt hHW' =>
    hardWall_mem_posMinSet_of_mem_isoCoreN hR hn hHW' (hbelow H hHlt)⟩

end IsoCoreAnatomy

/-! ### 3. Exact Root-Rebased Interior Negative-Edge Witness Theorem -/

section RootRebasedWitness

variable {rows : Rows} {level : ℕ}

/-- **Exact per-witness interior negative-edge obstruction (`leastNonPosWall_pureBlock_witness_violates_interior_neg`):**
For every `level ≥ 1`, every `IsLeastNonPosWall rows level H₀`, every pure-block signed table
`(m', T', w')` witnessing `IsSignedMinOf rows level m' T' H₀` with `w' 0 = prevWallSup rows H₀`,
and EVERY tuple `u` satisfying `posPart T'` with `u (Fin.last m') < H₀`, there exists an
interior pair `0 < i < j` and a level `r : Fin level` where `T'` has a negative edge
(`¬ rows (r.val + 1) (w' i) (w' j)`) that `u` violates (`rows (r.val + 1) (u i) (u j)`). -/
theorem leastNonPosWall_pureBlock_witness_violates_interior_neg
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m' : ℕ} {T' : TblN level (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf rows level m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl rows level m' T' w')
    (hw'_row1 : ∀ i : Fin (m' + 1), rows 1 (prevWallSup rows H₀) (w' i))
    (hw'0 : w' ⟨0, Nat.zero_lt_succ m'⟩ = prevWallSup rows H₀)
    {u : Fin (m' + 1) → O}
    (hu_sat : SatPos rows level m' (posPart T') u)
    (hu_lt : u (Fin.last m') < H₀) :
    ∃ (i j : Fin (m' + 1)) (r : Fin level),
      0 < i.val ∧ i < j ∧
      ¬ rows (r.val + 1) (w' i) (w' j) ∧ rows (r.val + 1) (u i) (u j) := by
  have hmin1_δ : Min1 (rows 1) (prevWallSup rows H₀) :=
    leastNonPosWall_sup_min1 hR hl hmin
  by_contra hno
  push Not at hno
  let i0 : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
  let u' : Fin (m' + 1) → O := fun i => if i = i0 then root (rows 1) (u i0) else u i
  have hroot_le : root (rows 1) (u i0) ≤ u i0 :=
    root_le (lawsN hl hR) (u i0)
  have hroot_min1 : Min1 (rows 1) (root (rows 1) (u i0)) :=
    root_min (lawsN hl hR) (u i0)
  have hu'_mono : StrictMono u' := by
    intro i j hij
    by_cases hi : i = i0
    · subst hi
      have hj : j ≠ i0 := ne_of_gt hij
      simp only [u', ↓reduceIte, hj]
      exact hroot_le.trans_lt (hu_sat.1 hij)
    · have hj : j ≠ i0 := fun h => by
        subst h; exact (Fin.zero_le i).not_gt hij
      simp only [u', hi, hj, ↓reduceIte]
      exact hu_sat.1 hij
  have hu'_last : u' (Fin.last m') = u (Fin.last m') := by
    have hge2 : 2 ≤ m' :=
      leastNonPosWall_pureBlock_size_ge_three hR hl hmin hT'
    have hne : Fin.last m' ≠ i0 := by
      intro h
      have := congrArg Fin.val h
      simp [i0] at this; omega
    simp [u', hne]
  have hu'_real : RealizesTbl rows level m' T' u' := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu'_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases hi : i = i0
        · subst hi
          have hj : j ≠ i0 := ne_of_gt hij
          simp only [u', ↓reduceIte, hj]
          rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
          · have hr1 : r.val + 1 = 1 := by omega
            rw [hr1]
            have hT0j : (T' i0 j).2 ⟨0, hl⟩ = true :=
              leastNonPosWall_pureBlock_start_eq_sup_no_neg_row1 hl hw'_real hw'_row1 hw'0 j
            have hu_r1 : rows 1 (u i0) (u j) := hu_sat.2 i0 j ⟨0, hl⟩ hT0j
            have hu'_r1 : rows 1 (root (rows 1) (u i0)) (u j) :=
              (lawsN hl hR).trans (root_mem (lawsN hl hR) (u i0)) hu_r1
            exact iff_of_true hu'_r1 (hw'0.symm ▸ hw'_row1 j)
          · have hr2 : 2 ≤ r.val + 1 := by omega
            have hnu' : ¬ rows (r.val + 1) (root (rows 1) (u i0)) (u j) :=
              min1_not_rows_ge_two_N hR hl hroot_min1 hr2 r.isLt
                (hroot_le.trans_lt (hu_sat.1 hij))
            have hnw' : ¬ rows (r.val + 1) (w' i0) (w' j) := by
              rw [hw'0]
              exact min1_not_rows_ge_two_N hR hl hmin1_δ hr2 r.isLt (hw'0 ▸ hw'_mono hij)
            exact iff_of_false hnu' hnw'
        · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hj : j ≠ i0 := fun h => by
            subst h; exact (Fin.zero_le i).not_gt hij
          simp only [u', hi, hj, ↓reduceIte]
          by_cases hwr : rows (r.val + 1) (w' i) (w' j)
          · have hTij : (T' i j).2 r = true := by
              have hEq := congrFun (congrArg Prod.snd (congrFun (congrFun hw'_real i) j)) r
              simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt,
                ↓reduceDIte] at hEq
              rw [← hEq, decide_eq_true_eq]
              exact hwr
            exact iff_of_true (hu_sat.2 i j r hTij) hwr
          · exact iff_of_false (hno i j r hi_pos hij hwr) hwr
      · exact iff_of_true (rows_refl_pres hR (by omega) r.isLt _)
          (rows_refl_pres hR (by omega) r.isLt _)
      · exact iff_of_false
          (fun h => (hu'_mono hji).not_ge (rows_le_pres hR r.isLt h))
          (fun h => (hw'_mono hji).not_ge (rows_le_pres hR r.isLt h))
  have hle : H₀ ≤ u' (Fin.last m') := hT'.2 u' hu'_real
  rw [hu'_last] at hle
  exact hu_lt.not_ge hle

end RootRebasedWitness

/-! ### 4. Exact 15-Profile Classification of 4-Point Pure-Block Signed Tables in `WALLS3` (`R_3`) -/

section FourPointClassification

/-- The exact level in `{0, 1, 2, 3}` of a pair `(a, b)` in a pure `R_3` presentation. -/
noncomputable def edgeLevel3 (R : Rows) (a b : O) : Fin 4 :=
  if R 3 a b then 3
  else if R 2 a b then 2
  else if R 1 a b then 1
  else 0

private lemma edgeLevel3_eq_3 {R : Rows} {a b : O} (h3 : R 3 a b) :
    edgeLevel3 R a b = 3 := by simp [edgeLevel3, h3]

private lemma edgeLevel3_eq_2 {R : Rows} {a b : O} (hn3 : ¬ R 3 a b) (h2 : R 2 a b) :
    edgeLevel3 R a b = 2 := by simp [edgeLevel3, hn3, h2]

private lemma edgeLevel3_eq_1 {R : Rows} {a b : O} (hn3 : ¬ R 3 a b) (hn2 : ¬ R 2 a b)
    (h1 : R 1 a b) : edgeLevel3 R a b = 1 := by simp [edgeLevel3, hn3, hn2, h1]

private lemma edgeLevel3_eq_0 {R : Rows} {a b : O} (hn3 : ¬ R 3 a b) (hn2 : ¬ R 2 a b)
    (hn1 : ¬ R 1 a b) : edgeLevel3 R a b = 0 := by simp [edgeLevel3, hn3, hn2, hn1]

/-- Helper: every pure-block signed table for `IsLeastNonPosWall R 3 H₀` has a strict `R 3`-edge. -/
private theorem pureBlock_has_row3_edge
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m' : ℕ} {T' : TblN 3 (m' + 1)} {w' : Fin (m' + 1) → O}
    (hT' : IsSignedMinOf R 3 m' T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 m' T' w') :
    ∃ i j : Fin (m' + 1), i < j ∧ R 3 (w' i) (w' j) := by
  by_contra hno3
  push Not at hno3
  have hcb2 : coreBoundN 2 = coreBound := coreBoundN_two_eq_coreBound
  have hA2 : ∀ k, 1 ≤ k → k ≤ 2 → (· ≤ 3) k := fun k _ hk => by omega
  have hAgree : ∀ {y : O}, y < coreBound → ∀ k, 1 ≤ k → k ≤ 2 → ∀ x,
      R k x y ↔ RnCarlson313.rows k x y := by
    intro y hy k hk1 hk2 x
    have hy_le : y ≤ coreBoundN 2 := hcb2.symm ▸ hy.le
    have h1 := (all_row_coreAgreement_N hR (by decide : 1 ≤ 2) hA2 y hy_le k hk2 x).2
    have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
      (fun _ _ h => h) y hy_le k hk2 x).2
    have h3 : RnWilken313.rows k x y ↔ RnCarlson313.rows k x y := by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact (RnCoreConverse313.agreement x y hy).1
      · exact (RnCoreConverse313.agreement x y hy).2
    exact (h1.trans h2.symm).trans h3
  have hcode : ∃ c : ℕ, ∃ hsz : size c = m' + 1, pattern 2 c ∧
      (∀ i j : Fin (m' + 1), ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (rel c k (Fin.cast hsz.symm i).val (Fin.cast hsz.symm j).val ↔ R k (w' i) (w' j))) := by
    have hc3 : pattern 3 (inducedCode R 3 m' w') := induced_pattern hR hw'_mono
    refine ⟨inducedCode R 3 m' w', induced_size, ⟨hc3.1, fun k hk => hc3.2 k (by omega)⟩, ?_⟩
    intro i j k _ hk2
    simpa only [Fin.val_cast] using induced_edge hR hw'_mono (k := k) (by omega : k ≤ 3) i j
  obtain ⟨c, hsz, hc, hrel_c⟩ := hcode
  let u : Fin (m' + 1) → O := fun i => RnCarlson313.coord c (Fin.cast hsz.symm i)
  have hu_mono : StrictMono u := fun i j hij =>
    (RnCarlson313.coord_covers hc).1 (show Fin.cast hsz.symm i < Fin.cast hsz.symm j from hij)
  have hu_lt : ∀ i, u i < coreBound := by
    intro i
    obtain ⟨⟨g, hg_cov, hg_top⟩, _⟩ := RnCarlson313.valueIs_value hc
    have hle : u i ≤ RnCarlson313.value c :=
      (RnCarlson313.coord_le hc hg_cov (Fin.cast hsz.symm i)).trans (hg_top.2 ⟨_, rfl⟩)
    exact hle.trans_lt (RnCarlson313.value_lt_coreBound c)
  have hu_real : RealizesTbl R 3 m' T' u := by
    rw [← hw'_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu_mono.le_iff_le.trans hw'_mono.le_iff_le.symm)
    · funext r
      simp only [tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      apply decide_eq_decide.2
      fin_cases r
      · rw [hAgree (hu_lt j) 1 le_rfl (by decide) (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).1
        exact hex.symm.trans (hrel_c i j 1 le_rfl (by decide))
      · rw [hAgree (hu_lt j) 2 (by decide) le_rfl (u i)]
        have hex := (RnCarlson313.exact_rows hc (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)).2
        exact hex.symm.trans (hrel_c i j 2 (by decide) le_rfl)
      · rcases lt_trichotomy i j with hij | rfl | hji
        · refine iff_of_false ?_ (hno3 i j hij)
          intro hr3
          have hcore := no_proper_higher_row_le_coreBoundN hR (by decide : 1 ≤ 2) hA2 3
            (by decide) (by decide) (u i) (u j) (hu_mono hij) hr3
          rw [hcb2] at hcore
          exact (hu_lt j).not_gt hcore
        · exact iff_of_true (rows_refl_pres hR (by decide) le_rfl _)
            (rows_refl_pres hR (by decide) le_rfl _)
        · exact iff_of_false
            (fun h => (hu_mono hji).not_ge (rows_le_pres hR le_rfl h))
            (fun h => (hw'_mono hji).not_ge (rows_le_pres hR le_rfl h))
  have hH₀_lt : H₀ < coreBound := (hT'.2 u hu_real).trans_lt (hu_lt (Fin.last m'))
  have hH₀_core : H₀ ∈ IsoCoreN R 3 := Iio_coreBound_subset_isoCoreN (by decide) hR hH₀_lt
  exact hmin.2.1 (hardWall_mem_posMinSet_of_mem_isoCoreN hR (by decide) hmin.1 hH₀_core)

/-- The 15 admissible 4-point interior `(ℓ(1,2), ℓ(1,3), ℓ(2,3))` profiles surviving all
unconditional pure-`R_3` constraints on a least non-positive hard wall. -/
def AdmissibleFourPointProfile (p : Fin 4 × Fin 4 × Fin 4) : Prop :=
  p = (0, 0, 3) ∨ p = (1, 1, 3) ∨ p = (2, 2, 3) ∨
  p = (3, 3, 0) ∨ p = (3, 3, 1) ∨ p = (3, 3, 2) ∨
  p = (3, 0, 0) ∨ p = (3, 1, 0) ∨ p = (3, 1, 1) ∨
  p = (3, 2, 0) ∨ p = (3, 2, 1) ∨ p = (3, 2, 2) ∨
  p = (1, 3, 0) ∨ p = (2, 3, 0) ∨ p = (2, 3, 1)

/-- In a 4-point pure-block signed table witnessing `IsLeastNonPosWall R 3 H₀` (starting at
`prevWallSup R H₀`), the full 3-chain `R 3 (w' 1) (w' 2) ∧ R 3 (w' 2) (w' 3)` is impossible. -/
theorem fourPoint_no_full_row3_chain
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    ¬ (R 3 (w' 1) (w' 2) ∧ R 3 (w' 2) (w' 3)) := by
  rintro ⟨h12, h23⟩
  have h13 : R 3 (w' 1) (w' 3) := rows_trans_pres hR (by decide) le_rfl h12 h23
  obtain ⟨u, hu_sat, hu_lt⟩ := (leastNonPosWall_pureBlock_has_neg_edge hR hmin hT').1
  obtain ⟨i, j, r, hi_pos, hij, hnr, _⟩ :=
    leastNonPosWall_pureBlock_witness_violates_interior_neg hR (by decide) hmin hT' hw'_mono
      hw'_real hw'_row1 hw'0 hu_sat hu_lt
  have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnr (rows_down_pres hR le_rfl r.isLt h12)
  · exact hnr (rows_down_pres hR le_rfl r.isLt h13)
  · exact hnr (rows_down_pres hR le_rfl r.isLt h23)

/-- If `R 3 (w' 2) (w' 3)` in a 4-point pure-block witness, then `w' 1` has identical `R k`-level
to `w' 2` and `w' 3` for all `k ∈ {1, 2, 3}`, and `¬ R 3 (w' 1) (w' 2)`. -/
theorem fourPoint_row3_23_eq_levels
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀)
    (h23 : R 3 (w' 2) (w' 3)) :
    (∀ k, 1 ≤ k → k ≤ 3 → (R k (w' 1) (w' 2) ↔ R k (w' 1) (w' 3))) ∧
    ¬ R 3 (w' 1) (w' 2) := by
  refine ⟨fun k hk1 hk3 =>
    row_between_iff_of_top hR (by decide) (hw'_mono (by decide : (1 : Fin 4) < 2)).le
      (hw'_mono (by decide : (2 : Fin 4) < 3)).le h23 hk1 hk3, ?_⟩
  intro h12
  exact fourPoint_no_full_row3_chain hR hmin hT' hw'_mono hw'_real hw'_row1 hw'0 ⟨h12, h23⟩

/-- **Exact 15-profile classification of 4-point pure-block signed tables in `WALLS3` (`R_3`):**
Every 4-point pure-block signed table witnessing `IsLeastNonPosWall R 3 H₀` (starting at
`prevWallSup R H₀`) has its interior `(1,2), (1,3), (2,3)` level profile in the exact 15-element
set `AdmissibleFourPointProfile` (unconditionally eliminating 49 of the 64 profiles). -/
theorem fourPoint_exact_15_profiles
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {T' : TblN 3 4} {w' : Fin 4 → O}
    (hT' : IsSignedMinOf R 3 3 T' H₀)
    (hw'_mono : StrictMono w')
    (hw'_real : RealizesTbl R 3 3 T' w')
    (hw'_row1 : ∀ i : Fin 4, R 1 (prevWallSup R H₀) (w' i))
    (hw'0 : w' 0 = prevWallSup R H₀) :
    AdmissibleFourPointProfile
      (edgeLevel3 R (w' 1) (w' 2), edgeLevel3 R (w' 1) (w' 3), edgeLevel3 R (w' 2) (w' 3)) := by
  have h12_le : w' 1 ≤ w' 2 := (hw'_mono (by decide : (1 : Fin 4) < 2)).le
  have h23_le : w' 2 ≤ w' 3 := (hw'_mono (by decide : (2 : Fin 4) < 3)).le
  have hmin1_δ : Min1 (R 1) (prevWallSup R H₀) := leastNonPosWall_sup_min1 hR (by decide) hmin
  -- There must be an interior R 3 edge
  have hR3_int : R 3 (w' 1) (w' 2) ∨ R 3 (w' 1) (w' 3) ∨ R 3 (w' 2) (w' 3) := by
    obtain ⟨i, j, hij, hr3⟩ := pureBlock_has_row3_edge hR hmin hT' hw'_mono hw'_real
    have hi_ne0 : i ≠ 0 := by
      intro hi0
      subst hi0
      rw [hw'0] at hr3
      exact min1_not_rows_ge_two_N hR (by decide) hmin1_δ (by decide) le_rfl
        (hw'0 ▸ hw'_mono hij) hr3
    fin_cases i <;> fin_cases j <;> simp_all
  -- Case split on R 3 (w' 2) (w' 3)
  by_cases h23_3 : R 3 (w' 2) (w' 3)
  · obtain ⟨heq, hn12_3⟩ :=
      fourPoint_row3_23_eq_levels hR hmin hT' hw'_mono hw'_real hw'_row1 hw'0 h23_3
    have hn13_3 : ¬ R 3 (w' 1) (w' 3) := fun h => hn12_3 ((heq 3 (by decide) le_rfl).mpr h)
    have h23_lvl : edgeLevel3 R (w' 2) (w' 3) = 3 := edgeLevel3_eq_3 h23_3
    by_cases h12_2 : R 2 (w' 1) (w' 2)
    · have h13_2 : R 2 (w' 1) (w' 3) := (heq 2 (by decide) (by decide)).mp h12_2
      rw [edgeLevel3_eq_2 hn12_3 h12_2, edgeLevel3_eq_2 hn13_3 h13_2, h23_lvl]
      simp [AdmissibleFourPointProfile]
    · have hn13_2 : ¬ R 2 (w' 1) (w' 3) := fun h => h12_2 ((heq 2 (by decide) (by decide)).mpr h)
      by_cases h12_1 : R 1 (w' 1) (w' 2)
      · have h13_1 : R 1 (w' 1) (w' 3) := (heq 1 le_rfl (by decide)).mp h12_1
        rw [edgeLevel3_eq_1 hn12_3 h12_2 h12_1, edgeLevel3_eq_1 hn13_3 hn13_2 h13_1, h23_lvl]
        simp [AdmissibleFourPointProfile]
      · have hn13_1 : ¬ R 1 (w' 1) (w' 3) := fun h => h12_1 ((heq 1 le_rfl (by decide)).mpr h)
        rw [edgeLevel3_eq_0 hn12_3 h12_2 h12_1, edgeLevel3_eq_0 hn13_3 hn13_2 hn13_1, h23_lvl]
        simp [AdmissibleFourPointProfile]
  · -- ¬ R 3 (w' 2) (w' 3)
    by_cases h12_3 : R 3 (w' 1) (w' 2)
    · have h12_lvl : edgeLevel3 R (w' 1) (w' 2) = 3 := edgeLevel3_eq_3 h12_3
      by_cases h13_3 : R 3 (w' 1) (w' 3)
      · have h13_lvl : edgeLevel3 R (w' 1) (w' 3) = 3 := edgeLevel3_eq_3 h13_3
        by_cases h23_2 : R 2 (w' 2) (w' 3)
        · rw [h12_lvl, h13_lvl, edgeLevel3_eq_2 h23_3 h23_2]; simp [AdmissibleFourPointProfile]
        · by_cases h23_1 : R 1 (w' 2) (w' 3)
          · rw [h12_lvl, h13_lvl, edgeLevel3_eq_1 h23_3 h23_2 h23_1]; simp [AdmissibleFourPointProfile]
          · rw [h12_lvl, h13_lvl, edgeLevel3_eq_0 h23_3 h23_2 h23_1]; simp [AdmissibleFourPointProfile]
      · -- ¬ R 3 (w' 1) (w' 3)
        by_cases h13_2 : R 2 (w' 1) (w' 3)
        · have h13_lvl : edgeLevel3 R (w' 1) (w' 3) = 2 := edgeLevel3_eq_2 h13_3 h13_2
          by_cases h23_2 : R 2 (w' 2) (w' 3)
          · rw [h12_lvl, h13_lvl, edgeLevel3_eq_2 h23_3 h23_2]; simp [AdmissibleFourPointProfile]
          · by_cases h23_1 : R 1 (w' 2) (w' 3)
            · rw [h12_lvl, h13_lvl, edgeLevel3_eq_1 h23_3 h23_2 h23_1]; simp [AdmissibleFourPointProfile]
            · rw [h12_lvl, h13_lvl, edgeLevel3_eq_0 h23_3 h23_2 h23_1]; simp [AdmissibleFourPointProfile]
        · -- ¬ R 2 (w' 1) (w' 3) ⇒ ¬ R 2 (w' 2) (w' 3) by transitivity with R 2 (w' 1) (w' 2)
          have hn23_2 : ¬ R 2 (w' 2) (w' 3) := fun h23_2 =>
            h13_2 (rows_trans_pres hR (by decide) (by decide)
              (rows_down_pres hR le_rfl (by decide) h12_3) h23_2)
          by_cases h13_1 : R 1 (w' 1) (w' 3)
          · have h13_lvl : edgeLevel3 R (w' 1) (w' 3) = 1 := edgeLevel3_eq_1 h13_3 h13_2 h13_1
            by_cases h23_1 : R 1 (w' 2) (w' 3)
            · rw [h12_lvl, h13_lvl, edgeLevel3_eq_1 h23_3 hn23_2 h23_1]; simp [AdmissibleFourPointProfile]
            · rw [h12_lvl, h13_lvl, edgeLevel3_eq_0 h23_3 hn23_2 h23_1]; simp [AdmissibleFourPointProfile]
          · have hn23_1 : ¬ R 1 (w' 2) (w' 3) := fun h23_1 =>
              h13_1 (rows_trans_pres hR le_rfl (by decide)
                (rows_down_pres hR le_rfl (by decide) h12_3) h23_1)
            rw [h12_lvl, edgeLevel3_eq_0 h13_3 h13_2 h13_1, edgeLevel3_eq_0 h23_3 hn23_2 hn23_1]
            simp [AdmissibleFourPointProfile]
    · -- ¬ R 3 (w' 1) (w' 2) and ¬ R 3 (w' 2) (w' 3), so R 3 (w' 1) (w' 3) must hold
      have h13_3 : R 3 (w' 1) (w' 3) := by
        rcases hR3_int with h | h | h
        · exact absurd h h12_3
        · exact h
        · exact absurd h h23_3
      have h13_lvl : edgeLevel3 R (w' 1) (w' 3) = 3 := edgeLevel3_eq_3 h13_3
      -- By row3_between_of_row2, ¬ R 2 (w' 2) (w' 3)
      have hn23_2 : ¬ R 2 (w' 2) (w' 3) := fun h23_2 =>
        h12_3 (row3_between_of_row2 hR le_rfl h12_le h23_le h13_3 h23_2)
      -- By rowOne_between, R 1 (w' 1) (w' 2)
      have h12_1 : R 1 (w' 1) (w' 2) :=
        Proofs.N61.rowOne_between hR (by decide) h12_le h23_le
          (rows_down_pres hR le_rfl (by decide) h13_3)
      by_cases h23_1 : R 1 (w' 2) (w' 3)
      · -- By row2_between_of_row1, R 2 (w' 1) (w' 2)
        have h12_2 : R 2 (w' 1) (w' 2) :=
          row2_between_of_row1 hR (by decide) h12_le h23_le
            (rows_down_pres hR le_rfl (by decide) h13_3) h23_1
        rw [edgeLevel3_eq_2 h12_3 h12_2, h13_lvl, edgeLevel3_eq_1 h23_3 hn23_2 h23_1]
        simp [AdmissibleFourPointProfile]
      · by_cases h12_2 : R 2 (w' 1) (w' 2)
        · rw [edgeLevel3_eq_2 h12_3 h12_2, h13_lvl, edgeLevel3_eq_0 h23_3 hn23_2 h23_1]
          simp [AdmissibleFourPointProfile]
        · rw [edgeLevel3_eq_1 h12_3 h12_2 h12_1, h13_lvl, edgeLevel3_eq_0 h23_3 hn23_2 h23_1]
          simp [AdmissibleFourPointProfile]

end FourPointClassification

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cThree : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaCube : NONote := ⟨ONote.oadd cThree.val 1 ONote.zero, by decide⟩
private def cOmegaCubePlus1 : NONote := ⟨ONote.oadd cThree.val 1 cOne.val, by decide⟩
private def cOmegaCubePlus2 : NONote := ⟨ONote.oadd cThree.val 1 cTwo.val, by decide⟩
private def cOmegaCubePlus3 : NONote := ⟨ONote.oadd cThree.val 1 cThree.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlus1 : NONote := ⟨ONote.oadd cOmega.val 1 cOne.val, by decide⟩
private def cOmegaPowOmegaPlusOmega : NONote := ⟨ONote.oadd cOmega.val 1 cOmega.val, by decide⟩
private def cOmegaPowOmegaPlusOmegaPlus1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 cOmegaPlus1.val, by decide⟩

/-- 4-point `R₁` pure-block witness `(ω³, ω³ + 1, ω³ + 2, ω³ + 3)`:
`endpoint(ω³) = ω³ + 3`, `R₁(ω³, ω³ + i)` for `i = 1, 2, 3`, and no interior `R₁`-edges. -/
theorem r1calc_4pt_omegaCube :
    endpoint cOmegaCube.val = cOmegaCubePlus3.val ∧
    intervalCheck cOmegaCube cOmegaCubePlus1 = true ∧
    intervalCheck cOmegaCube cOmegaCubePlus2 = true ∧
    intervalCheck cOmegaCube cOmegaCubePlus3 = true ∧
    intervalCheck cOmegaCubePlus1 cOmegaCubePlus2 = false ∧
    intervalCheck cOmegaCubePlus1 cOmegaCubePlus3 = false ∧
    intervalCheck cOmegaCubePlus2 cOmegaCubePlus3 = false := by decide

/-- 4-point `R₁` pure-block witness `(ω^ω, ω^ω + 1, ω^ω + ω, ω^ω + ω + 1)`:
`endpoint(ω^ω) = ω^ω + ω + 1`, `R₁(ω^ω + ω, ω^ω + ω + 1) = true`, while `ω^ω + 1` reaches neither. -/
theorem r1calc_4pt_omegaPowOmega :
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmegaPlus1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlus1 = true ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega = true ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmegaPlus1 = true ∧
    intervalCheck cOmegaPowOmegaPlus1 cOmegaPowOmegaPlusOmega = false ∧
    intervalCheck cOmegaPowOmegaPlus1 cOmegaPowOmegaPlusOmegaPlus1 = false ∧
    intervalCheck cOmegaPowOmegaPlusOmega cOmegaPowOmegaPlusOmegaPlus1 = true := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3IsoCoreAnatomy

#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.row_between_N
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.row2_between_of_row1
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.row3_between_of_row2
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.row_between_iff_of_top
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.zero_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.succ_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.hardWall_add_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.hardWall_mul_nat_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastOutside_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.min1_iff_isLimitOfHardWalls_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastOutside_dichotomy
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastNonPosWall_sup_desert_of_not_mem_isoCoreN
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastOutside_le_leastNonPosWall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastOutside_isLeastNonPosWall_of_hardWall
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.leastNonPosWall_pureBlock_witness_violates_interior_neg
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.fourPoint_no_full_row3_chain
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.fourPoint_row3_23_eq_levels
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.fourPoint_exact_15_profiles
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.r1calc_4pt_omegaCube
#print axioms LogicUnity.CrossRepo.Walls3IsoCoreAnatomy.r1calc_4pt_omegaPowOmega
