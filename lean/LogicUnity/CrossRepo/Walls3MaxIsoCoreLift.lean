import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import R1Calculator.Correctness

/-!
# `MaxIsoCoreN` Algebra, Universal `Min1`-Reach & `Mul-ω` Lifting, `prevWallSup` Closure, and All-`n` `T · ω^(n+1)` `3`-Isominimal Witnesses

Target: `ROADMAP.md` Queue 2 (`WALLS3`: `HardWallConverseN 3`, components 1, 3, 6, 9).

Main results (all sorry-free, zero `native_decide`, standard axioms only, standalone against repo HEAD):

1. **`MaxIsoCoreN` algebra (Section 1, all `n ≥ 1`):**
   Define `MaxIsoCoreN rows n := { H | ∃ U hU, IsominimalN rows n U ∧ U.max' hU = H }`.
   Prove `MaxIsoCoreN rows n ⊆ IsoCoreN rows n ∩ PosMinSet rows n`, every `H ∈ MaxIsoCoreN`
   is a hard wall, and `MaxIsoCoreN rows n` is closed under `0`, `+ 1`, ordinal addition `+`,
   and finite right-multiplication `H * k`.
2. **Universal `Min1`-reach lifting (Section 2, all `n ≥ 1`):**
   For any positive hard wall `H`, `M := H * ω`, and any `ρ ≥ H` with `rows 1 M (M + ρ + 1)`:
   - `min1_reach_lift_posMinSet`: `ρ ∈ PosMinSet rows n` implies `M + ρ + 1 ∈ PosMinSet rows n`,
     `HardWall rows (M + ρ + 1)`, and `IsLh (rows 1) M (M + ρ + 1)`.
   - `min1_reach_lift_isominimalN`: `ρ ∈ MaxIsoCoreN rows n` (witnessed by `U`) implies
     `W := {M, M + ρ + 1} ∪ (U.erase 0).image (M + ·)` is `n`-isominimal, hence `M ∈ IsoCoreN rows n`,
     `∀ u ∈ U, M + u ∈ IsoCoreN rows n`, and `M + ρ + 1 ∈ MaxIsoCoreN rows n`.
3. **Universal root-absorbing `Mul-ω` closure (Section 3, all `n ≥ 1`):**
   For every positive root-absorbing hard wall `H` (`root (rows 1) H + H = H`):
   - `mul_omega_lift_posMinSet_of_root_absorb`: `H ∈ PosMinSet rows n` implies
     `H * (ω + 1) + 1 ∈ PosMinSet rows n`, `HardWall rows (H * (ω + 1) + 1)`, and
     `IsLh (rows 1) (H * ω) (H * (ω + 1) + 1)`.
   - `mul_omega_lift_maxIsoCoreN_of_root_absorb`: `H ∈ MaxIsoCoreN rows n` implies
     `H * ω ∈ IsoCoreN rows n`, `H * (ω + 1) ∈ IsoCoreN rows n`, and
     `H * (ω + 1) + 1 ∈ MaxIsoCoreN rows n`.
4. **Universal `Mul-ω` closure of `prevWallSup rows H₀` and Branch-1 `IsLeastOutsideIsoCore` (Section 4):**
   - `leastNonPosWall_root_closed_mul_omega`: for any `IsLeastNonPosWall rows n H₀` with
     `δ := prevWallSup rows H₀`, every positive root-absorbing hard wall `H < δ` satisfies
     `H * ω < δ` and `H * (ω + 1) + 1 < δ` (ruling out `δ = H * ω`).
   - `leastOutside_closed_mul_omega_of_min1`: for any `IsLeastOutsideIsoCore rows n α₀` with
     `Min1 (rows 1) α₀`, every positive root-absorbing `H ∈ MaxIsoCoreN rows n` with `H < α₀`
     satisfies `H * ω < α₀` and `H * (ω + 1) + 1 < α₀`.
5. **All-`n` `T · ω^(n+1)` `3`-isominimal witnesses in pure `R₃` (Section 5):**
   For the first proper `R 3`-pair `(a₀, T)` and every `n : ℕ`, the explicit `(n + 4)`-point set
   `{M, M + a₀, M + T, M + T + 1, ..., M + T + (n + 1)}` (`M = T * ω^(n + 1)`) is `3`-isominimal,
   placing `T * ω^(n + 1) ∈ IsoCoreN R 3` and `T * ω^(n + 1) + T + (n + 1) ∈ MaxIsoCoreN R 3`
   uniformly for all `n : ℕ`.
6. **`R1Calculator` `< ε₀` kernel checks (`by decide`, Section 6).**
-/

namespace LogicUnity.CrossRepo.Walls3MaxIsoCoreLift

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh root)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.Walls3IsominimalCore
open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
open scoped Ordinal

abbrev O := Ordinal.{0}

private lemma rows_le_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk : k ≤ level)
    {a b : O} (h : rows k a b) : a ≤ b :=
  Proofs.N61.presented_row_le hR hk h

private lemma rows_refl_of_presents {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (a : O) : rows k a a :=
  RnHardWall.rows_refl_of_allowed hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hkl a

private lemma hardWall_not_rows {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H u y : O} (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level)
    (hu : u ≤ H) (hy : H < y) : ¬ rows k u y := by
  intro h
  exact hH u hu y hy (Proofs.N61.presented_row_down hR hl hkl hk1 h)

private lemma ord_pos_of_ne_zero {x : O} (hx : x ≠ 0) : (0 : O) < x :=
  lt_of_le_of_ne (zero_le : 0 ≤ x) hx.symm

private lemma rows_zero_eq_zero {rows : Rows} {level : ℕ}
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ level) {y : O} (h : rows k 0 y) : y = 0 := by
  by_contra hy0
  have hpos : (0 : O) < y := ord_pos_of_ne_zero hy0
  exact hardWall_not_rows hR hl (hardWall_zero_N hR hl) hk1 hkl le_rfl hpos h

private lemma mul_omega_eq_iSup {H : O} (hH0 : 0 < H) :
    H * ω = ⨆ n : ℕ, H * (n : O) := by
  have hN := Ordinal.isNormal_mul_right hH0
  rw [← Ordinal.iSup_natCast]
  exact hN.map_iSup ⟨ω, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩

/-! ### 1. `MaxIsoCoreN`: Top-Isominimal Hard Walls and Algebraic Closure -/

section MaxIsoCore

variable (rows : Rows) (n : ℕ)

/-- An ordinal `H` belongs to `MaxIsoCoreN rows n` if it is the maximum element of some
nonempty finite `n`-isominimal set `U`. -/
def MaxIsoCoreN : Set O :=
  { H : O | ∃ (U : Finset O) (hU : U.Nonempty), IsominimalN rows n U ∧ U.max' hU = H }

variable {rows n}

theorem maxIsoCoreN_subset_isoCoreN : MaxIsoCoreN rows n ⊆ IsoCoreN rows n := by
  rintro H ⟨U, hU, hIso, rfl⟩
  exact ⟨U, Finset.max'_mem U hU, hIso⟩

theorem maxIsoCoreN_subset_posMinSet : MaxIsoCoreN rows n ⊆ PosMinSet rows n := by
  rintro H ⟨U, hU, hIso, rfl⟩
  exact isominimalN_max_mem_posMinSet hU hIso

theorem maxIsoCoreN_subset_hardWall (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) :
    MaxIsoCoreN rows n ⊆ { H : O | HardWall rows H } := fun _ hH =>
  signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n
    (maxIsoCoreN_subset_posMinSet hH))

theorem zero_mem_maxIsoCoreN : (0 : O) ∈ MaxIsoCoreN rows n := by
  refine ⟨{0}, Finset.singleton_nonempty 0, ?_, Finset.max'_singleton 0⟩
  intro f _ x hx
  rw [Finset.mem_singleton.mp hx]
  exact (zero_le : 0 ≤ f 0)

theorem add_one_mem_maxIsoCoreN {H : O} (hH : H ∈ MaxIsoCoreN rows n) :
    H + 1 ∈ MaxIsoCoreN rows n := by
  rcases hH with ⟨U, hU, hIso, hmax⟩
  let W : Finset O := insert (H + 1) U
  have hW : W.Nonempty := Finset.insert_nonempty _ _
  have hH_mem : H ∈ U := hmax ▸ Finset.max'_mem U hU
  have hW_max : W.max' hW = H + 1 := by
    apply le_antisymm
    · refine Finset.max'_le W hW (H + 1) (fun x hx => ?_)
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact le_rfl
      · exact (hmax ▸ Finset.le_max' U x hxU).trans (le_of_lt (lt_add_one H))
    · exact Finset.le_max' W (H + 1) (Finset.mem_insert_self _ _)
  refine ⟨W, hW, ?_, hW_max⟩
  intro f hf x hx
  have hfU : ∀ u ∈ U, u ≤ f u := hIso f (hf.mono (Finset.subset_insert _ _))
  rcases Finset.mem_insert.mp hx with rfl | hxU
  · have h1 : H ≤ f H := hfU H hH_mem
    have h2 : f H < f (H + 1) :=
      hf.1 H (Finset.mem_insert_of_mem hH_mem) (H + 1) (Finset.mem_insert_self _ _) (lt_add_one H)
    exact Order.add_one_le_of_lt (h1.trans_lt h2)
  · exact hfU x hxU

/-- Hard-wall shift union of any two `n`-isominimal sets (without requiring `0 ∉ U`):
if `H` is a hard wall with `H ∈ V` and `IsominimalN rows n V`, `IsominimalN rows n U`,
then `V ∪ (U.erase 0).image (H + ·)` is `n`-isominimal. -/
theorem isominimalN_shift_union_erase_zero
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hHW : HardWall rows H)
    {V U : Finset O} (hV : IsominimalN rows n V) (hHV : H ∈ V)
    (hU : IsominimalN rows n U) :
    IsominimalN rows n (V ∪ (U.erase 0).image (H + ·)) := by
  let W : Finset O := V ∪ (U.erase 0).image (H + ·)
  intro f hf
  have hfV : ∀ v ∈ V, v ≤ f v := hV f (hf.mono Finset.subset_union_left)
  have hH_le : H ≤ f H := hfV H hHV
  have hH_lt_fHu : ∀ u ∈ U, 0 < u → H < f (H + u) := by
    intro u hu hu0
    have huE : u ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hu0.ne', hu⟩
    have hmem : H + u ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem (H + ·) huE)
    exact hH_le.trans_lt (hf.1 H (Finset.mem_union_left _ hHV) (H + u) hmem
      (lt_add_of_pos_right H hu0))
  let g : O → O := fun u => if u = 0 then 0 else f (H + u) - H
  have hg_pos : ∀ u ∈ U, 0 < u → 0 < g u ∧ H + g u = f (H + u) := by
    intro u hu hu0
    have hlt := hH_lt_fHu u hu hu0
    have hEq : H + (f (H + u) - H) = f (H + u) := Ordinal.add_sub_cancel_of_le hlt.le
    have hg_ne : f (H + u) - H ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hEq
      exact hlt.ne hEq
    exact ⟨by simp [g, hu0.ne', ord_pos_of_ne_zero hg_ne], by simp [g, hu0.ne', hEq]⟩
  have hg_cov : IsCoveringN rows n U g := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases eq_zero_or_pos x with rfl | hx0
      · have hy0 : 0 < y := hxy
        simpa [g] using (hg_pos y hy hy0).1
      · have hy0 : 0 < y := hx0.trans hxy
        have hxE : x ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hx0.ne', hx⟩
        have hyE : y ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hy0.ne', hy⟩
        have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hxE)
        have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hyE)
        have hflt : f (H + x) < f (H + y) :=
          hf.1 (H + x) hHx (H + y) hHy ((add_lt_add_iff_left H).mpr hxy)
        rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hflt
        exact (add_lt_add_iff_left H).mp hflt
    · intro x hx y hy k hk1 hkn hr
      rcases eq_zero_or_pos x with rfl | hx0
      · have hy0 : y = 0 := rows_zero_eq_zero hR hn hk1 hkn hr
        subst hy0
        simpa [g] using rows_refl_of_presents hR hk1 hkn 0
      · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
        have hy0 : 0 < y := hx0.trans_le hxy
        have hxE : x ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hx0.ne', hx⟩
        have hyE : y ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hy0.ne', hy⟩
        have hHx : H + x ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hxE)
        have hHy : H + y ∈ W := Finset.mem_union_right V (Finset.mem_image_of_mem _ hyE)
        have hrH : rows k (H + x) (H + y) :=
          (shift_iff_N hR hn hHW y x hxy k hk1 hkn).mpr hr
        have hrf : rows k (f (H + x)) (f (H + y)) := hf.2 (H + x) hHx (H + y) hHy k hk1 hkn hrH
        rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hrf
        have hg_le : g x ≤ g y := (add_le_add_iff_left H).mp (rows_le_of_presents hR hkn hrf)
        exact (shift_iff_N hR hn hHW (g y) (g x) hg_le k hk1 hkn).mp hrf
  have hg_le : ∀ u ∈ U, u ≤ g u := hU g hg_cov
  intro z hz
  rcases Finset.mem_union.mp hz with hzV | hzImg
  · exact hfV z hzV
  · rcases Finset.mem_image.mp hzImg with ⟨u, huE, rfl⟩
    have hu0 : 0 < u := ord_pos_of_ne_zero (Finset.mem_erase.mp huE).1
    have huU : u ∈ U := (Finset.mem_erase.mp huE).2
    calc
      H + u ≤ H + g u := (add_le_add_iff_left H).mpr (hg_le u huU)
      _ = f (H + u) := (hg_pos u huU hu0).2

/-- `MaxIsoCoreN rows n` is closed under ordinal addition. -/
theorem maxIsoCoreN_add (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H₁ H₂ : O} (hH₁ : H₁ ∈ MaxIsoCoreN rows n) (hH₂ : H₂ ∈ MaxIsoCoreN rows n) :
    H₁ + H₂ ∈ MaxIsoCoreN rows n := by
  rcases eq_zero_or_pos H₂ with rfl | hH₂_pos
  · simpa using hH₁
  · have hHW₁ : HardWall rows H₁ := maxIsoCoreN_subset_hardWall hR hn hH₁
    rcases hH₁ with ⟨U₁, hU₁, hIso₁, hmax₁⟩
    rcases hH₂ with ⟨U₂, hU₂, hIso₂, hmax₂⟩
    have hH₁_mem : H₁ ∈ U₁ := hmax₁ ▸ Finset.max'_mem U₁ hU₁
    have hH₂_mem : H₂ ∈ U₂ := hmax₂ ▸ Finset.max'_mem U₂ hU₂
    let W : Finset O := U₁ ∪ (U₂.erase 0).image (H₁ + ·)
    have hW_iso : IsominimalN rows n W :=
      isominimalN_shift_union_erase_zero hR hn hHW₁ hIso₁ hH₁_mem hIso₂
    have hH₂_in_W : H₁ + H₂ ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (H₁ + ·)
        (Finset.mem_erase.mpr ⟨hH₂_pos.ne', hH₂_mem⟩))
    have hW_ne : W.Nonempty := ⟨H₁ + H₂, hH₂_in_W⟩
    have hW_max : W.max' hW_ne = H₁ + H₂ := by
      apply le_antisymm
      · refine Finset.max'_le W hW_ne (H₁ + H₂) (fun x hx => ?_)
        rcases Finset.mem_union.mp hx with hx₁ | hxImg
        · exact (hmax₁ ▸ Finset.le_max' U₁ x hx₁).trans le_self_add
        · rcases Finset.mem_image.mp hxImg with ⟨u, huE, rfl⟩
          exact (add_le_add_iff_left H₁).mpr (hmax₂ ▸ Finset.le_max' U₂ u (Finset.mem_erase.mp huE).2)
      · exact Finset.le_max' W (H₁ + H₂) hH₂_in_W
    exact ⟨W, hW_ne, hW_iso, hW_max⟩

/-- `MaxIsoCoreN rows n` is closed under right-multiplication by every natural number. -/
theorem maxIsoCoreN_mul_nat (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hH : H ∈ MaxIsoCoreN rows n) (k : ℕ) :
    H * (k : O) ∈ MaxIsoCoreN rows n := by
  induction k with
  | zero => simpa using (zero_mem_maxIsoCoreN (rows := rows) (n := n))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact maxIsoCoreN_add hR hn ih hH

end MaxIsoCore

/-! ### 2. Universal `Min1`-Reach Lifting for `PosMinSet` and `MaxIsoCoreN` -/

section Min1ReachLift

variable {rows : Rows} {n : ℕ}

/-- **Universal `Min1`-reach lifting for `PosMinSet` (`min1_reach_lift_posMinSet`):**
For any pure `presents (· ≤ n) false rows` (`n ≥ 1`), any positive hard wall `H`,
`M := H * ω`, and any `ρ ≥ H` with `rows 1 M (M + ρ + 1)` and `ρ ∈ PosMinSet rows n`:
1. `M + ρ + 1 ∈ PosMinSet rows n`,
2. `HardWall rows (M + ρ + 1)`, and
3. `IsLh (rows 1) M (M + ρ + 1)`. -/
theorem min1_reach_lift_posMinSet
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H ρ : O} (hH : HardWall rows H) (hHpos : 0 < H)
    (hHρ : H ≤ ρ) (hreach : rows 1 (H * ω) (H * ω + ρ + 1))
    (hρ : ρ ∈ PosMinSet rows n) :
    H * ω + ρ + 1 ∈ PosMinSet rows n ∧
    HardWall rows (H * ω + ρ + 1) ∧
    IsLh (rows 1) (H * ω) (H * ω + ρ + 1) := by
  let M : O := H * ω
  have hM_min1 : Min1 (rows 1) M := min1_mul_omega_N hR hn hH hHpos
  have hρ_pos : 0 < ρ := hHpos.trans_le hHρ
  rcases hρ with ⟨m, D, ⟨w, hw_sat, hw_last⟩, hmin⟩
  let V : Finset O := Finset.univ.image w
  have hρ_in_V : ρ ∈ V := Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, hw_last⟩
  have hV_le : ∀ v ∈ V, v ≤ ρ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [← hw_last]
    exact hw_sat.1.monotone (Fin.le_last i)
  let W : Finset O := insert M (insert (M + ρ + 1) ((V.erase 0).image (M + ·)))
  have hW_ne : W.Nonempty := Finset.insert_nonempty _ _
  have hM_in_W : M ∈ W := Finset.mem_insert_self _ _
  have hTop_in_W : M + ρ + 1 ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMρ_in_W : M + ρ ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hρ_pos.ne', hρ_in_V⟩)))
  have hW_max : W.max' hW_ne = M + ρ + 1 := by
    apply le_antisymm
    · refine Finset.max'_le W hW_ne (M + ρ + 1) (fun x hx => ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact le_self_add.trans (le_of_lt (lt_add_one (M + ρ)))
      · rcases Finset.mem_insert.mp hx1 with rfl | hxImg
        · exact le_rfl
        · rcases Finset.mem_image.mp hxImg with ⟨v, hvE, rfl⟩
          have hvρ : v ≤ ρ := hV_le v (Finset.mem_erase.mp hvE).2
          exact ((add_le_add_iff_left M).mpr hvρ).trans (le_of_lt (lt_add_one (M + ρ)))
    · exact Finset.le_max' W (M + ρ + 1) hTop_in_W
  have hTop_mem : M + ρ + 1 ∈ PosMinSet rows n := by
    rw [← hW_max]
    apply max_mem_posMinSet_of_topMinimal hW_ne
    intro f hf
    rw [hW_max]
    have hR1_f : rows 1 (f M) (f (M + ρ + 1)) :=
      hf.2 M hM_in_W (M + ρ + 1) hTop_in_W 1 le_rfl hn hreach
    have hfM_lt_fMρ : f M < f (M + ρ) :=
      hf.1 M hM_in_W (M + ρ) hMρ_in_W (lt_add_of_pos_right M hρ_pos)
    have hfMρ_lt_fTop : f (M + ρ) < f (M + ρ + 1) :=
      hf.1 (M + ρ) hMρ_in_W (M + ρ + 1) hTop_in_W (lt_add_one (M + ρ))
    -- Step 1: `M ≤ f (M + ρ)`.
    have hM_le_fMρ : M ≤ f (M + ρ) := by
      by_contra hlt
      push Not at hlt
      have hfM_lt_M : f M < H * ω := hfM_lt_fMρ.trans hlt
      rw [mul_omega_eq_iSup hHpos] at hfM_lt_M
      rcases Ordinal.lt_iSup_iff.mp hfM_lt_M with ⟨k0, hk0⟩
      let j0 : ℕ := Nat.find (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O))
      have hj0_lt : f M < H * (j0 : O) := Nat.find_spec (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O))
      have hj0_ne : j0 ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, mul_zero] at hj0_lt
        exact not_lt_of_ge (zero_le : 0 ≤ f M) hj0_lt
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
      have hj_le : H * (j : O) ≤ f M := by
        by_contra hlt_j
        push Not at hlt_j
        have hfind : j0 ≤ j := Nat.find_min' (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O)) hlt_j
        omega
      have hj1_lt : f M < H * ((j + 1 : ℕ) : O) := by
        rw [hj] at hj0_lt
        simpa using hj0_lt
      have hHW_j : HardWall rows (H * (j : O)) := hardWall_mul_nat hR hn hH j
      have hHW_j1 : HardWall rows (H * ((j + 1 : ℕ) : O)) := hardWall_mul_nat hR hn hH (j + 1)
      have hfTop_le : f (M + ρ + 1) ≤ H * ((j + 1 : ℕ) : O) := by
        by_contra hgt
        push Not at hgt
        exact hardWall_not_rows hR hn hHW_j1 le_rfl hn hj1_lt.le hgt hR1_f
      have hfMρ_lt_j1 : f (M + ρ) < H * (j : O) + H := by
        have hEq : H * ((j + 1 : ℕ) : O) = H * (j : O) + H := by
          rw [Nat.cast_succ, mul_add, mul_one]
        rw [← hEq]
        exact hfMρ_lt_fTop.trans_le hfTop_le
      let w' : Fin (m + 1) → O := fun i =>
        if w i = 0 then 0 else f (M + w i) - H * (j : O)
      have hw'_pos : ∀ i : Fin (m + 1), 0 < w i →
          0 < w' i ∧ H * (j : O) + w' i = f (M + w i) := by
        intro i hi0
        have hwi_in_W : M + w i ∈ W :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (M + ·)
              (Finset.mem_erase.mpr ⟨hi0.ne', Finset.mem_image_of_mem w (Finset.mem_univ i)⟩)))
        have hlt_i : H * (j : O) < f (M + w i) :=
          hj_le.trans_lt (hf.1 M hM_in_W (M + w i) hwi_in_W (lt_add_of_pos_right M hi0))
        have hEq : H * (j : O) + (f (M + w i) - H * (j : O)) = f (M + w i) :=
          Ordinal.add_sub_cancel_of_le hlt_i.le
        have hne : f (M + w i) - H * (j : O) ≠ 0 := by
          intro h0
          rw [h0, add_zero] at hEq
          exact hlt_i.ne hEq
        exact ⟨by simp [w', hi0.ne', ord_pos_of_ne_zero hne], by simp [w', hi0.ne', hEq]⟩
      have hw'_sat : SatPos rows n m D w' := by
        refine ⟨?_, ?_⟩
        · intro i₁ i₂ hij
          have hltw : w i₁ < w i₂ := hw_sat.1 hij
          rcases eq_zero_or_pos (w i₁) with h0 | hi₁_pos
          · have hi₂_pos : 0 < w i₂ := h0 ▸ hltw
            simpa [w', h0] using (hw'_pos i₂ hi₂_pos).1
          · have hi₂_pos : 0 < w i₂ := hi₁_pos.trans hltw
            have h1W : M + w i₁ ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·)
                  (Finset.mem_erase.mpr ⟨hi₁_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
            have h2W : M + w i₂ ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·)
                  (Finset.mem_erase.mpr ⟨hi₂_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
            have hflt : f (M + w i₁) < f (M + w i₂) :=
              hf.1 (M + w i₁) h1W (M + w i₂) h2W ((add_lt_add_iff_left M).mpr hltw)
            rw [← (hw'_pos i₁ hi₁_pos).2, ← (hw'_pos i₂ hi₂_pos).2] at hflt
            exact (add_lt_add_iff_left (H * (j : O))).mp hflt
        · intro i₁ i₂ r hD
          have hr : rows (r.val + 1) (w i₁) (w i₂) := hw_sat.2 i₁ i₂ r hD
          have hr1 : 1 ≤ r.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
          have hrn : r.val + 1 ≤ n := r.isLt
          rcases eq_zero_or_pos (w i₁) with h0 | hi₁_pos
          · have h20 : w i₂ = 0 := rows_zero_eq_zero hR hn hr1 hrn (h0 ▸ hr)
            simpa [w', h0, h20] using rows_refl_of_presents hR hr1 hrn 0
          · have hle : w i₁ ≤ w i₂ := rows_le_of_presents hR hrn hr
            have hi₂_pos : 0 < w i₂ := hi₁_pos.trans_le hle
            have h1W : M + w i₁ ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·)
                  (Finset.mem_erase.mpr ⟨hi₁_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
            have h2W : M + w i₂ ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·)
                  (Finset.mem_erase.mpr ⟨hi₂_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
            have hrM : rows (r.val + 1) (M + w i₁) (M + w i₂) :=
              (min1_shift_iff_N hR hn hM_min1 (w i₂) (w i₁) hi₁_pos hle (r.val + 1) hr1 hrn).mpr hr
            have hrf : rows (r.val + 1) (f (M + w i₁)) (f (M + w i₂)) :=
              hf.2 (M + w i₁) h1W (M + w i₂) h2W (r.val + 1) hr1 hrn hrM
            rw [← (hw'_pos i₁ hi₁_pos).2, ← (hw'_pos i₂ hi₂_pos).2] at hrf
            have hw'_le : w' i₁ ≤ w' i₂ :=
              (add_le_add_iff_left (H * (j : O))).mp (rows_le_of_presents hR hrn hrf)
            exact (shift_iff_N hR hn hHW_j (w' i₂) (w' i₁) hw'_le (r.val + 1) hr1 hrn).mp hrf
      have hρ_le_w' : ρ ≤ w' (Fin.last m) := hmin w' hw'_sat
      have hlast_eq : H * (j : O) + w' (Fin.last m) = f (M + ρ) := by
        have := (hw'_pos (Fin.last m) (hw_last ▸ hρ_pos)).2
        rwa [hw_last] at this
      have hge : H * (j : O) + H ≤ f (M + ρ) := by
        calc
          H * (j : O) + H ≤ H * (j : O) + ρ := (add_le_add_iff_left _).mpr hHρ
          _ ≤ H * (j : O) + w' (Fin.last m) := (add_le_add_iff_left _).mpr hρ_le_w'
          _ = f (M + ρ) := hlast_eq
      exact hfMρ_lt_j1.not_ge hge
    -- Step 2: `M ≤ f M` by `Min1 (rows 1) M`.
    have hM_le_fM : M ≤ f M := by
      by_contra hlt
      push Not at hlt
      exact min1_not_rows_lt_N hR hn hM_min1 le_rfl hn hlt (hM_le_fMρ.trans hfMρ_lt_fTop.le) hR1_f
    -- Step 3: Shift down by `M` (`min1_shift_iff_N`) to obtain `ρ ≤ f (M + ρ) - M`.
    let w'' : Fin (m + 1) → O := fun i =>
      if w i = 0 then 0 else f (M + w i) - M
    have hw''_pos : ∀ i : Fin (m + 1), 0 < w i →
        0 < w'' i ∧ M + w'' i = f (M + w i) := by
      intro i hi0
      have hwi_in_W : M + w i ∈ W :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (M + ·)
            (Finset.mem_erase.mpr ⟨hi0.ne', Finset.mem_image_of_mem w (Finset.mem_univ i)⟩)))
      have hlt_i : M < f (M + w i) :=
        hM_le_fM.trans_lt (hf.1 M hM_in_W (M + w i) hwi_in_W (lt_add_of_pos_right M hi0))
      have hEq : M + (f (M + w i) - M) = f (M + w i) := Ordinal.add_sub_cancel_of_le hlt_i.le
      have hne : f (M + w i) - M ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hEq
        exact hlt_i.ne hEq
      exact ⟨by simp [w'', hi0.ne', ord_pos_of_ne_zero hne], by simp [w'', hi0.ne', hEq]⟩
    have hw''_sat : SatPos rows n m D w'' := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ hij
        have hltw : w i₁ < w i₂ := hw_sat.1 hij
        rcases eq_zero_or_pos (w i₁) with h0 | hi₁_pos
        · have hi₂_pos : 0 < w i₂ := h0 ▸ hltw
          simpa [w'', h0] using (hw''_pos i₂ hi₂_pos).1
        · have hi₂_pos : 0 < w i₂ := hi₁_pos.trans hltw
          have h1W : M + w i₁ ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·)
                (Finset.mem_erase.mpr ⟨hi₁_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
          have h2W : M + w i₂ ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·)
                (Finset.mem_erase.mpr ⟨hi₂_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
          have hflt : f (M + w i₁) < f (M + w i₂) :=
            hf.1 (M + w i₁) h1W (M + w i₂) h2W ((add_lt_add_iff_left M).mpr hltw)
          rw [← (hw''_pos i₁ hi₁_pos).2, ← (hw''_pos i₂ hi₂_pos).2] at hflt
          exact (add_lt_add_iff_left M).mp hflt
      · intro i₁ i₂ r hD
        have hr : rows (r.val + 1) (w i₁) (w i₂) := hw_sat.2 i₁ i₂ r hD
        have hr1 : 1 ≤ r.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have hrn : r.val + 1 ≤ n := r.isLt
        rcases eq_zero_or_pos (w i₁) with h0 | hi₁_pos
        · have h20 : w i₂ = 0 := rows_zero_eq_zero hR hn hr1 hrn (h0 ▸ hr)
          simpa [w'', h0, h20] using rows_refl_of_presents hR hr1 hrn 0
        · have hle : w i₁ ≤ w i₂ := rows_le_of_presents hR hrn hr
          have hi₂_pos : 0 < w i₂ := hi₁_pos.trans_le hle
          have h1W : M + w i₁ ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·)
                (Finset.mem_erase.mpr ⟨hi₁_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
          have h2W : M + w i₂ ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·)
                (Finset.mem_erase.mpr ⟨hi₂_pos.ne', Finset.mem_image_of_mem w (Finset.mem_univ _)⟩)))
          have hrM : rows (r.val + 1) (M + w i₁) (M + w i₂) :=
            (min1_shift_iff_N hR hn hM_min1 (w i₂) (w i₁) hi₁_pos hle (r.val + 1) hr1 hrn).mpr hr
          have hrf : rows (r.val + 1) (f (M + w i₁)) (f (M + w i₂)) :=
            hf.2 (M + w i₁) h1W (M + w i₂) h2W (r.val + 1) hr1 hrn hrM
          rw [← (hw''_pos i₁ hi₁_pos).2, ← (hw''_pos i₂ hi₂_pos).2] at hrf
          have hw''_le : w'' i₁ ≤ w'' i₂ :=
            (add_le_add_iff_left M).mp (rows_le_of_presents hR hrn hrf)
          exact (min1_shift_iff_N hR hn hM_min1 (w'' i₂) (w'' i₁)
            (hw''_pos i₁ hi₁_pos).1 hw''_le (r.val + 1) hr1 hrn).mp hrf
    have hρ_le_w'' : ρ ≤ w'' (Fin.last m) := hmin w'' hw''_sat
    have hMρ_le : M + ρ ≤ f (M + ρ) := by
      have hlast := (hw''_pos (Fin.last m) (hw_last ▸ hρ_pos)).2
      rw [hw_last] at hlast
      calc
        M + ρ ≤ M + w'' (Fin.last m) := (add_le_add_iff_left M).mpr hρ_le_w''
        _ = f (M + ρ) := hlast
    exact Order.add_one_le_of_lt (hMρ_le.trans_lt hfMρ_lt_fTop)
  have hTop_wall : HardWall rows (M + ρ + 1) :=
    signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hTop_mem)
  have hTop_lh : IsLh (rows 1) M (M + ρ + 1) := by
    refine ⟨hreach, fun y hy => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hardWall_not_rows hR hn hTop_wall le_rfl hn
      (le_self_add.trans (le_of_lt (lt_add_one (M + ρ)))) hgt hy
  exact ⟨hTop_mem, hTop_wall, hTop_lh⟩

/-- **Universal `Min1`-reach lifting for `MaxIsoCoreN` / `IsoCoreN` (`min1_reach_lift_isominimalN`):**
If `H > 0` is a hard wall, `M := H * ω`, `H ≤ ρ`, `rows 1 M (M + ρ + 1)`, and `U` is a nonempty
finite `n`-isominimal set with `U.max' hU = ρ`, then
`W := {M, M + ρ + 1} ∪ (U.erase 0).image (M + ·)` is `n`-isominimal with maximum `M + ρ + 1`.
Hence `M ∈ IsoCoreN rows n`, `∀ u ∈ U, M + u ∈ IsoCoreN rows n`, and
`M + ρ + 1 ∈ MaxIsoCoreN rows n`. -/
theorem min1_reach_lift_isominimalN
    (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H ρ : O} (hH : HardWall rows H) (hHpos : 0 < H)
    (hHρ : H ≤ ρ) (hreach : rows 1 (H * ω) (H * ω + ρ + 1))
    {U : Finset O} (hU : U.Nonempty) (hIso : IsominimalN rows n U) (hmax : U.max' hU = ρ) :
    let M : O := H * ω
    let W : Finset O := insert M (insert (M + ρ + 1) ((U.erase 0).image (M + ·)))
    IsominimalN rows n W ∧
    M ∈ IsoCoreN rows n ∧
    (∀ u ∈ U, M + u ∈ IsoCoreN rows n) ∧
    M + ρ + 1 ∈ MaxIsoCoreN rows n := by
  let M : O := H * ω
  have hM_min1 : Min1 (rows 1) M := min1_mul_omega_N hR hn hH hHpos
  have hρ_pos : 0 < ρ := hHpos.trans_le hHρ
  have hρ_in_U : ρ ∈ U := hmax ▸ Finset.max'_mem U hU
  let W : Finset O := insert M (insert (M + ρ + 1) ((U.erase 0).image (M + ·)))
  have hW_ne : W.Nonempty := Finset.insert_nonempty _ _
  have hM_in_W : M ∈ W := Finset.mem_insert_self _ _
  have hTop_in_W : M + ρ + 1 ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMρ_in_W : M + ρ ∈ W :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hρ_pos.ne', hρ_in_U⟩)))
  have hW_max : W.max' hW_ne = M + ρ + 1 := by
    apply le_antisymm
    · refine Finset.max'_le W hW_ne (M + ρ + 1) (fun x hx => ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact le_self_add.trans (le_of_lt (lt_add_one (M + ρ)))
      · rcases Finset.mem_insert.mp hx1 with rfl | hxImg
        · exact le_rfl
        · rcases Finset.mem_image.mp hxImg with ⟨u, huE, rfl⟩
          have huρ : u ≤ ρ := hmax ▸ Finset.le_max' U u (Finset.mem_erase.mp huE).2
          exact ((add_le_add_iff_left M).mpr huρ).trans (le_of_lt (lt_add_one (M + ρ)))
    · exact Finset.le_max' W (M + ρ + 1) hTop_in_W
  have hW_iso : IsominimalN rows n W := by
    intro f hf
    have hR1_f : rows 1 (f M) (f (M + ρ + 1)) :=
      hf.2 M hM_in_W (M + ρ + 1) hTop_in_W 1 le_rfl hn hreach
    have hfM_lt_fMρ : f M < f (M + ρ) :=
      hf.1 M hM_in_W (M + ρ) hMρ_in_W (lt_add_of_pos_right M hρ_pos)
    have hfMρ_lt_fTop : f (M + ρ) < f (M + ρ + 1) :=
      hf.1 (M + ρ) hMρ_in_W (M + ρ + 1) hTop_in_W (lt_add_one (M + ρ))
    -- Step 1: `M ≤ f (M + ρ)`.
    have hM_le_fMρ : M ≤ f (M + ρ) := by
      by_contra hlt
      push Not at hlt
      have hfM_lt_M : f M < H * ω := hfM_lt_fMρ.trans hlt
      rw [mul_omega_eq_iSup hHpos] at hfM_lt_M
      rcases Ordinal.lt_iSup_iff.mp hfM_lt_M with ⟨k0, hk0⟩
      let j0 : ℕ := Nat.find (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O))
      have hj0_lt : f M < H * (j0 : O) := Nat.find_spec (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O))
      have hj0_ne : j0 ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, mul_zero] at hj0_lt
        exact not_lt_of_ge (zero_le : 0 ≤ f M) hj0_lt
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
      have hj_le : H * (j : O) ≤ f M := by
        by_contra hlt_j
        push Not at hlt_j
        have hfind : j0 ≤ j := Nat.find_min' (⟨k0, hk0⟩ : ∃ k : ℕ, f M < H * (k : O)) hlt_j
        omega
      have hj1_lt : f M < H * ((j + 1 : ℕ) : O) := by
        rw [hj] at hj0_lt
        simpa using hj0_lt
      have hHW_j : HardWall rows (H * (j : O)) := hardWall_mul_nat hR hn hH j
      have hHW_j1 : HardWall rows (H * ((j + 1 : ℕ) : O)) := hardWall_mul_nat hR hn hH (j + 1)
      have hfTop_le : f (M + ρ + 1) ≤ H * ((j + 1 : ℕ) : O) := by
        by_contra hgt
        push Not at hgt
        exact hardWall_not_rows hR hn hHW_j1 le_rfl hn hj1_lt.le hgt hR1_f
      have hfMρ_lt_j1 : f (M + ρ) < H * (j : O) + H := by
        have hEq : H * ((j + 1 : ℕ) : O) = H * (j : O) + H := by
          rw [Nat.cast_succ, mul_add, mul_one]
        rw [← hEq]
        exact hfMρ_lt_fTop.trans_le hfTop_le
      let g : O → O := fun u => if u = 0 then 0 else f (M + u) - H * (j : O)
      have hg_pos : ∀ u ∈ U, 0 < u → 0 < g u ∧ H * (j : O) + g u = f (M + u) := by
        intro u hu hu0
        have huW : M + u ∈ W :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hu0.ne', hu⟩)))
        have hlt_u : H * (j : O) < f (M + u) :=
          hj_le.trans_lt (hf.1 M hM_in_W (M + u) huW (lt_add_of_pos_right M hu0))
        have hEq : H * (j : O) + (f (M + u) - H * (j : O)) = f (M + u) :=
          Ordinal.add_sub_cancel_of_le hlt_u.le
        have hne : f (M + u) - H * (j : O) ≠ 0 := by
          intro h0
          rw [h0, add_zero] at hEq
          exact hlt_u.ne hEq
        exact ⟨by simp [g, hu0.ne', ord_pos_of_ne_zero hne], by simp [g, hu0.ne', hEq]⟩
      have hg_cov : IsCoveringN rows n U g := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases eq_zero_or_pos x with rfl | hx0
          · simpa [g] using (hg_pos y hy hxy).1
          · have hy0 : 0 < y := hx0.trans hxy
            have hxW : M + x ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hx0.ne', hx⟩)))
            have hyW : M + y ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hy0.ne', hy⟩)))
            have hflt : f (M + x) < f (M + y) :=
              hf.1 (M + x) hxW (M + y) hyW ((add_lt_add_iff_left M).mpr hxy)
            rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hflt
            exact (add_lt_add_iff_left (H * (j : O))).mp hflt
        · intro x hx y hy k hk1 hkn hr
          rcases eq_zero_or_pos x with rfl | hx0
          · have hy0 : y = 0 := rows_zero_eq_zero hR hn hk1 hkn hr
            subst hy0
            simpa [g] using rows_refl_of_presents hR hk1 hkn 0
          · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
            have hy0 : 0 < y := hx0.trans_le hxy
            have hxW : M + x ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hx0.ne', hx⟩)))
            have hyW : M + y ∈ W :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hy0.ne', hy⟩)))
            have hrM : rows k (M + x) (M + y) :=
              (min1_shift_iff_N hR hn hM_min1 y x hx0 hxy k hk1 hkn).mpr hr
            have hrf : rows k (f (M + x)) (f (M + y)) := hf.2 (M + x) hxW (M + y) hyW k hk1 hkn hrM
            rw [← (hg_pos x hx hx0).2, ← (hg_pos y hy hy0).2] at hrf
            have hg_le : g x ≤ g y :=
              (add_le_add_iff_left (H * (j : O))).mp (rows_le_of_presents hR hkn hrf)
            exact (shift_iff_N hR hn hHW_j (g y) (g x) hg_le k hk1 hkn).mp hrf
      have hρ_le_g : ρ ≤ g ρ := hIso g hg_cov ρ hρ_in_U
      have hge : H * (j : O) + H ≤ f (M + ρ) := by
        calc
          H * (j : O) + H ≤ H * (j : O) + ρ := (add_le_add_iff_left _).mpr hHρ
          _ ≤ H * (j : O) + g ρ := (add_le_add_iff_left _).mpr hρ_le_g
          _ = f (M + ρ) := (hg_pos ρ hρ_in_U hρ_pos).2
      exact hfMρ_lt_j1.not_ge hge
    -- Step 2: `M ≤ f M`.
    have hM_le_fM : M ≤ f M := by
      by_contra hlt
      push Not at hlt
      exact min1_not_rows_lt_N hR hn hM_min1 le_rfl hn hlt (hM_le_fMρ.trans hfMρ_lt_fTop.le) hR1_f
    -- Step 3: Shift down by `M` (`min1_shift_iff_N`) on all of `U`.
    let g' : O → O := fun u => if u = 0 then 0 else f (M + u) - M
    have hg'_pos : ∀ u ∈ U, 0 < u → 0 < g' u ∧ M + g' u = f (M + u) := by
      intro u hu hu0
      have huW : M + u ∈ W :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hu0.ne', hu⟩)))
      have hlt_u : M < f (M + u) :=
        hM_le_fM.trans_lt (hf.1 M hM_in_W (M + u) huW (lt_add_of_pos_right M hu0))
      have hEq : M + (f (M + u) - M) = f (M + u) := Ordinal.add_sub_cancel_of_le hlt_u.le
      have hne : f (M + u) - M ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hEq
        exact hlt_u.ne hEq
      exact ⟨by simp [g', hu0.ne', ord_pos_of_ne_zero hne], by simp [g', hu0.ne', hEq]⟩
    have hg'_cov : IsCoveringN rows n U g' := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases eq_zero_or_pos x with rfl | hx0
        · simpa [g'] using (hg'_pos y hy hxy).1
        · have hy0 : 0 < y := hx0.trans hxy
          have hxW : M + x ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hx0.ne', hx⟩)))
          have hyW : M + y ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hy0.ne', hy⟩)))
          have hflt : f (M + x) < f (M + y) :=
            hf.1 (M + x) hxW (M + y) hyW ((add_lt_add_iff_left M).mpr hxy)
          rw [← (hg'_pos x hx hx0).2, ← (hg'_pos y hy hy0).2] at hflt
          exact (add_lt_add_iff_left M).mp hflt
      · intro x hx y hy k hk1 hkn hr
        rcases eq_zero_or_pos x with rfl | hx0
        · have hy0 : y = 0 := rows_zero_eq_zero hR hn hk1 hkn hr
          subst hy0
          simpa [g'] using rows_refl_of_presents hR hk1 hkn 0
        · have hxy : x ≤ y := rows_le_of_presents hR hkn hr
          have hy0 : 0 < y := hx0.trans_le hxy
          have hxW : M + x ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hx0.ne', hx⟩)))
          have hyW : M + y ∈ W :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hy0.ne', hy⟩)))
          have hrM : rows k (M + x) (M + y) :=
            (min1_shift_iff_N hR hn hM_min1 y x hx0 hxy k hk1 hkn).mpr hr
          have hrf : rows k (f (M + x)) (f (M + y)) := hf.2 (M + x) hxW (M + y) hyW k hk1 hkn hrM
          rw [← (hg'_pos x hx hx0).2, ← (hg'_pos y hy hy0).2] at hrf
          have hg'_le : g' x ≤ g' y :=
            (add_le_add_iff_left M).mp (rows_le_of_presents hR hkn hrf)
          exact (min1_shift_iff_N hR hn hM_min1 (g' y) (g' x)
            (hg'_pos x hx hx0).1 hg'_le k hk1 hkn).mp hrf
    have hg'_le : ∀ u ∈ U, u ≤ g' u := hIso g' hg'_cov
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact hM_le_fM
    · rcases Finset.mem_insert.mp hz1 with rfl | hzImg
      · have hMρ_le : M + ρ ≤ f (M + ρ) := by
          calc
            M + ρ ≤ M + g' ρ := (add_le_add_iff_left M).mpr (hg'_le ρ hρ_in_U)
            _ = f (M + ρ) := (hg'_pos ρ hρ_in_U hρ_pos).2
        exact Order.add_one_le_of_lt (hMρ_le.trans_lt hfMρ_lt_fTop)
      · rcases Finset.mem_image.mp hzImg with ⟨u, huE, rfl⟩
        have hu0 : 0 < u := ord_pos_of_ne_zero (Finset.mem_erase.mp huE).1
        have huU : u ∈ U := (Finset.mem_erase.mp huE).2
        calc
          M + u ≤ M + g' u := (add_le_add_iff_left M).mpr (hg'_le u huU)
          _ = f (M + u) := (hg'_pos u huU hu0).2
  refine ⟨hW_iso, ⟨W, hM_in_W, hW_iso⟩, ?_, ⟨W, hW_ne, hW_iso, hW_max⟩⟩
  intro u hu
  rcases eq_zero_or_pos u with rfl | hu0
  · rw [add_zero]
    exact ⟨W, hM_in_W, hW_iso⟩
  · exact ⟨W, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (M + ·) (Finset.mem_erase.mpr ⟨hu0.ne', hu⟩))), hW_iso⟩

end Min1ReachLift

/-! ### Section 3. Universal root-absorbing `Mul-ω` closure -/

section MulOmegaRootLift

theorem mul_omega_lift_posMinSet_of_root_absorb
    {rows : ℕ → O → O → Prop} {n : ℕ}
    (hR : presents (· ≤ n) false rows)
    (hn : 1 ≤ n)
    {H : O} (hH_pos : 0 < H) (hH_hw : HardWall rows H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_posMin : H ∈ PosMinSet rows n) :
    H * (ω + 1) + 1 ∈ PosMinSet rows n ∧
    HardWall rows (H * (ω + 1) + 1) ∧
    IsLh (rows 1) (H * ω) (H * (ω + 1) + 1) := by
  have hReach : rows 1 (H * ω) (H * ω + H + 1) := by
    have h := rows1_mul_omega_add_self_add_one_of_root_absorb hR hn hH_hw hH_pos hH_abs (H + 1) le_rfl
    simpa [add_assoc] using h
  have hLift := min1_reach_lift_posMinSet hR hn hH_hw hH_pos (le_refl H) hReach hH_posMin
  simpa [mul_add, mul_one] using hLift

theorem mul_omega_lift_maxIsoCoreN_of_root_absorb
    {rows : ℕ → O → O → Prop} {n : ℕ}
    (hR : presents (· ≤ n) false rows)
    (hn : 1 ≤ n)
    {H : O} (hH_pos : 0 < H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_max : H ∈ MaxIsoCoreN rows n) :
    H * ω ∈ IsoCoreN rows n ∧
    H * (ω + 1) ∈ IsoCoreN rows n ∧
    H * (ω + 1) + 1 ∈ MaxIsoCoreN rows n := by
  have hH_hw : HardWall rows H := maxIsoCoreN_subset_hardWall hR hn hH_max
  rcases hH_max with ⟨U, hU_ne, hU_iso, hU_max⟩
  have hReach : rows 1 (H * ω) (H * ω + H + 1) := by
    have h := rows1_mul_omega_add_self_add_one_of_root_absorb hR hn hH_hw hH_pos hH_abs (H + 1) le_rfl
    simpa [add_assoc] using h
  have hLift := min1_reach_lift_isominimalN hR hn hH_hw hH_pos (le_refl H) hReach hU_ne hU_iso hU_max
  have hH_in_U : H ∈ U := by
    rw [← hU_max]
    exact Finset.max'_mem U hU_ne
  refine ⟨hLift.2.1, ?_, ?_⟩
  · simpa [mul_add, mul_one] using hLift.2.2.1 H hH_in_U
  · simpa [mul_add, mul_one] using hLift.2.2.2

end MulOmegaRootLift

/-! ### Section 4. Universal `Mul-ω` closure of `prevWallSup rows H₀` and Branch-1 `IsLeastOutsideIsoCore` -/

section ClosureOfLeastThresholds

/-- If `H₀` is the least non-`PosMinSet` hard wall with `δ := prevWallSup rows H₀`, then every
positive root-absorbing hard wall `H < δ` satisfies `H * ω < δ` and `H * (ω + 1) + 1 < δ`.
In particular `δ` can never equal `H * ω` for any root-absorbing hard wall `H < δ`. -/
theorem leastNonPosWall_root_closed_mul_omega
    {rows : ℕ → O → O → Prop} {n : ℕ}
    (hR : presents (· ≤ n) false rows)
    (hn : 1 ≤ n)
    {H₀ : O} (hLeast : IsLeastNonPosWall rows n H₀)
    {H : O} (hH_pos : 0 < H) (hH_hw : HardWall rows H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_lt : H < prevWallSup rows H₀) :
    H * ω < prevWallSup rows H₀ ∧ H * (ω + 1) + 1 < prevWallSup rows H₀ := by
  set δ := prevWallSup rows H₀
  have hδ_prin : Ordinal.IsPrincipal (· + ·) δ := leastNonPosWall_sup_isPrincipal hR hn hLeast
  have hδ_lt_H₀ : δ < H₀ := leastNonPosWall_sup_lt hR hn hLeast
  have hδ_lim : IsLimitOfHardWalls rows δ := leastNonPosWall_sup_isLimitOfHardWalls hR hn hLeast
  have hH_lt_H₀ : H < H₀ := hH_lt.trans hδ_lt_H₀
  have hH_posMin : H ∈ PosMinSet rows n := hLeast.2.2 H hH_lt_H₀ hH_hw
  have hLift := mul_omega_lift_posMinSet_of_root_absorb hR hn hH_pos hH_hw hH_abs hH_posMin
  -- Because `δ` is additively principal and `H < δ`, `H * k < δ` for all `k : ℕ`, so `H * ω ≤ δ`.
  have hH_mul_nat_lt : ∀ k : ℕ, H * (k : O) < δ := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      exact hH_pos.trans hH_lt
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact hδ_prin ih hH_lt
  have hHω_le : H * ω ≤ δ := by
    rw [mul_omega_eq_iSup hH_pos]
    exact Ordinal.iSup_le (fun k => (hH_mul_nat_lt k).le)
  -- `H * ω = δ` is impossible because `IsLh (rows 1) (H * ω) (H * (ω + 1) + 1)` would force
  -- `H * (ω + 1) + 1 ≤ H₀` (or `H₀ = H * (ω + 1) + 1`), contradicting `H₀ ∉ PosMinSet`.
  have hHω_lt : H * ω < δ := by
    rcases hHω_le.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hTop_hw : HardWall rows (H * (ω + 1) + 1) := hLift.2.1
      have hTop_posMin : H * (ω + 1) + 1 ∈ PosMinSet rows n := hLift.1
      have hδ_lt_Top : δ < H * (ω + 1) + 1 := by
        rw [← heq]
        calc
          H * ω < H * ω + H := lt_add_of_pos_right (H * ω) hH_pos
          _ = H * (ω + 1) := by rw [mul_add, mul_one]
          _ < H * (ω + 1) + 1 := Order.lt_add_one_iff.mpr le_rfl
      have hH₀_isLh : IsLh (rows 1) δ H₀ := leastNonPosWall_isLh hR hn hLeast
      have hTop_isLh : IsLh (rows 1) δ (H * (ω + 1) + 1) := by
        simpa [heq] using hLift.2.2
      have hEqTop : H₀ = H * (ω + 1) + 1 :=
        le_antisymm (hTop_isLh.2 hH₀_isLh.1) (hH₀_isLh.2 hTop_isLh.1)
      exact hLeast.2.1 (hEqTop ▸ hTop_posMin)
  -- Since `δ` is a limit of hard walls and `H * ω < δ`, there is a hard wall `h ∈ (H * ω, δ)`.
  -- By `no_hardWall_in_mul_omega_gap_N`, `H * (ω + 1) + 1 ≤ h < δ`.
  rcases hδ_lim.2 (H * ω) hHω_lt with ⟨h, hHω_lt_h, hh_lt_δ, hh_hw⟩
  have hTop_le_h : H * (ω + 1) + 1 ≤ h := by
    by_contra hlt'
    push Not at hlt'
    have hle : h ≤ H * (ω + 1) := Order.lt_add_one_iff.mp hlt'
    exact no_hardWall_in_mul_omega_gap_N hR hn hH_hw hH_pos hH_abs hHω_lt_h.le hle hh_hw
  exact ⟨hHω_lt, hTop_le_h.trans_lt hh_lt_δ⟩

/-- `α₀` is the least ordinal outside `IsoCoreN rows n`. -/
def IsLeastOutsideIsoCore (rows : ℕ → O → O → Prop) (n : ℕ) (α₀ : O) : Prop :=
  α₀ ∉ IsoCoreN rows n ∧ ∀ β < α₀, β ∈ IsoCoreN rows n

/-- Branch-1 closure of `IsLeastOutsideIsoCore`: if `α₀` is the least ordinal outside
`IsoCoreN rows n` and `Min1 (rows 1) α₀`, then for every positive root-absorbing
`H ∈ MaxIsoCoreN rows n` with `H < α₀`, both `H * ω < α₀` and `H * (ω + 1) + 1 < α₀`. -/
theorem leastOutside_closed_mul_omega_of_min1
    {rows : ℕ → O → O → Prop} {n : ℕ}
    (hR : presents (· ≤ n) false rows)
    (hn : 1 ≤ n)
    {α₀ : O} (hLeast : IsLeastOutsideIsoCore rows n α₀)
    (hMin1 : Min1 (rows 1) α₀)
    {H : O} (hH_pos : 0 < H)
    (hH_abs : root (rows 1) H + H = H)
    (hH_max : H ∈ MaxIsoCoreN rows n) (hH_lt : H < α₀) :
    H * ω < α₀ ∧ H * (ω + 1) + 1 < α₀ := by
  have hH_hw : HardWall rows H := maxIsoCoreN_subset_hardWall hR hn hH_max
  rcases hH_max with ⟨U, hU_ne, hU_iso, hU_max⟩
  -- Step 1: For any `u < α₀`, `H + u < α₀` (otherwise `α₀ = H + v` for some `v < α₀`,
  -- putting `α₀ ∈ IsoCoreN` via `isominimalN_shift_union_erase_zero`).
  have hAdd_lt : ∀ u < α₀, H + u < α₀ := by
    intro u hu
    by_contra hge
    push Not at hge
    -- Write `α₀ = H + v` with `v ≤ u < α₀`.
    have hH_le_α₀ : H ≤ α₀ := hH_lt.le
    set v := α₀ - H
    have hHv : H + v = α₀ := Ordinal.add_sub_cancel_of_le hH_le_α₀
    have hv_le_u : v ≤ u := (add_le_add_iff_left H).mp (hHv.symm ▸ hge)
    have hv_lt : v < α₀ := hv_le_u.trans_lt hu
    rcases hLeast.2 v hv_lt with ⟨V, hvV, hV_iso⟩
    have hH_mem_U : H ∈ U := hU_max ▸ Finset.max'_mem U hU_ne
    have hW_iso := isominimalN_shift_union_erase_zero hR hn hH_hw hU_iso hH_mem_U hV_iso
    have hα₀_mem : α₀ ∈ U ∪ (V.erase 0).image (H + ·) := by
      rcases eq_zero_or_pos v with hv0 | hv0
      · exfalso
        have : H = α₀ := by simpa [hv0] using hHv
        exact hH_lt.ne this
      · apply Finset.mem_union_right
        rw [← hHv]
        exact Finset.mem_image_of_mem (H + ·) (Finset.mem_erase.mpr ⟨hv0.ne', hvV⟩)
    exact hLeast.1 ⟨U ∪ (V.erase 0).image (H + ·), hα₀_mem, hW_iso⟩
  -- Step 2: By induction `H * k < α₀` for all `k : ℕ` (using `H * (k + 1) = H + H * k`),
  -- hence `H * ω ≤ α₀`.
  have hH_mul_nat_lt : ∀ k : ℕ, H * (k : O) < α₀ := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      exact hH_pos.trans hH_lt
    | succ k ih =>
      have hEq : H * ((k + 1 : ℕ) : O) = H + H * (k : O) := by
        calc
          H * ((k + 1 : ℕ) : O) = H * ((1 + k : ℕ) : O) := by rw [Nat.add_comm]
          _ = H * (1 + (k : O)) := by rw [Nat.cast_add, Nat.cast_one]
          _ = H + H * (k : O) := by rw [mul_add, mul_one]
      rw [hEq]
      exact hAdd_lt (H * (k : O)) ih
  have hHω_le : H * ω ≤ α₀ := by
    rw [mul_omega_eq_iSup hH_pos]
    exact Ordinal.iSup_le (fun k => (hH_mul_nat_lt k).le)
  -- Step 3: `H * ω ∈ IsoCoreN rows n` by `mul_omega_lift_maxIsoCoreN_of_root_absorb`,
  -- so `H * ω ≠ α₀`, hence `H * ω < α₀`.
  have hLift := mul_omega_lift_maxIsoCoreN_of_root_absorb hR hn hH_pos hH_abs ⟨U, hU_ne, hU_iso, hU_max⟩
  have hHω_lt : H * ω < α₀ := lt_of_le_of_ne hHω_le (fun heq => hLeast.1 (heq ▸ hLift.1))
  -- Step 4: Since `Min1 (rows 1) α₀`, `rows 1 (H * ω) (H * (ω + 1) + 1)` and `H * ω < α₀`
  -- force `H * (ω + 1) + 1 ≤ α₀` (by `min1_not_rows_lt_N`), and `H * (ω + 1) + 1 ∈ MaxIsoCoreN ⊆ IsoCoreN`
  -- forces strict inequality `H * (ω + 1) + 1 < α₀`.
  have hReach : rows 1 (H * ω) (H * (ω + 1) + 1) := by
    have h := rows1_mul_omega_add_self_add_one_of_root_absorb hR hn hH_hw hH_pos hH_abs (H + 1) le_rfl
    simpa [mul_add, mul_one, add_assoc] using h
  have hTop_le : H * (ω + 1) + 1 ≤ α₀ := by
    by_contra hlt'
    push Not at hlt'
    exact min1_not_rows_lt_N hR hn hMin1 le_rfl hn hHω_lt hlt'.le hReach
  have hTop_in_core : H * (ω + 1) + 1 ∈ IsoCoreN rows n :=
    maxIsoCoreN_subset_isoCoreN hLift.2.2
  have hTop_lt : H * (ω + 1) + 1 < α₀ :=
    lt_of_le_of_ne hTop_le (fun heq => hLeast.1 (heq ▸ hTop_in_core))
  exact ⟨hHω_lt, hTop_lt⟩

end ClosureOfLeastThresholds

/-! ### Section 5. All-`n` `T · ω^(n+1)` `3`-isominimal witnesses in pure `R₃` -/

section Walls3OmegaPowIsominimal

/-- Explicit `(n + 4)`-element vector for the `T · ω^(n+1)` wave:
`0 ↦ M`, `1 ↦ M + a₀`, `2 ↦ M + T`, `k + 3 ↦ M + T + (k + 1)` (`0 ≤ k ≤ n`),
where `M = T * ω^(n + 1)`. -/
noncomputable def towerVec (T a₀ : O) (n : ℕ) (i : Fin (n + 4)) : O :=
  let M : O := T * ω ^ ((n + 1 : ℕ) : O)
  if i.val = 0 then M
  else if i.val = 1 then M + a₀
  else if i.val = 2 then M + T
  else M + T + ((i.val - 2 : ℕ) : O)

lemma towerVec_strictMono {T a₀ : O} (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < T) (n : ℕ) :
    StrictMono (towerVec T a₀ n) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  unfold towerVec
  dsimp only
  split_ifs with hi0 hj0 hj1 hj2 hi1 hj1' hj2' hi2 hj2''
  · omega
  · exact lt_add_of_pos_right _ ha₀_pos
  · exact lt_add_of_pos_right _ (ha₀_pos.trans ha₀_lt)
  · have hpos : (0 : O) < ((j.val - 2 : ℕ) : O) := by
      have hj3 : 0 < j.val - 2 := by omega
      simpa using (Nat.cast_lt (α := O)).mpr hj3
    calc
      T * ω ^ ((n + 1 : ℕ) : O)
        < T * ω ^ ((n + 1 : ℕ) : O) + T := lt_add_of_pos_right _ (ha₀_pos.trans ha₀_lt)
      _ < T * ω ^ ((n + 1 : ℕ) : O) + T + ((j.val - 2 : ℕ) : O) := lt_add_of_pos_right _ hpos
  · omega
  · omega
  · exact (add_lt_add_iff_left _).mpr ha₀_lt
  · have hpos : (0 : O) < ((j.val - 2 : ℕ) : O) := by
      have hj3 : 0 < j.val - 2 := by omega
      simpa using (Nat.cast_lt (α := O)).mpr hj3
    calc
      T * ω ^ ((n + 1 : ℕ) : O) + a₀
        < T * ω ^ ((n + 1 : ℕ) : O) + T := (add_lt_add_iff_left _).mpr ha₀_lt
      _ < T * ω ^ ((n + 1 : ℕ) : O) + T + ((j.val - 2 : ℕ) : O) := lt_add_of_pos_right _ hpos
  · omega
  · omega
  · omega
  · have hpos : (0 : O) < ((j.val - 2 : ℕ) : O) := by
      have hj3 : 0 < j.val - 2 := by omega
      simpa using (Nat.cast_lt (α := O)).mpr hj3
    exact lt_add_of_pos_right _ hpos
  · omega
  · omega
  · omega
  · have hsub : i.val - 2 < j.val - 2 := by omega
    exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hsub)

/-- For the first proper `R 3`-pair `(a₀, T)` (so `0 < a₀ < T`, `R 3 a₀ T`, and `RowTargetsAbove R 3 T`,
meaning `T` is the least ordinal with a proper `R 3`-predecessor, and `a₀` is the least such predecessor
for `T`, or more generally any `(a₀, T)` where `{a₀, T}` is `3`-isominimal and `RowTargetsAbove R 3 T`),
for every `n : ℕ`, the `(n + 4)`-element set `Finset.univ.image (towerVec T a₀ n)` is `3`-isominimal. -/
theorem walls3_omega_pow_isominimalN
    {R : ℕ → O → O → Prop}
    (hR : presents (· ≤ 3) false R)
    {a₀ T : O}
    (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < T) (hR3 : R 3 a₀ T)
    (hRow : RowTargetsAbove R 3 T)
    (ha₀_min : ∀ a < T, R 3 a T → a₀ ≤ a)
    (n : ℕ) :
    let M : O := T * ω ^ ((n + 1 : ℕ) : O)
    let H : O := M + T + ((n + 1 : ℕ) : O)
    let U : Finset O := Finset.univ.image (towerVec T a₀ n)
    IsominimalN R 3 U ∧
    M ∈ IsoCoreN R 3 ∧
    M + a₀ ∈ IsoCoreN R 3 ∧
    M + T ∈ IsoCoreN R 3 ∧
    (∀ k : ℕ, k ≤ n + 1 → M + T + (k : O) ∈ IsoCoreN R 3) ∧
    H ∈ MaxIsoCoreN R 3 := by
  intro M H U
  have hTower := walls3_omega_pow_tower hR hRow ha₀_lt hR3 n
  -- `hTower` gives:
  -- 1: `R 1 M (M + (T + (n + 1)))`
  -- 2: `Min1 (R 1) M`
  -- 3: `M + (T + (n + 1)) ∈ PosMinSet R 3`
  -- 4: `HardWall R (M + (T + (n + 1)))`
  -- 5: `IsLh (R 1) M (M + (T + (n + 1)))`
  -- 6: `∀ h ≤ M + (T + (n + 1)), HardWall R h → h ∈ PosMinSet R 3`
  -- 7: `∀ v : Fin (n + 4) → O, (StrictMono v ∧ ∀ i j k, posDemandD n i j k = true → R (k.val + 1) (v i) (v j)) → M + (T + (n + 1)) ≤ v ⟨n + 3, by omega⟩`
  have hH_eq : M + (T + ((n + 1 : ℕ) : O)) = H := by
    simp only [H, add_assoc]
  have hR1_MH : R 1 M H := hH_eq ▸ hTower.1
  have hM_min1 : Min1 (R 1) M := hTower.2.1
  have hLower := hTower.2.2.2.2.2.2
  have hVecMono : StrictMono (towerVec T a₀ n) := towerVec_strictMono ha₀_pos ha₀_lt n
  have hM_val : towerVec T a₀ n ⟨0, by omega⟩ = M := by
    simp [towerVec, M]
  have h1_val : towerVec T a₀ n ⟨1, by omega⟩ = M + a₀ := by
    simp [towerVec, M]
  have h2_val : towerVec T a₀ n ⟨2, by omega⟩ = M + T := by
    simp [towerVec, M]
  have hLast_val : towerVec T a₀ n ⟨n + 3, by omega⟩ = H := by
    simp [towerVec, M, H]
  have hR3_shift : R 3 (M + a₀) (M + T) :=
    (min1_shift_iff_N hR (by decide : 1 ≤ 3) hM_min1 T a₀ ha₀_pos ha₀_lt.le 3 (by decide) (by decide)).mpr hR3
  -- Prove `IsominimalN R 3 U`.
  have hU_iso : IsominimalN R 3 U := by
    intro f hf
    -- Define `v : Fin (n + 4) → O := f ∘ towerVec T a₀ n`.
    let v : Fin (n + 4) → O := fun i => f (towerVec T a₀ n i)
    have hv_mono : StrictMono v := by
      intro i j hij
      exact hf.1 (towerVec T a₀ n i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (towerVec T a₀ n j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (hVecMono hij)
    have hv_dem : ∀ (i j : Fin (n + 4)) (k : Fin 3),
        posDemandD n i j k = true → R (k.val + 1) (v i) (v j) := by
      intro i j k hdem
      unfold posDemandD at hdem
      rw [decide_eq_true_iff] at hdem
      rcases hdem with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · have hvi : v i = f M := by
          dsimp only [v, towerVec]
          rw [if_pos hi]
        have hvj : v j = f H := by
          dsimp only [v, towerVec]
          have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          have hj2 : j.val ≠ 2 := by omega
          rw [if_neg hj0, if_neg hj1, if_neg hj2]
          have hsub : j.val - 2 = n + 1 := by omega
          rw [hsub]
        rw [hvi, hvj, hk]
        have hmem0 : M ∈ U := hM_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmemH : H ∈ U := hLast_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hf.2 M hmem0 H hmemH 1 (by decide) (by decide) hR1_MH
      · have hvi : v i = f (M + a₀) := by
          dsimp only [v, towerVec]
          have hi0 : i.val ≠ 0 := by omega
          rw [if_neg hi0, if_pos hi]
        have hvj : v j = f (M + T) := by
          dsimp only [v, towerVec]
          have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          rw [if_neg hj0, if_neg hj1, if_pos hj]
        rw [hvi, hvj, hk]
        have hmem1 : M + a₀ ∈ U := h1_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmem2 : M + T ∈ U := h2_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hf.2 (M + a₀) hmem1 (M + T) hmem2 3 (by decide) (by decide) hR3_shift
    -- Step 1: `H ≤ v (n + 3)`.
    have hH_le_vLast : H ≤ v ⟨n + 3, by omega⟩ := by
      rw [← hH_eq]
      exact hLower v ⟨hv_mono, hv_dem⟩
    -- Step 2: `M ≤ v 0` (since `R 1 (v 0) (v (n + 3))` and `Min1 (R 1) M` forbids `v 0 < M < H ≤ v (n + 3)`).
    have hv0_r1_vLast : R 1 (v ⟨0, by omega⟩) (v ⟨n + 3, by omega⟩) := by
      have hdem : posDemandD n ⟨0, by omega⟩ ⟨n + 3, by omega⟩ ⟨0, by decide⟩ = true := by
        simp [posDemandD]
      simpa using hv_dem ⟨0, by omega⟩ ⟨n + 3, by omega⟩ ⟨0, by decide⟩ hdem
    have hM_le_v0 : M ≤ v ⟨0, by omega⟩ := by
      by_contra hlt
      push Not at hlt
      have hM_lt_vLast : M < v ⟨n + 3, by omega⟩ := by
        have hM_lt_H : M < H := by
          have hn1 : (0 : O) < ((n + 1 : ℕ) : O) := by
            simp
          calc
            M < M + T := lt_add_of_pos_right M (ha₀_pos.trans ha₀_lt)
            _ < M + T + ((n + 1 : ℕ) : O) := lt_add_of_pos_right _ hn1
        exact hM_lt_H.trans_le hH_le_vLast
      exact min1_not_rows_lt_N hR (by decide : 1 ≤ 3) hM_min1 le_rfl (by decide : 1 ≤ 3)
        hlt hM_lt_vLast.le hv0_r1_vLast
    -- Step 3: `M + a₀ ≤ v 1` and `M + T ≤ v 2`.
    have hv1_r3_v2 : R 3 (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) := by
      have hdem : posDemandD n ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by decide⟩ = true := by
        simp [posDemandD]
      simpa using hv_dem ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by decide⟩ hdem
    have hM_lt_v1 : M < v ⟨1, by omega⟩ :=
      hM_le_v0.trans_lt (hv_mono (show (0 : ℕ) < 1 by omega))
    have hv1_lt_v2 : v ⟨1, by omega⟩ < v ⟨2, by omega⟩ :=
      hv_mono (show (1 : ℕ) < 2 by omega)
    set y₁ := v ⟨1, by omega⟩ - M
    set y₂ := v ⟨2, by omega⟩ - M
    have hy₁_eq : M + y₁ = v ⟨1, by omega⟩ := Ordinal.add_sub_cancel_of_le hM_lt_v1.le
    have hy₂_eq : M + y₂ = v ⟨2, by omega⟩ := Ordinal.add_sub_cancel_of_le (hM_lt_v1.trans hv1_lt_v2).le
    have hy₁_pos : 0 < y₁ := by
      by_contra h0
      push Not at h0
      have : y₁ = 0 := le_antisymm h0 (zero_le : 0 ≤ y₁)
      rw [this, add_zero] at hy₁_eq
      exact hM_lt_v1.ne hy₁_eq
    have hy₁_lt_y₂ : y₁ < y₂ := by
      have : M + y₁ < M + y₂ := by rw [hy₁_eq, hy₂_eq]; exact hv1_lt_v2
      exact (add_lt_add_iff_left M).mp this
    have hy₁_r3_y₂ : R 3 y₁ y₂ := by
      have h' : R 3 (M + y₁) (M + y₂) := by rw [hy₁_eq, hy₂_eq]; exact hv1_r3_v2
      exact (min1_shift_iff_N hR (by decide : 1 ≤ 3) hM_min1 y₂ y₁ hy₁_pos hy₁_lt_y₂.le 3 (by decide) (by decide)).mp h'
    have hT_le_y₂ : T ≤ y₂ := hRow y₁ y₂ hy₁_lt_y₂ hy₁_r3_y₂
    have hMT_le_v2 : M + T ≤ v ⟨2, by omega⟩ := by
      rw [← hy₂_eq]
      exact (add_le_add_iff_left M).mpr hT_le_y₂
    have hTW : HardWall R T := by
      have hPair := first_proper_rowN_pair_isominimal (by decide : 1 ≤ 3) hR hRow ha₀_lt hR3
        (fun a ha h => not_lt_of_ge (ha₀_min a (ha.trans ha₀_lt) h) ha)
      exact hPair.2.1
    have ha₀_le_y₁ : a₀ ≤ y₁ := by
      rcases hT_le_y₂.lt_or_eq with hTlt | hTeq
      · by_contra hlt
        push Not at hlt
        exact hardWall_not_rows hR (by decide : 1 ≤ 3) hTW (by decide : 1 ≤ 3) le_rfl
          (hlt.trans ha₀_lt).le hTlt hy₁_r3_y₂
      · exact ha₀_min y₁ (hTeq ▸ hy₁_lt_y₂) (hTeq ▸ hy₁_r3_y₂)
    have hMa₀_le_v1 : M + a₀ ≤ v ⟨1, by omega⟩ := by
      rw [← hy₁_eq]
      exact (add_le_add_iff_left M).mpr ha₀_le_y₁
    -- Step 4: By induction on `m : ℕ` (`m ≤ n + 1`), `M + T + m ≤ v ⟨m + 2, _⟩`.
    have hStep : ∀ (m : ℕ) (hm : m ≤ n + 1),
        M + T + (m : O) ≤ v ⟨m + 2, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using hMT_le_v2
      | succ m ih =>
        intro hm
        have hprev : M + T + (m : O) ≤ v ⟨m + 2, by omega⟩ := ih (by omega)
        have hlt : v ⟨m + 2, by omega⟩ < v ⟨m + 3, by omega⟩ :=
          hv_mono (by simp [Fin.lt_def])
        have hsucc : M + T + (m : O) + 1 ≤ v ⟨m + 3, by omega⟩ :=
          Order.add_one_le_of_lt (hprev.trans_lt hlt)
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hsucc
    -- Combine for all `x ∈ U`.
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    unfold towerVec
    dsimp only
    split_ifs with hi0 hi1 hi2
    · simpa only [v, hM_val, M] using hM_le_v0
    · simpa only [v, h1_val, M] using hMa₀_le_v1
    · simpa only [v, h2_val, M] using hMT_le_v2
    · have hm_le : i.val - 2 ≤ n + 1 := by omega
      have hidx : (⟨(i.val - 2) + 2, by omega⟩ : Fin (n + 4)) = i := by
        apply Fin.ext
        dsimp
        omega
      have hle := hStep (i.val - 2) hm_le
      rw [hidx] at hle
      have hval : towerVec T a₀ n i = M + T + ((i.val - 2 : ℕ) : O) := by
        unfold towerVec
        dsimp only
        rw [if_neg hi0, if_neg hi1, if_neg hi2]
      simpa only [v, hval, M] using hle
  -- Extract memberships and `MaxIsoCoreN` for `H`.
  have hU_ne : U.Nonempty := ⟨M, hM_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hH_mem : H ∈ U := hLast_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hU_max : U.max' hU_ne = H := by
    apply le_antisymm
    · refine Finset.max'_le U hU_ne H ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      have hi_le : i ≤ ⟨n + 3, by omega⟩ := by
        change i.val ≤ n + 3
        omega
      rw [← hLast_val]
      exact hVecMono.monotone hi_le
    · exact Finset.le_max' U H hH_mem
  refine ⟨hU_iso, ⟨U, hM_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hU_iso⟩,
    ⟨U, h1_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hU_iso⟩,
    ⟨U, h2_val ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hU_iso⟩, ?_,
    ⟨U, hU_ne, hU_iso, hU_max⟩⟩
  intro k hk
  have hmemk : M + T + (k : O) ∈ U := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h2mem : M + T ∈ U :=
        h2_val ▸ Finset.mem_image_of_mem (towerVec T a₀ n) (Finset.mem_univ (⟨2, by omega⟩ : Fin (n + 4)))
      simpa only [Nat.cast_zero, add_zero] using h2mem
    · have hval : towerVec T a₀ n (⟨k + 2, by omega⟩ : Fin (n + 4)) = M + T + (k : O) := by
        unfold towerVec
        dsimp only
        have h0 : k + 2 ≠ 0 := by omega
        have h1 : k + 2 ≠ 1 := by omega
        have h2 : k + 2 ≠ 2 := by omega
        rw [if_neg h0, if_neg h1, if_neg h2]
        have hsub : k + 2 - 2 = k := by omega
        rw [hsub]
      exact hval ▸ Finset.mem_image_of_mem (towerVec T a₀ n) (Finset.mem_univ (⟨k + 2, by omega⟩ : Fin (n + 4)))
  exact ⟨U, hmemk, hU_iso⟩

end Walls3OmegaPowIsominimal

/-! ### Section 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def c1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def c2 : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def c3 : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def cW : NONote := ⟨ONote.oadd c1.val 1 ONote.zero, by decide⟩
private def cW_1 : NONote := ⟨ONote.oadd c1.val 1 c1.val, by decide⟩
private def cW_2 : NONote := ⟨ONote.oadd c1.val 1 c2.val, by decide⟩
private def cW2 : NONote := ⟨ONote.oadd c2.val 1 ONote.zero, by decide⟩
private def cW2_2 : NONote := ⟨ONote.oadd c2.val 1 c2.val, by decide⟩
private def cW2_3 : NONote := ⟨ONote.oadd c2.val 1 c3.val, by decide⟩
private def cW3 : NONote := ⟨ONote.oadd c3.val 1 ONote.zero, by decide⟩
private def cW3_3 : NONote := ⟨ONote.oadd c3.val 1 c3.val, by decide⟩
private def cWW : NONote := ⟨ONote.oadd cW.val 1 ONote.zero, by decide⟩
private def cWW_W1 : NONote := ⟨ONote.oadd cW.val 1 cW_1.val, by decide⟩
private def cWW_W2 : NONote := ⟨ONote.oadd cW.val 1 cW_2.val, by decide⟩

theorem r1calc_omega_interval_true : intervalCheck cW cW_1 = true := by decide
theorem r1calc_omega_interval_false : intervalCheck cW cW_2 = false := by decide
theorem r1calc_omega_sq_interval_true : intervalCheck cW2 cW2_2 = true := by decide
theorem r1calc_omega_sq_interval_false : intervalCheck cW2 cW2_3 = false := by decide
theorem r1calc_omega_cube_endpoint : endpoint cW3.val = cW3_3.val := by decide
theorem r1calc_omega_pow_omega_interval_true : intervalCheck cWW cWW_W1 = true := by decide
theorem r1calc_omega_pow_omega_interval_false : intervalCheck cWW cWW_W2 = false := by decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3MaxIsoCoreLift

#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.maxIsoCoreN_add
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.maxIsoCoreN_mul_nat
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.min1_reach_lift_posMinSet
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.min1_reach_lift_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.mul_omega_lift_posMinSet_of_root_absorb
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.mul_omega_lift_maxIsoCoreN_of_root_absorb
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.leastNonPosWall_root_closed_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.leastOutside_closed_mul_omega_of_min1
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.walls3_omega_pow_isominimalN
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.r1calc_omega_interval_true
#print axioms LogicUnity.CrossRepo.Walls3MaxIsoCoreLift.r1calc_omega_pow_omega_interval_true
