import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3MinCardAnatomy
import LogicUnity.CrossRepo.Walls3Complete3pt4ptElimination
import R1Calculator.Correctness

/-!
# Walls3CaseAMinCardAbsorption: Iterated `δ`-Absorption (`δ · ω ≤ w 0`, `δ · ω + ω ≤ H₀`),
# Proper-Subtable & Positive-Part `< δ` Realizability, and Unconditional Pure-`R_3` Case A Profile

Target: `ROADMAP.md` Queue 2 — `WALLS3` (`HardWallConverseN 3`, components 1, 3, 6, 9).

All results are unconditional in every pure `R_level` presentation (`presents (· ≤ level) false rows`),
with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Main results

1. **Iterated `δ`-Absorption for Minimum-Cardinality Signed Tables (`2 ≤ level`):**
   At any `IsLeastNonPosWall rows level H₀` (`δ := prevWallSup rows H₀`) and any
   `IsMinCardSignedMinOf rows level m T H₀` witnessed by `w`:
   - `minCardSignedMin_sub_sup_witness` & `minCardSignedMin_iter_sub_sup`:
     iterated `δ`-subtraction preserves `StrictMono`, `RealizesTbl rows level m T`, top `H₀`,
     and `δ < w_n 0`, yielding `δ * (n : O) < w 0` for every `n : ℕ`.
   - `minCardSignedMin_sup_mul_omega_le_bottom`: **`δ * ω ≤ w 0`** unconditionally.
   - `minCardSignedMin_sup_add_eq` & `minCardSignedMin_lt_sup_mul_omega_add_eq`:
     `∀ i, δ + w i = w i ∧ w i - δ = w i`, and `∀ β < δ * ω, ∀ i, β + w i = w i`.
   - `minCardSignedMin_rowTwo_target_isSuccLimit`, `minCardSignedMin_bottom_add_omega_le_top`,
     `leastNonPosWall_sup_mul_omega_add_omega_le`, `leastNonPosWall_sup_mul_omega_lt`:
     **`w 0 + ω ≤ H₀`** and **`δ * ω + ω ≤ H₀`** (strictly strengthening `δ * ω ≤ H₀` from
     `Walls3CaseBElimination.leastNonPosWall_absorb_sup` to strict `δ * ω < H₀`).

2. **Universal Proper-Subtable & Positive-Part `< δ` Realizability (`1 ≤ level`):**
   - `minCardSignedMin_proper_subtable_lt_sup`: every nonempty proper subtable `T_φ`
     (`φ : Fin (k + 1) → Fin (m + 1)` strictly monotone, `k < m`) of a minimum-cardinality
     signed minimal table has least top `H_φ < δ` with `H_φ ∈ PosMinSet rows level`, hence
     realizes strictly below `δ` (corollaries: single-point deletion, strict prefixes, strict suffixes).
   - `leastNonPosWall_posPart_leastTop_lt_sup`: for any signed minimal table `(m, T, w)` witnessing
     `IsLeastNonPosWall rows level H₀`, the positive part `tablePosDemand T` has least top
     **`H_pos < δ`** with `H_pos ∈ PosMinSet rows level`, hence admits a realization `u` with
     **`u (Fin.last m) < δ`** that strictly upgrades at least one negative edge of `T`.

3. **Unconditional Case A `IsLh` / Non-Wall Anatomy (`2 ≤ level`) and Pure-`R_3` Profile:**
   - `minCardSignedMin_isLh_of_rowOne_top`, `minCardSignedMin_interior_not_hardWall_not_min1`.
   - `minCardSignedMin_three_caseA_profile`: bundles the full unconditional Case A anatomy for
     every minimum-cardinality signed table witnessing `IsLeastNonPosWall R 3 H₀`.

4. **`R1Calculator` `< ε₀` Verification (`by decide`).**
-/

namespace LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open Walls3GlobalBoundBarrier Walls3PureBlockReduction Walls3Min1ShiftBarrier
open Walls3CaseBElimination Walls3MinCardAnatomy
open Walls3Complete3pt4ptElimination
open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects third_target_rowOne_cofinal)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Iterated `δ`-Absorption for Minimum-Cardinality Signed Tables (`2 ≤ level`) -/

section IteratedAbsorption

variable {rows : Rows} {level : ℕ}

/-- Subtracting `δ := prevWallSup rows H₀` from every coordinate of a minimum-cardinality
signed minimal witness `w` for `IsLeastNonPosWall rows level H₀` (`2 ≤ level`) produces
another strictly monotone realization of `T` with top `H₀` and strict bottom `δ < w_sub 0`. -/
theorem minCardSignedMin_sub_sup_witness
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    let δ := prevWallSup rows H₀
    let w_sub : Fin (m + 1) → O := fun i => w i - δ
    StrictMono w_sub ∧
    RealizesTbl rows level m T w_sub ∧
    w_sub (Fin.last m) = H₀ ∧
    δ < w_sub ⟨0, Nat.zero_lt_succ m⟩ ∧
    ∀ i : Fin (m + 1), δ + w_sub i = w i := by
  have hl1 : 1 ≤ level := by omega
  dsimp only
  set δ := prevWallSup rows H₀
  set w_sub : Fin (m + 1) → O := fun i => w i - δ
  have hδ_min1 : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR hl1 hmin
  have habs := leastNonPosWall_absorb_sup hR hl1 hmin
  have hstrict : δ < w ⟨0, Nat.zero_lt_succ m⟩ :=
    (minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1 hMC
      hw_mono hw_real hw_last).1
  have hδ_lt_all : ∀ i : Fin (m + 1), δ < w i := fun i =>
    hstrict.trans_le (hw_mono.monotone (Fin.zero_le i))
  have hadd : ∀ i : Fin (m + 1), δ + w_sub i = w i := fun i =>
    Ordinal.add_sub_cancel_of_le (hδ_lt_all i).le
  have hpos : ∀ i : Fin (m + 1), 0 < w_sub i := fun i =>
    lt_of_le_of_ne zero_le fun h0 => by
      have h := hadd i
      rw [← h0, add_zero] at h
      exact (hδ_lt_all i).ne h
  have hmono : StrictMono w_sub := fun i j hij => by
    have h := hw_mono hij
    rw [← hadd i, ← hadd j] at h
    exact (add_lt_add_iff_left δ).1 h
  have hreal : RealizesTbl rows level m T w_sub := by
    rw [← hw_real]
    refine (tblN_eq_iff_of_strictMono hw_mono hmono).2 fun i j q => ?_
    rw [← Walls3MinCardAnatomy.min1_shift_iff_N_all hR hl1 hδ_min1 (by omega) q.isLt
      (hpos i) (hpos j), hadd i, hadd j]
  have hlast : w_sub (Fin.last m) = H₀ := by
    simp only [w_sub, hw_last]
    exact habs.1
  have hsub_strict : δ < w_sub ⟨0, Nat.zero_lt_succ m⟩ :=
    (minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1 hMC
      hmono hreal hlast).1
  exact ⟨hmono, hreal, hlast, hsub_strict, hadd⟩

/-- Iterated `n`-fold `δ`-subtraction on any minimum-cardinality signed minimal witness `w`
for `IsLeastNonPosWall rows level H₀` (`2 ≤ level`). -/
theorem minCardSignedMin_iter_sub_sup
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    ∀ n : ℕ, ∃ w_n : Fin (m + 1) → O,
      StrictMono w_n ∧
      RealizesTbl rows level m T w_n ∧
      w_n (Fin.last m) = H₀ ∧
      prevWallSup rows H₀ < w_n ⟨0, Nat.zero_lt_succ m⟩ ∧
      ∀ i : Fin (m + 1), prevWallSup rows H₀ * (n : O) + w_n i = w i := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have habs := leastNonPosWall_absorb_sup hR hl1 hmin
  intro n
  induction n with
  | zero =>
    refine ⟨w, hw_mono, hw_real, hw_last,
      (minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1 hMC
        hw_mono hw_real hw_last).1,
      fun i => by simp⟩
  | succ n ih =>
    obtain ⟨w_n, hwn_mono, hwn_real, hwn_last, _, hwn_add⟩ := ih
    obtain ⟨hsub_mono, hsub_real, hsub_last, hsub_strict, hsub_add⟩ :=
      minCardSignedMin_sub_sup_witness hR hl2 hmin hMC hwn_mono hwn_real hwn_last
    refine ⟨fun i => w_n i - δ, hsub_mono, hsub_real, hsub_last, hsub_strict, fun i => ?_⟩
    calc δ * ((n + 1 : ℕ) : O) + (w_n i - δ)
        = (δ * (n : O) + δ) + (w_n i - δ) := by
          push_cast; rw [mul_add, mul_one]
      _ = δ * (n : O) + (δ + (w_n i - δ)) := add_assoc _ _ _
      _ = δ * (n : O) + w_n i := by rw [hsub_add i]
      _ = w i := hwn_add i

/-- Every finite multiple `δ * n` lies strictly below the bottom `w 0` of any minimum-cardinality
signed minimal witness for `IsLeastNonPosWall rows level H₀` (`2 ≤ level`). -/
theorem minCardSignedMin_sup_mul_nat_lt_bottom
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) (n : ℕ) :
    prevWallSup rows H₀ * (n : O) < w ⟨0, Nat.zero_lt_succ m⟩ := by
  have hl1 : 1 ≤ level := by omega
  obtain ⟨w_n, _, _, _, hwn_strict, hwn_add⟩ :=
    minCardSignedMin_iter_sub_sup hR hl2 hmin hMC hw_mono hw_real hw_last n
  have hδ_pos : (0 : O) < prevWallSup rows H₀ :=
    (leastNonPosWall_sup_isLimitOfHardWalls hR hl1 hmin).1
  have hpos : (0 : O) < w_n ⟨0, Nat.zero_lt_succ m⟩ := hδ_pos.trans hwn_strict
  rw [← hwn_add ⟨0, Nat.zero_lt_succ m⟩]
  exact lt_add_of_pos_right _ hpos

/-- **Unconditional `δ · ω ≤ w 0` Bottom Absorption (`minCardSignedMin_sup_mul_omega_le_bottom`):**
For every `2 ≤ level`, every pure `presents (· ≤ level) false rows`, every
`IsLeastNonPosWall rows level H₀`, and every minimum-cardinality signed minimal table
`(m, T, w)` witnessing `H₀`, the bottom point satisfies **`prevWallSup rows H₀ * ω ≤ w 0`**. -/
theorem minCardSignedMin_sup_mul_omega_le_bottom
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    prevWallSup rows H₀ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have hδ_pos : (0 : O) < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hl1 hmin).1
  by_contra hlt
  push Not at hlt
  have hdiv : w ⟨0, Nat.zero_lt_succ m⟩ / δ < ω :=
    (Ordinal.lt_mul_iff_div_lt hδ_pos.ne').1 hlt
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv
  have hw0_lt : w ⟨0, Nat.zero_lt_succ m⟩ < δ * ((n + 1 : ℕ) : O) := by
    have hmod : w ⟨0, Nat.zero_lt_succ m⟩ % δ < δ := Ordinal.mod_lt _ hδ_pos.ne'
    calc w ⟨0, Nat.zero_lt_succ m⟩
        = δ * (w ⟨0, Nat.zero_lt_succ m⟩ / δ) + w ⟨0, Nat.zero_lt_succ m⟩ % δ :=
          (Ordinal.div_add_mod _ _).symm
      _ = δ * (n : O) + w ⟨0, Nat.zero_lt_succ m⟩ % δ := by rw [hn]
      _ < δ * (n : O) + δ := (add_lt_add_iff_left _).2 hmod
      _ = δ * ((n + 1 : ℕ) : O) := by push_cast; rw [mul_add, mul_one]
  exact hw0_lt.not_gt
    (minCardSignedMin_sup_mul_nat_lt_bottom hR hl2 hmin hMC hw_mono hw_real hw_last (n + 1))

/-- Every point `w i` of a minimum-cardinality signed minimal witness absorbs `δ` (and every
ordinal `β < δ * ω`) on the left, so `w ↦ (· - δ)` is the identity on `w`. -/
theorem minCardSignedMin_lt_sup_mul_omega_add_eq
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀)
    {β : O} (hβ : β < prevWallSup rows H₀ * ω) (i : Fin (m + 1)) :
    β + w i = w i := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have hδ_pos : 0 < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hl1 hmin).1
  have hdiv : β / δ < ω := (Ordinal.lt_mul_iff_div_lt hδ_pos.ne').1 hβ
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv
  have hβ_le : β ≤ δ * ((n + 1 : ℕ) : O) := by
    have hmod : β % δ < δ := Ordinal.mod_lt _ hδ_pos.ne'
    calc β = δ * (β / δ) + β % δ := (Ordinal.div_add_mod _ _).symm
      _ = δ * (n : O) + β % δ := by rw [hn]
      _ ≤ δ * (n : O) + δ := add_le_add le_rfl hmod.le
      _ = δ * ((n + 1 : ℕ) : O) := by push_cast; rw [mul_add, mul_one]
  have hβ_δω : β + δ * ω = δ * ω := by
    apply le_antisymm _ le_add_self
    calc β + δ * ω ≤ δ * ((n + 1 : ℕ) : O) + δ * ω := add_le_add hβ_le le_rfl
      _ = δ * (((n + 1 : ℕ) : O) + ω) := (mul_add _ _ _).symm
      _ = δ * ω := by rw [Ordinal.natCast_add_omega0]
  have hδω_le : δ * ω ≤ w i :=
    (minCardSignedMin_sup_mul_omega_le_bottom hR hl2 hmin hMC hw_mono hw_real hw_last).trans
      (hw_mono.monotone (Fin.zero_le i))
  calc β + w i = β + (δ * ω + (w i - δ * ω)) := by rw [Ordinal.add_sub_cancel_of_le hδω_le]
    _ = (β + δ * ω) + (w i - δ * ω) := (add_assoc β (δ * ω) _).symm
    _ = δ * ω + (w i - δ * ω) := by rw [hβ_δω]
    _ = w i := Ordinal.add_sub_cancel_of_le hδω_le

/-- In particular, `δ + w i = w i` and `w i - δ = w i` for every `i`. -/
theorem minCardSignedMin_sup_add_eq
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) (i : Fin (m + 1)) :
    prevWallSup rows H₀ + w i = w i ∧ w i - prevWallSup rows H₀ = w i := by
  have hl1 : 1 ≤ level := by omega
  set δ := prevWallSup rows H₀
  have hδ_pos : 0 < δ := (leastNonPosWall_sup_isLimitOfHardWalls hR hl1 hmin).1
  have hδ_lt_δω : δ < δ * ω := by
    simpa [mul_one] using (Ordinal.isNormal_mul_right hδ_pos).strictMono Ordinal.one_lt_omega0
  have hadd : δ + w i = w i :=
    minCardSignedMin_lt_sup_mul_omega_add_eq hR hl2 hmin hMC hw_mono hw_real hw_last hδ_lt_δω i
  have hδ_le_wi : δ ≤ w i :=
    (minCardSignedMin_pureBlock hR hl1 hmin hMC hw_mono hw_real hw_last).1 i
  have hsub : w i - δ = w i :=
    (add_right_inj δ).1 (by rw [Ordinal.add_sub_cancel_of_le hδ_le_wi, hadd])
  exact ⟨hadd, hsub⟩

/-- Every minimum-cardinality signed minimal witness for `IsLeastNonPosWall rows level H₀`
(`2 ≤ level`) has a `rows 2`-target `w j > w 0` that is a limit ordinal, forcing `w 0 + ω ≤ w j`. -/
theorem minCardSignedMin_rowTwo_target_isSuccLimit
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    ∃ j : Fin (m + 1), 0 < j.val ∧
      rows 2 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) ∧
      Order.IsSuccLimit (w j) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ + ω ≤ w j := by
  have hl1 : 1 ≤ level := by omega
  have habs := leastNonPosWall_absorb_sup hR hl1 hmin
  obtain ⟨_, j, hj_pos, hj_row2⟩ :=
    minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1 hMC
      hw_mono hw_real hw_last
  have h0j : w ⟨0, Nat.zero_lt_succ m⟩ < w j :=
    hw_mono (show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) < j from hj_pos)
  have hlim : Order.IsSuccLimit (w j) :=
    Proofs.N61.strict_higher_row_target_isLimit hR le_rfl hl2 h0j hj_row2
  have hnat : ∀ n : ℕ, w ⟨0, Nat.zero_lt_succ m⟩ + (n : O) < w j := by
    intro n
    induction n with
    | zero => simpa using h0j
    | succ n ih =>
      have hsucc : Order.succ (w ⟨0, Nat.zero_lt_succ m⟩ + (n : O)) < w j := hlim.succ_lt ih
      simpa [Order.succ_eq_add_one, add_assoc] using hsucc
  have hle_ω : w ⟨0, Nat.zero_lt_succ m⟩ + ω ≤ w j := by
    by_contra hlt
    push Not at hlt
    have hsub_lt : w j - w ⟨0, Nat.zero_lt_succ m⟩ < ω := by
      have hadd := Ordinal.add_sub_cancel_of_le h0j.le
      rw [← hadd] at hlt
      exact (add_lt_add_iff_left _).1 hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsub_lt
    have heq : w ⟨0, Nat.zero_lt_succ m⟩ + (n : O) = w j := by
      rw [← hn, Ordinal.add_sub_cancel_of_le h0j.le]
    exact (heq ▸ hnat n).false
  exact ⟨j, hj_pos, hj_row2, hlim, hle_ω⟩

/-- **`w 0 + ω ≤ H₀`** unconditionally for every minimum-cardinality signed minimal witness (`2 ≤ level`). -/
theorem minCardSignedMin_bottom_add_omega_le_top
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    w ⟨0, Nat.zero_lt_succ m⟩ + ω ≤ H₀ := by
  obtain ⟨j, _, _, _, hle_j⟩ :=
    minCardSignedMin_rowTwo_target_isSuccLimit hR hl2 hmin hMC hw_mono hw_real hw_last
  exact hle_j.trans (hw_last ▸ hw_mono.monotone (Fin.le_last j))

/-- **Unconditional Strict Strengthening of `leastNonPosWall_absorb_sup` (`2 ≤ level`):**
For every `2 ≤ level` and every `IsLeastNonPosWall rows level H₀`,
**`prevWallSup rows H₀ * ω + ω ≤ H₀`**, and in particular **`prevWallSup rows H₀ * ω < H₀`** strictly. -/
theorem leastNonPosWall_sup_mul_omega_add_omega_le
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    prevWallSup rows H₀ * ω + ω ≤ H₀ := by
  have hl1 : 1 ≤ level := by omega
  obtain ⟨m, T, hMC⟩ := exists_minCardSignedMinOf_of_hardWall hR hl1 hmin.1
  obtain ⟨w, hw_mono, hw_real, hw_last⟩ := hMC.1.1
  have h1 := minCardSignedMin_sup_mul_omega_le_bottom hR hl2 hmin hMC hw_mono hw_real hw_last
  have h2 := minCardSignedMin_bottom_add_omega_le_top hR hl2 hmin hMC hw_mono hw_real hw_last
  exact (add_le_add h1 le_rfl).trans h2

/-- Strict inequality **`prevWallSup rows H₀ * ω < H₀`** for every `2 ≤ level`. -/
theorem leastNonPosWall_sup_mul_omega_lt
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀) :
    prevWallSup rows H₀ * ω < H₀ :=
  (lt_add_of_pos_right _ Ordinal.omega0_pos).trans_le
    (leastNonPosWall_sup_mul_omega_add_omega_le hR hl2 hmin)

end IteratedAbsorption

/-! ### 2. Universal Proper-Subtable & Positive-Part `< δ` Realizability (`1 ≤ level`) -/

section SubtablesAndPosPart

variable {rows : Rows} {level : ℕ}

/-- **Universal Proper-Subtable `< δ` Realizability (`minCardSignedMin_proper_subtable_lt_sup`):**
For every `1 ≤ level`, every `IsMinCardSignedMinOf rows level m T H₀` witnessed by `w`, and
every nonempty proper subtable indexed by a strictly monotone `φ : Fin (k + 1) → Fin (m + 1)`
with `k < m`, the induced `(k + 1)`-point signed table `T_φ` has least top `H_φ < prevWallSup rows H₀`
with `H_φ ∈ PosMinSet rows level`, hence admits a realization strictly below `prevWallSup rows H₀`. -/
theorem minCardSignedMin_proper_subtable_lt_sup
    (hR : presents (· ≤ level) false rows) (hl1 : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w)
    (hw_last : w (Fin.last m) = H₀)
    {k : ℕ} (hk : k < m) {φ : Fin (k + 1) → Fin (m + 1)} (hφ : StrictMono φ) :
    let w_φ : Fin (k + 1) → O := fun i => w (φ i)
    let T_φ : TblN level (k + 1) := tblN rows level (k + 1) (ext0 w_φ)
    ∃ H_φ : O,
      IsSignedMinOf rows level k T_φ H_φ ∧
      H_φ < prevWallSup rows H₀ ∧
      H_φ ∈ PosMinSet rows level ∧
      ∃ u : Fin (k + 1) → O,
        StrictMono u ∧ RealizesTbl rows level k T_φ u ∧ u (Fin.last k) = H_φ ∧
        ∀ i : Fin (k + 1), u i < prevWallSup rows H₀ := by
  dsimp only
  set δ := prevWallSup rows H₀
  set w_φ : Fin (k + 1) → O := fun i => w (φ i)
  set T_φ : TblN level (k + 1) := tblN rows level (k + 1) (ext0 w_φ)
  have hw_φ_mono : StrictMono w_φ := hw_mono.comp hφ
  obtain ⟨H_φ, hH_le, hH_min⟩ :=
    exists_signedMinOf_of_realizable (rows := rows) (level := level) hw_φ_mono rfl
  have hH_le_H₀ : H_φ ≤ H₀ :=
    hH_le.trans (hw_last ▸ hw_mono.monotone (Fin.le_last (φ (Fin.last k))))
  have hH_lt_H₀ : H_φ < H₀ := lt_of_le_of_ne hH_le_H₀ fun heq =>
    hMC.2 k hk T_φ (heq ▸ hH_min)
  have hH_wall : HardWall rows H_φ := signedMinSet_subset_hardWall hR hl1 ⟨k, T_φ, hH_min⟩
  have hH_lt_δ : H_φ < δ := by
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl1 hmin hge hH_lt_H₀ hH_wall
  have hH_pos : H_φ ∈ PosMinSet rows level := hmin.2.2 H_φ hH_lt_H₀ hH_wall
  obtain ⟨u, hu_mono, hu_real, hu_last⟩ := hH_min.1
  refine ⟨H_φ, hH_min, hH_lt_δ, hH_pos, u, hu_mono, hu_real, hu_last, fun i => ?_⟩
  exact (hu_last ▸ hu_mono.monotone (Fin.le_last i)).trans_lt hH_lt_δ

/-- Deleting any single point `r : Fin (m + 2)` from a minimum-cardinality signed minimal
table yields an `(m + 1)`-point table realized strictly below `prevWallSup rows H₀`. -/
theorem minCardSignedMin_delete_point_lt_sup
    (hR : presents (· ≤ level) false rows) (hl1 : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 2)} {w : Fin (m + 2) → O}
    (hMC : IsMinCardSignedMinOf rows level (m + 1) T H₀)
    (hw_mono : StrictMono w) (hw_last : w (Fin.last (m + 1)) = H₀)
    (r : Fin (m + 2)) :
    let w_del : Fin (m + 1) → O := fun i => w (r.succAbove i)
    let T_del : TblN level (m + 1) := tblN rows level (m + 1) (ext0 w_del)
    ∃ u : Fin (m + 1) → O,
      StrictMono u ∧ RealizesTbl rows level m T_del u ∧
      ∀ i : Fin (m + 1), u i < prevWallSup rows H₀ := by
  dsimp only
  obtain ⟨_, _, _, _, u, hu_mono, hu_real, _, hu_lt⟩ :=
    minCardSignedMin_proper_subtable_lt_sup hR hl1 hmin hMC hw_mono hw_last
      (Nat.lt_succ_self m) (fun _ _ h => Fin.succAbove_lt_succAbove_iff.2 h)
  exact ⟨u, hu_mono, hu_real, hu_lt⟩

/-- The positive demand extracted from a signed table `T : TblN level (m + 1)`. -/
def tablePosDemand {m : ℕ} (T : TblN level (m + 1)) : PosDemand level m :=
  fun i j r => (T i j).2 r

/-- Any witness of `RealizesTbl rows level m T w` with `StrictMono w` satisfies `tablePosDemand T`. -/
theorem satPos_tablePosDemand_of_realizesTbl {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w) :
    SatPos rows level m (tablePosDemand T) w := by
  refine ⟨hw_mono, fun i j r hD => ?_⟩
  have h := congrFun (congrArg Prod.snd (congrFun (congrFun hw_real i) j)) r
  simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte] at h
  change (T i j).2 r = true at hD
  rw [← h] at hD
  exact of_decide_eq_true hD

/-- **Positive-Part `< δ` Realizability & Negative-Edge Upgrade (`leastNonPosWall_posPart_leastTop_lt_sup`):**
For every `1 ≤ level`, every `IsLeastNonPosWall rows level H₀`, and every signed minimal table
`(m, T, w)` witnessing `H₀`:
1. The positive demand `D := tablePosDemand T` has a least top **`H_pos < prevWallSup rows H₀`**
   with `H_pos ∈ PosMinSet rows level`, hence admits a realization `u` with **`u (Fin.last m) < δ`**
   (strictly strengthening `u (Fin.last m) < H₀`).
2. Every realization `u` of `D` with `u (Fin.last m) < H₀` (in particular this `< δ` witness)
   must strictly upgrade at least one negative edge of `T`:
   `∃ i j, i < j ∧ ∃ r : Fin level, ¬ rows (r.val + 1) (w i) (w j) ∧ rows (r.val + 1) (u i) (u j)`. -/
theorem leastNonPosWall_posPart_leastTop_lt_sup
    (hR : presents (· ≤ level) false rows) (hl1 : 1 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hT : IsSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    let D := tablePosDemand T
    ∃ H_pos : O,
      IsPosMinOf rows level m D H_pos ∧
      H_pos < prevWallSup rows H₀ ∧
      H_pos ∈ PosMinSet rows level ∧
      ∃ u : Fin (m + 1) → O,
        SatPos rows level m D u ∧
        u (Fin.last m) = H_pos ∧
        (∀ i : Fin (m + 1), u i < prevWallSup rows H₀) ∧
        ∃ (i j : Fin (m + 1)), i < j ∧
          ∃ r : Fin level, ¬ rows (r.val + 1) (w i) (w j) ∧ rows (r.val + 1) (u i) (u j) := by
  dsimp only
  set δ := prevWallSup rows H₀
  set D := tablePosDemand T
  have hw_sat : SatPos rows level m D w := satPos_tablePosDemand_of_realizesTbl hw_mono hw_real
  let S : Set O := { x : O | ∃ u : Fin (m + 1) → O, SatPos rows level m D u ∧ u (Fin.last m) = x }
  have hSne : S.Nonempty := ⟨H₀, w, hw_sat, hw_last⟩
  let H_pos : O := WellFounded.min wellFounded_lt S hSne
  have hH_mem : H_pos ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hH_min : IsPosMinOf rows level m D H_pos :=
    ⟨hH_mem, fun u hu => not_lt.1 (WellFounded.not_lt_min wellFounded_lt S ⟨u, hu, rfl⟩)⟩
  have hH_pos_mem : H_pos ∈ PosMinSet rows level := ⟨m, D, hH_min⟩
  have hH_le : H_pos ≤ H₀ := hH_min.2 w hw_sat |> fun h => hw_last ▸ h
  have hH_lt_H₀ : H_pos < H₀ := lt_of_le_of_ne hH_le fun heq => hmin.2.1 (heq ▸ hH_pos_mem)
  have hH_wall : HardWall rows H_pos :=
    signedMinSet_subset_hardWall hR hl1 (posMinSet_subset_signedMinSet rows level hH_pos_mem)
  have hH_lt_δ : H_pos < δ := by
    by_contra hge
    push Not at hge
    exact leastNonPosWall_no_hardWall_between hR hl1 hmin hge hH_lt_H₀ hH_wall
  obtain ⟨u, hu_sat, hu_last⟩ := hH_mem
  have hu_all_lt : ∀ i : Fin (m + 1), u i < δ := fun i =>
    (hu_last ▸ hu_sat.1.monotone (Fin.le_last i)).trans_lt hH_lt_δ
  have hneg_upgrade :
      ∃ (i j : Fin (m + 1)), i < j ∧
        ∃ r : Fin level, ¬ rows (r.val + 1) (w i) (w j) ∧ rows (r.val + 1) (u i) (u j) := by
    by_contra hno
    push Not at hno
    have hu_real : RealizesTbl rows level m T u := by
      rw [← hw_real]
      refine (tblN_eq_iff_of_strictMono hw_mono hu_sat.1).2 fun i j r => ?_
      constructor
      · intro hur
        by_contra hwr
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hno i j hij r hwr hur
        · exact hwr (RnHardWall.rows_refl_of_allowed hR (by omega) r.isLt (w i))
        · exact (hu_sat.1 hji).not_ge (Proofs.N61.presented_row_le hR r.isLt hur)
      · intro hwr
        have hD : D i j r = true := by
          change (T i j).2 r = true
          rw [← hw_real]
          simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
            decide_eq_true_eq]
          exact hwr
        exact hu_sat.2 i j r hD
    have hle := hT.2 u hu_real
    rw [hu_last] at hle
    exact hH_lt_H₀.not_ge hle
  exact ⟨H_pos, hH_min, hH_lt_δ, hH_pos_mem, u, hu_sat, hu_last, hu_all_lt, hneg_upgrade⟩

end SubtablesAndPosPart

/-! ### 3. Unconditional Case A `IsLh` / Non-Wall Anatomy & Pure-`R_3` Profile -/

section CaseAAnatomyAndR3

variable {rows : Rows} {level : ℕ}

/-- Every `x ≤ H₀` with `rows 1 x H₀` satisfies `IsLh (rows 1) x H₀` at any hard wall `H₀`. -/
theorem isLh_of_hardWall_rowOne
    (hR : presents (· ≤ level) false rows) (hl1 : 1 ≤ level)
    {x H₀ : O} (hHW : HardWall rows H₀) (h1 : rows 1 x H₀) :
    IsLh (rows 1) x H₀ := by
  refine ⟨h1, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  exact hHW x (Proofs.N61.presented_row_le hR hl1 h1) z hgt hz

/-- In any minimum-cardinality signed minimal table `(m, T, w)` witnessing `IsLeastNonPosWall rows level H₀`
(`2 ≤ level`), both `w 0` and `prevWallSup rows H₀` have `IsLh = H₀`, and every strict interior
point `w i` (`i < Fin.last m`) is neither a hard wall nor `Min1 (rows 1)`. -/
theorem minCardSignedMin_isLh_and_interior_nonWall
    (hR : presents (· ≤ level) false rows) (hl2 : 2 ≤ level)
    {H₀ : O} (hmin : IsLeastNonPosWall rows level H₀)
    {m : ℕ} {T : TblN level (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf rows level m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl rows level m T w)
    (hw_last : w (Fin.last m) = H₀) :
    IsLh (rows 1) (prevWallSup rows H₀) H₀ ∧
    IsLh (rows 1) (w ⟨0, Nat.zero_lt_succ m⟩) H₀ ∧
    ∀ i : Fin (m + 1), i < Fin.last m →
      ¬ HardWall rows (w i) ∧ ¬ Min1 (rows 1) (w i) := by
  have hl1 : 1 ≤ level := by omega
  have hPB := minCardSignedMin_pureBlock hR hl1 hmin hMC hw_mono hw_real hw_last
  have hdom := minCardSignedMin_rowOne_from_bottom hR hl1 hmin hMC hw_mono hw_real hw_last
  have habs := leastNonPosWall_absorb_sup hR hl1 hmin
  have hstrict :=
    (minCardSignedMin_caseA_strict_bottom_and_rowTwo hR hl2 hmin habs.2.1 hMC
      hw_mono hw_real hw_last).1
  refine ⟨isLh_of_hardWall_rowOne hR hl1 hmin.1 (hw_last ▸ hPB.2.1 (Fin.last m)),
    isLh_of_hardWall_rowOne hR hl1 hmin.1 (hw_last ▸ hdom (Fin.last m)), fun i hi => ?_⟩
  have hwi_lt : w i < H₀ := hw_last ▸ hw_mono hi
  have hδ_lt_wi : prevWallSup rows H₀ < w i :=
    hstrict.trans_le (hw_mono.monotone (Fin.zero_le i))
  refine ⟨leastNonPosWall_no_hardWall_between hR hl1 hmin hδ_lt_wi.le hwi_lt, fun hmin1 => ?_⟩
  exact hmin1 (prevWallSup rows H₀) hδ_lt_wi (hPB.2.1 i)

/-- **Bundled Unconditional Pure-`R_3` Case A Profile (`minCardSignedMin_three_caseA_profile`):**
For every pure `presents (· ≤ 3) false R`, every `IsLeastNonPosWall R 3 H₀` (`δ := prevWallSup R H₀`),
and every minimum-cardinality signed minimal table `(m, T, w)` witnessing `H₀`:
1. `3 ≤ m` (size ≥ 4),
2. `δ * ω ≤ w 0` and `w 0 + ω ≤ H₀` (hence `δ * ω + ω ≤ H₀`),
3. `∀ i, δ + w i = w i` and `∀ i, R 1 (w 0) (w i)` and `IsLh (R 1) (w 0) H₀`,
4. `∃ j > 0, R 2 (w 0) (w j) ∧ Order.IsSuccLimit (w j)`,
5. `∃ i j, i < j ∧ R 3 (w i) (w j) ∧ Order.IsSuccLimit (w j) ∧
      ∀ x < w j, ∃ z, x < z ∧ z < w j ∧ R 2 (w i) z ∧ R 1 z (w j)`,
6. `tablePosDemand T` admits a realization `u` strictly below `δ` that strictly upgrades
   some negative edge of `T`. -/
theorem minCardSignedMin_three_caseA_profile
    {R : Rows} (hR : presents (· ≤ 3) false R)
    {H₀ : O} (hmin : IsLeastNonPosWall R 3 H₀)
    {m : ℕ} {T : TblN 3 (m + 1)} {w : Fin (m + 1) → O}
    (hMC : IsMinCardSignedMinOf R 3 m T H₀)
    (hw_mono : StrictMono w) (hw_real : RealizesTbl R 3 m T w)
    (hw_last : w (Fin.last m) = H₀) :
    3 ≤ m ∧
    prevWallSup R H₀ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ ∧
    w ⟨0, Nat.zero_lt_succ m⟩ + ω ≤ H₀ ∧
    (∀ i : Fin (m + 1), prevWallSup R H₀ + w i = w i) ∧
    (∀ i : Fin (m + 1), R 1 (w ⟨0, Nat.zero_lt_succ m⟩) (w i)) ∧
    IsLh (R 1) (w ⟨0, Nat.zero_lt_succ m⟩) H₀ ∧
    (∃ j : Fin (m + 1), 0 < j.val ∧
      R 2 (w ⟨0, Nat.zero_lt_succ m⟩) (w j) ∧ Order.IsSuccLimit (w j)) ∧
    (∃ i j : Fin (m + 1), i < j ∧ R 3 (w i) (w j) ∧ Order.IsSuccLimit (w j) ∧
      ∀ x < w j, ∃ z, x < z ∧ z < w j ∧ R 2 (w i) z ∧ R 1 z (w j)) ∧
    (∃ u : Fin (m + 1) → O,
      SatPos R 3 m (tablePosDemand T) u ∧
      (∀ i : Fin (m + 1), u i < prevWallSup R H₀) ∧
      ∃ i j : Fin (m + 1), i < j ∧
        ∃ r : Fin 3, ¬ R (r.val + 1) (w i) (w j) ∧ R (r.val + 1) (u i) (u j)) := by
  have hm3 : 3 ≤ m := leastNonPosWall_three_size_ge_four hR hmin hMC.1
  have hδω : prevWallSup R H₀ * ω ≤ w ⟨0, Nat.zero_lt_succ m⟩ :=
    minCardSignedMin_sup_mul_omega_le_bottom hR (by decide) hmin hMC hw_mono hw_real hw_last
  have hw0ω : w ⟨0, Nat.zero_lt_succ m⟩ + ω ≤ H₀ :=
    minCardSignedMin_bottom_add_omega_le_top hR (by decide) hmin hMC hw_mono hw_real hw_last
  have hadd : ∀ i : Fin (m + 1), prevWallSup R H₀ + w i = w i := fun i =>
    (minCardSignedMin_sup_add_eq hR (by decide) hmin hMC hw_mono hw_real hw_last i).1
  have hdom := minCardSignedMin_rowOne_from_bottom hR (by decide) hmin hMC hw_mono hw_real hw_last
  have hlh := (minCardSignedMin_isLh_and_interior_nonWall hR (by decide) hmin hMC hw_mono hw_real hw_last).2.1
  obtain ⟨j2, hj2_pos, hj2_r2, hj2_lim, _⟩ :=
    minCardSignedMin_rowTwo_target_isSuccLimit hR (by decide) hmin hMC hw_mono hw_real hw_last
  obtain ⟨i3, j3, hij3, hr3⟩ :=
    leastNonPosWall_three_has_row3_edge hR hmin hMC.1 hw_mono hw_real
  have hw3_lt : w i3 < w j3 := hw_mono hij3
  have hw3_lim : Order.IsSuccLimit (w j3) :=
    Proofs.N61.strict_higher_row_target_isLimit hR (by decide) (by decide) hw3_lt hr3
  have hr2_3 : R 2 (w i3) (w j3) :=
    Proofs.N61.presented_row_down hR (by decide) (by decide) (by decide) hr3
  have hcof3 : ∀ x < w j3, ∃ z, x < z ∧ z < w j3 ∧ R 2 (w i3) z ∧ R 1 z (w j3) := by
    intro x hx
    set x' := max x (w i3)
    have hx'_lt : x' < w j3 := max_lt hx hw3_lt
    obtain ⟨z, hx'z, hzj, h1zj⟩ :=
      third_target_rowOne_cofinal hR (by decide) (by decide) (by decide) hw3_lt hr3 x' hx'_lt
    have hxz : x < z := (le_max_left x (w i3)).trans_lt hx'z
    have hiz : w i3 < z := (le_max_right x (w i3)).trans_lt hx'z
    have h2iz : R 2 (w i3) z :=
      row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hiz.le hr2_3 h1zj
    exact ⟨z, hxz, hzj, h2iz, h1zj⟩
  obtain ⟨_, _, _, _, u, hu_sat, _, hu_lt, hneg⟩ :=
    leastNonPosWall_posPart_leastTop_lt_sup hR (by decide) hmin hMC.1 hw_mono hw_real hw_last
  exact ⟨hm3, hδω, hw0ω, hadd, hdom, hlh, ⟨j2, hj2_pos, hj2_r2, hj2_lim⟩,
    ⟨i3, j3, hij3, hr3, hw3_lim, hcof3⟩, ⟨u, hu_sat, hu_lt, hneg⟩⟩

end CaseAAnatomyAndR3

/-! ### 4. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def cOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def cTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def cOmega : NONote := ⟨ONote.oadd cOne.val 1 ONote.zero, by decide⟩
private def cOmegaPlus1 : NONote := ⟨ONote.oadd cOne.val 1 cOne.val, by decide⟩
private def cOmegaSq : NONote := ⟨ONote.oadd cTwo.val 1 ONote.zero, by decide⟩
private def cOmegaSqPlus2 : NONote := ⟨ONote.oadd cTwo.val 1 cTwo.val, by decide⟩
private def cOmegaPowOmega : NONote := ⟨ONote.oadd cOmega.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlusOmega1 : NONote :=
  ⟨ONote.oadd cOmega.val 1 (ONote.oadd cOne.val 1 cOne.val), by decide⟩
private def cOmegaPowOmegaPlus1 : NONote := ⟨ONote.oadd cOmegaPlus1.val 1 ONote.zero, by decide⟩
private def cOmegaPowOmegaPlus1End : NONote :=
  ⟨ONote.oadd cOmegaPlus1.val 1 (ONote.oadd cOne.val 1 cTwo.val), by decide⟩

/-- Kernel-checked `R1Calculator` verification below `ε₀`:
confirms `endpoint` and `intervalCheck` at `ω`, `ω²`, `ω^ω`, and `ω^(ω+1)` (illustrating
`δ * ω + ω` vs `endpoint` behavior below `ε₀`). -/
theorem r1calc_walls3_caseA_checks :
    endpoint cOmega.val = cOmegaPlus1.val ∧
    intervalCheck cOmega cOmegaPlus1 = true ∧
    endpoint cOmegaSq.val = cOmegaSqPlus2.val ∧
    intervalCheck cOmegaSq cOmegaSqPlus2 = true ∧
    endpoint cOmegaPowOmega.val = cOmegaPowOmegaPlusOmega1.val ∧
    intervalCheck cOmegaPowOmega cOmegaPowOmegaPlusOmega1 = true ∧
    endpoint cOmegaPowOmegaPlus1.val = cOmegaPowOmegaPlus1End.val ∧
    intervalCheck cOmegaPowOmegaPlus1 cOmegaPowOmegaPlus1End = true := by
  decide

end CalcChecks

end LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption

#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_sub_sup_witness
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_iter_sub_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_sup_mul_nat_lt_bottom
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_sup_mul_omega_le_bottom
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_lt_sup_mul_omega_add_eq
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_sup_add_eq
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_rowTwo_target_isSuccLimit
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_bottom_add_omega_le_top
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.leastNonPosWall_sup_mul_omega_add_omega_le
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.leastNonPosWall_sup_mul_omega_lt
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_proper_subtable_lt_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_delete_point_lt_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.leastNonPosWall_posPart_leastTop_lt_sup
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_isLh_and_interior_nonWall
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.minCardSignedMin_three_caseA_profile
#print axioms LogicUnity.CrossRepo.Walls3CaseAMinCardAbsorption.r1calc_walls3_caseA_checks
