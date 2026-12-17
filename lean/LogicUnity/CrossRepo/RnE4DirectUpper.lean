import LogicUnity.CrossRepo.RnSharpGammaZero
import LogicUnity.CrossRepo.RnFirstPairWitness
import LogicUnity.CrossRepo.RnTopPointUnconditionalShift
import R1Calculator.Correctness

/-!
# Direct Upper-Coordinate Forcing, Exact-Atom Criterion, and Shifted-Tail Reduction for Wilken 2021 §3.1 `E₄` (`φ(ε₀, 0)`)

Unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`), continuing `RnSharpGammaZero`
(which proved the lower bound `φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1) ≤ V(E₄)`) and complementing
`RnWilkenLandmarksDirectUpper` (which covered `(n+1)`-forks, `P₃`, and `G₀`, but not `E₄`),
this module proves:

1. **Exact coordinate forcing (`e4_coordinates_forced`)**:
   Every realization `x₀ < x₁ < x₂ < x₃` of `E₄` (`x₀ <₂ x₁ <₁ x₂ <₂ x₃`) with `x₃ ≤ e4Top`
   has all four coordinates uniquely forced:
   `x₀ = e4Src ∧ x₁ = e4Mid1 ∧ x₂ = e4Mid2 ∧ x₃ = e4Top`, where:
   - `e4Eps  := veblen 1 0` (`ε₀`)
   - `e4Unit := veblen (veblen 1 0) 0` (`φ(ε₀, 0)`)
   - `e4Src  := e4Unit * e4Eps` (`β = φ(ε₀, 0) · ε₀`)
   - `e4Mid1 := e4Src * 2` (`γ = β + β`)
   - `e4Mid2 := e4Mid1 + e4Eps * ω` (`δ = γ + ε₀ · ω`)
   - `e4Top  := e4Mid1 + e4Eps * (ω + 1)` (`δ + ε₀`).
2. **Exact-atom equivalence (`exact_e4_iff_atoms`)**:
   Realization of `E₄` at or below `e4Top` is equivalent to the three literal positive atoms
   `rows 2 e4Src e4Mid1 ∧ rows 1 e4Mid1 e4Mid2 ∧ rows 2 e4Mid2 e4Top`.
3. **Canonical-value equivalence (`e4Value_eq_e4Top_iff`)**:
   `e4Value = e4Top` iff those three literal positive atoms hold in a presentation `hR`.
4. **No sub-source `E₄` (`e4_subsrc_no_e4`)**:
   No `x₀ < e4Src` is the source of any `E₄`-configuration.
5. **Shifted-tail reduction (`e4_atoms_of_first_atom_and_iso`)** (Wilken 2021 §3.1 line 1228):
   If `rows 2 e4Src e4Mid1`, `rows 1 0 (ε₀ * ω)`, and `IsoBelow rows e4Mid1 0 (ε₀ * (ω + 1) + 1)`,
   then the second and third atoms follow automatically from A-R1032's
   `RnFirstPairWitness.firstPair_witness_of_presents`, giving `e4Value = e4Top`.
6. **Strict comparison with `RnWilkenMuLandmarks`'s `A₂` bound (`a2_bound_lt_e4Top`)**:
   `φ(ε₀, 0) * (ε₀ + 1) + ε₀ * (ω + 1) < φ(ε₀, 0) * ε₀ * 2 + ε₀ * (ω + 1)`.
7. **`R1Calculator` (`by decide`) row-1 shadows below `ε₀`**:
   `r1check_e4_tail_shadow` verifies `endpoint (ω) = ω + 1` and `intervalCheck` witnesses.

*Scope note*: This module does **not** prove the positive atom `rows 2 e4Src e4Mid1` itself or
the isomorphism `IsoBelow rows e4Mid1 0 (ε₀ * (ω + 1) + 1)`. It proves that Wilken 2021's printed
value `φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1)` is exact **if and only if** those exact three literal
atoms hold at the uniquely forced coordinates, with no shorter witness possible.
-/

namespace LogicUnity.CrossRepo.RnE4DirectUpper

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.CrossRepo.RnDepthTwo (rowOne_of_rowTwo)
open LogicUnity.CrossRepo.RnVeblenOmega (ForkPos)
open LogicUnity.CrossRepo.RnGammaZero (Cov AltChain altChain_patBase
  gammaTerm omega0_opow_veblen_of_pos)
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks (add_le_of_dvd_lt fork_dvd_rowOne_pred
  fork_target_add_le forkPos_add_mul_opow_le)
open LogicUnity.CrossRepo.RnSharpGammaZero (e4_source_dvd e4_source_le e4_mid1_le e4_mid2_le
  e4_top_le e4Code e4Code_size e4Code_first e4Code_second e4Code_pattern
  e4Value e4Value_mem e4Canon e4Value_spec exists_e4_of_e4Value
  e4_exact_wilken_lower_bound patBase_target_add_le cov_target_add_mul_opow_le
  lvlOrd_gammaTerm_one val_gammaTerm_one)
open LogicUnity.CrossRepo.RnTopPointUnconditional (IsoBelow)
open LogicUnity.CrossRepo.RnFirstPairWitness (firstPair_witness_of_presents)
open LogicUnity.CrossRepo.RnSerialCalibration (rows_refl)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Wilken 2021 §3.1 line 1226–1228 coordinates for `E₄` (`φ(ε₀, 0)`) -/

/-- `ε₀ = φ(1, 0)`. -/
noncomputable def e4Eps : Ord := veblen 1 0

/-- `φ(ε₀, 0)`. -/
noncomputable def e4Unit : Ord := veblen e4Eps 0

/-- `β = φ(ε₀, 0) · ε₀`. -/
noncomputable def e4Src : Ord := e4Unit * e4Eps

/-- `γ = β + β = φ(ε₀, 0) · ε₀ · 2`. -/
noncomputable def e4Mid1 : Ord := e4Src * 2

/-- `δ = γ + ε₀ · ω`. -/
noncomputable def e4Mid2 : Ord := e4Mid1 + e4Eps * ω

/-- `δ + ε₀ = φ(ε₀, 0) · ε₀ · 2 + ε₀ · (ω + 1)`. -/
noncomputable def e4Top : Ord := e4Mid1 + e4Eps * (ω + 1)

private theorem lt_add_of_pos (a : Ord) {b : Ord} (hb : 0 < b) : a < a + b :=
  by simpa using (add_lt_add_iff_left a).2 hb

private theorem one_le_omega0' : (1 : Ord) ≤ ω :=
  one_lt_omega0.le

private theorem omega0_opow_e4Eps : ω ^ e4Eps = e4Eps :=
  omega0_opow_veblen_of_pos zero_lt_one 0

theorem e4Eps_pos : (0 : Ord) < e4Eps := veblen_pos (o := 1) (a := 0)

theorem e4Unit_pos : (0 : Ord) < e4Unit := veblen_pos (o := e4Eps) (a := 0)

theorem e4Src_pos : (0 : Ord) < e4Src := mul_pos e4Unit_pos e4Eps_pos

private theorem omega0_opow_e4Unit : ω ^ e4Unit = e4Unit :=
  omega0_opow_veblen_of_pos e4Eps_pos 0

private theorem omega0_le_e4Eps : ω ≤ e4Eps := by
  rw [← omega0_opow_e4Eps]
  calc ω = ω ^ (1 : Ord) := by rw [opow_one]
    _ ≤ ω ^ e4Eps := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 e4Eps_pos)

private theorem two_lt_e4Eps : (2 : Ord) < e4Eps :=
  (natCast_lt_omega0 2).trans_le omega0_le_e4Eps

private theorem omega0_add_one_lt_e4Eps : ω + 1 < e4Eps := by
  calc ω + 1 < ω + ω := (add_lt_add_iff_left ω).2 one_lt_omega0
    _ = ω * 2 := by
        calc ω + ω = ω * (1 + 1) := by rw [mul_add, mul_one]
          _ = ω * 2 := by norm_num
    _ ≤ ω * ω := mul_le_mul_right (natCast_lt_omega0 2).le ω
    _ = ω ^ (1 : Ord) * ω ^ (1 : Ord) := by rw [opow_one]
    _ = ω ^ ((1 : Ord) + 1) := by rw [← opow_add]
    _ = ω ^ (2 : Ord) := by norm_num
    _ < ω ^ e4Eps := (isNormal_opow one_lt_omega0).strictMono two_lt_e4Eps
    _ = e4Eps := omega0_opow_e4Eps

private theorem e4Eps_lt_e4Unit : e4Eps < e4Unit := by
  have hlt : (1 : Ord) < e4Eps := one_lt_omega0.trans_le omega0_le_e4Eps
  have hfix : veblen 1 e4Unit = e4Unit := by
    rw [e4Unit]
    exact veblen_veblen_of_lt hlt 0
  calc e4Eps = veblen 1 0 := rfl
    _ < veblen 1 e4Unit := (isNormal_veblen 1).strictMono e4Unit_pos
    _ = e4Unit := hfix

private theorem e4Eps_sq_le_e4Unit : e4Eps * e4Eps ≤ e4Unit := by
  rw [← omega0_opow_e4Unit, ← omega0_opow_e4Eps, ← opow_add]
  refine opow_le_opow_right omega0_pos ?_
  have hfix : veblen 1 e4Unit = e4Unit := by
    rw [e4Unit]
    exact veblen_veblen_of_lt (one_lt_omega0.trans_le omega0_le_e4Eps) 0
  have hlt1 : e4Eps + e4Eps < veblen 1 (e4Eps + 1) := by
    have hε' : ω ^ veblen 1 (e4Eps + 1) = veblen 1 (e4Eps + 1) :=
      omega0_opow_veblen_of_pos zero_lt_one (e4Eps + 1)
    rw [← hε']
    calc e4Eps + e4Eps = ω ^ e4Eps + ω ^ e4Eps := by rw [omega0_opow_e4Eps]
      _ = ω ^ e4Eps * 2 := by
          calc ω ^ e4Eps + ω ^ e4Eps = ω ^ e4Eps * (1 + 1) := by rw [mul_add, mul_one]
            _ = ω ^ e4Eps * 2 := by norm_num
      _ < ω ^ e4Eps * ω :=
          (mul_lt_mul_iff_of_pos_left (by rw [omega0_opow_e4Eps]; exact e4Eps_pos)).2
            (natCast_lt_omega0 2)
      _ = ω ^ (e4Eps + 1) := by rw [opow_add, opow_one]
      _ ≤ ω ^ veblen 1 (e4Eps + 1) :=
          opow_le_opow_right omega0_pos ((isNormal_veblen 1).strictMono.id_le _)
  have hle2 : e4Eps + 1 < e4Unit := by
    refine (Order.add_one_le_of_lt e4Eps_lt_e4Unit).lt_of_ne (fun heq => ?_)
    have hlt : e4Eps + 1 < ω ^ (e4Eps + 1) := by
      rw [opow_add, opow_one, omega0_opow_e4Eps]
      calc e4Eps + 1 < e4Eps + e4Eps :=
            (add_lt_add_iff_left e4Eps).2 (one_lt_omega0.trans_le omega0_le_e4Eps)
        _ = e4Eps * 2 := by
            calc e4Eps + e4Eps = e4Eps * (1 + 1) := by rw [mul_add, mul_one]
              _ = e4Eps * 2 := by norm_num
        _ < e4Eps * ω := (mul_lt_mul_iff_of_pos_left e4Eps_pos).2 (natCast_lt_omega0 2)
    rw [heq, omega0_opow_e4Unit] at hlt
    exact (lt_irrefl e4Unit) hlt
  calc e4Eps + e4Eps ≤ veblen 1 (e4Eps + 1) := hlt1.le
    _ ≤ veblen 1 e4Unit := (isNormal_veblen 1).monotone hle2.le
    _ = e4Unit := hfix

theorem e4Eps_mul_omega_lt_e4Unit : e4Eps * ω < e4Unit := by
  calc e4Eps * ω < e4Eps * e4Eps :=
        (mul_lt_mul_iff_of_pos_left e4Eps_pos).2
          ((lt_add_of_pos ω zero_lt_one).trans omega0_add_one_lt_e4Eps)
    _ ≤ e4Unit := e4Eps_sq_le_e4Unit

theorem e4Eps_mul_omega_succ_lt_e4Unit : e4Eps * (ω + 1) < e4Unit := by
  calc e4Eps * (ω + 1) < e4Eps * e4Eps :=
        (mul_lt_mul_iff_of_pos_left e4Eps_pos).2 omega0_add_one_lt_e4Eps
    _ ≤ e4Unit := e4Eps_sq_le_e4Unit

theorem e4Mid1_eq_add : e4Mid1 = e4Src + e4Src := by
  unfold e4Mid1
  calc e4Src * (2 : Ord) = e4Src * (1 + 1) := by norm_num
    _ = e4Src + e4Src := by rw [mul_add, mul_one]

theorem e4Top_eq_add : e4Top = e4Mid2 + e4Eps := by
  unfold e4Top e4Mid2
  rw [mul_add, mul_one, add_assoc]

theorem e4Src_lt_e4Mid1 : e4Src < e4Mid1 := by
  rw [e4Mid1_eq_add]
  exact lt_add_of_pos e4Src e4Src_pos

theorem e4Mid1_lt_e4Mid2 : e4Mid1 < e4Mid2 :=
  lt_add_of_pos e4Mid1 (mul_pos e4Eps_pos omega0_pos)

theorem e4Mid2_lt_e4Top : e4Mid2 < e4Top := by
  rw [e4Top_eq_add]
  exact lt_add_of_pos e4Mid2 e4Eps_pos

/-! ### 2. Internal gap lemmas & divisibility -/

/-- For any `E₄`-realization `x₀ <₂ x₁ <₁ x₂ <₂ x₃`, `e4Unit ∣ x₁`. -/
theorem e4_mid1_dvd (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    e4Unit ∣ x₁ := by
  have hchain : AltChain rows 1 x₀ x₃ :=
    ⟨x₁, ⟨h01, h2_01⟩, x₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hgap : ∀ y < x₁, y + e4Unit ≤ x₁ := by
    intro y hy
    have h := patBase_target_add_le hR hP h2_01 y hy
    rwa [lvlOrd_gammaTerm_one] at h
  set q := x₁ / e4Unit
  set r := x₁ % e4Unit
  have hqr : e4Unit * q + r = x₁ := Ordinal.div_add_mod x₁ e4Unit
  have hr_lt : r < e4Unit := Ordinal.mod_lt x₁ e4Unit_pos.ne'
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · exact ⟨q, by simpa [hr0] using hqr.symm⟩
  · have hlt : e4Unit * q < x₁ := by
      rw [← hqr]
      exact lt_add_of_pos _ (pos_iff_ne_zero.2 hr_ne)
    have hstep := hgap (e4Unit * q) hlt
    rw [← hqr] at hstep
    have : e4Unit ≤ r := (add_le_add_iff_left _).1 hstep
    exact absurd (this.trans_lt hr_lt) (lt_irrefl _)

/-- `x₀ + e4Src ≤ x₁`. -/
theorem e4_mid1_gap (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) :
    x₀ + e4Src ≤ x₁ := by
  have hchain : AltChain rows 1 x₀ x₃ :=
    ⟨x₁, ⟨h01, h2_01⟩, x₂, ⟨h12, h1_12⟩, ⟨h23, h2_23⟩⟩
  have hP := (altChain_patBase hR hchain).1
  have hgap : ∀ b', rows 2 x₀ b' → ∀ y < b', y + veblen (veblen 1 0) 0 ≤ b' := by
    intro b' h2 y hy
    have h := patBase_target_add_le hR hP h2 y hy
    rwa [lvlOrd_gammaTerm_one] at h
  have h1_23 : rows 1 x₂ x₃ := rowOne_of_rowTwo hR h2_23
  have h1_13 : rows 1 x₁ x₃ := presented_row_trans hR (by decide) h1_12 h1_23
  have hCov : Cov rows (gammaTerm 1) x₁ x₃ :=
    ⟨x₃, ⟨x₂, h12, ⟨x₃, ⟨h23, h2_23⟩, le_rfl⟩, h1_23⟩, le_rfl⟩
  have hstep := cov_target_add_mul_opow_le hR (veblen_pos (o := veblen 1 0) (a := 0)) hgap
    (veblen 1 0) (gammaTerm 1) val_gammaTerm_one h01 h2_01 h1_13 hCov x₀ h01
  rwa [omega0_opow_veblen_of_pos zero_lt_one 0] at hstep

/-- `x₁ + e4Eps * ω ≤ x₂`. -/
theorem e4_mid2_gap (hR : presents (· ≤ 2) false rows) {x₁ x₂ x₃ : Ord}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h2_23 : rows 2 x₂ x₃) :
    x₁ + e4Eps * ω ≤ x₂ := by
  have hfork : ForkPos rows 0 x₂ x₃ := ⟨h23, h2_23⟩
  have hstep := forkPos_add_mul_opow_le hR hfork
    (fun y _ hy h1 => by simpa using fork_dvd_rowOne_pred hR hfork hy h1) x₁ h12
  simpa only [zero_add, Nat.cast_one, opow_one, e4Eps] using hstep

/-- `x₂ + e4Eps ≤ x₃`. -/
theorem e4_top_gap (hR : presents (· ≤ 2) false rows) {x₂ x₃ : Ord}
    (h23 : x₂ < x₃) (h2_23 : rows 2 x₂ x₃) :
    x₂ + e4Eps ≤ x₃ := by
  have hfork : ForkPos rows 0 x₂ x₃ := ⟨h23, h2_23⟩
  simpa [e4Eps] using fork_target_add_le hR hfork h2_23 x₂ h23

/-- `e4Eps ∣ x₂`. -/
theorem e4_mid2_dvd (hR : presents (· ≤ 2) false rows) {x₂ x₃ : Ord}
    (h23 : x₂ < x₃) (h2_23 : rows 2 x₂ x₃) :
    e4Eps ∣ x₂ := by
  have hfork : ForkPos rows 0 x₂ x₃ := ⟨h23, h2_23⟩
  simpa [e4Eps] using
    fork_dvd_rowOne_pred hR hfork le_rfl (rows_refl hR (by decide : 0 < 1) (by decide) x₂)

theorem e4Eps_dvd_e4Mid2 : e4Eps ∣ e4Mid2 := by
  have hunit : e4Eps ∣ e4Unit := by
    have hle : e4Eps ≤ e4Unit := e4Eps_lt_e4Unit.le
    refine ⟨ω ^ (e4Unit - e4Eps), ?_⟩
    symm
    calc e4Eps * ω ^ (e4Unit - e4Eps)
        = ω ^ e4Eps * ω ^ (e4Unit - e4Eps) := by rw [omega0_opow_e4Eps]
      _ = ω ^ (e4Eps + (e4Unit - e4Eps)) := by rw [← opow_add]
      _ = ω ^ e4Unit := by rw [Ordinal.add_sub_cancel_of_le hle]
      _ = e4Unit := omega0_opow_e4Unit
  have hsrc : e4Eps ∣ e4Src := dvd_mul_of_dvd_left hunit e4Eps
  have hmid1 : e4Eps ∣ e4Mid1 := dvd_mul_of_dvd_left hsrc 2
  have htail : e4Eps ∣ e4Eps * ω := ⟨ω, rfl⟩
  exact dvd_add hmid1 htail

theorem e4Unit_dvd_e4Mid1 : e4Unit ∣ e4Mid1 := by
  have hsrc : e4Unit ∣ e4Src := ⟨e4Eps, rfl⟩
  exact dvd_mul_of_dvd_left hsrc 2

/-! ### 3. Direct upper-coordinate forcing and exact-atom criteria -/

/-- **Unconditional exact coordinate forcing for `E₄` (`φ(ε₀, 0)`)**:
Any realization `x₀ <₂ x₁ <₁ x₂ <₂ x₃` with `x₃ ≤ e4Top` has all four coordinates uniquely forced. -/
theorem e4_coordinates_forced (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃)
    (hx3_le : x₃ ≤ e4Top) :
    x₀ = e4Src ∧ x₁ = e4Mid1 ∧ x₂ = e4Mid2 ∧ x₃ = e4Top := by
  have hx0_ge : e4Src ≤ x₀ := e4_source_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hx1_ge : e4Mid1 ≤ x₁ := e4_mid1_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hx2_ge : e4Mid2 ≤ x₂ := e4_mid2_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hx3_ge : e4Top ≤ x₃ := e4_top_le hR h01 h12 h23 h2_01 h1_12 h2_23
  have hx3_eq : x₃ = e4Top := le_antisymm hx3_le hx3_ge
  -- Force `x₂ = e4Mid2`
  have hx2_eq : x₂ = e4Mid2 := by
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hx2_ge
    have hstep := add_le_of_dvd_lt e4Eps_dvd_e4Mid2 (e4_mid2_dvd hR h23 h2_23) hgt
    have htop := e4_top_gap hR h23 h2_23
    have hcontra : e4Top + e4Eps ≤ e4Top := by
      calc e4Top + e4Eps = (e4Mid2 + e4Eps) + e4Eps := by rw [e4Top_eq_add]
        _ ≤ x₂ + e4Eps := add_le_add hstep le_rfl
        _ ≤ x₃ := htop
        _ = e4Top := hx3_eq
    exact (lt_add_of_pos e4Top e4Eps_pos).not_ge hcontra
  -- Force `x₁ = e4Mid1`
  have hx1_eq : x₁ = e4Mid1 := by
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hx1_ge
    have hstep := add_le_of_dvd_lt e4Unit_dvd_e4Mid1
      (e4_mid1_dvd hR h01 h12 h23 h2_01 h1_12 h2_23) hgt
    have hgap := e4_mid2_gap hR h12 h23 h2_23
    have hcontra : e4Mid1 + e4Unit ≤ e4Mid1 + e4Eps * ω := by
      calc e4Mid1 + e4Unit ≤ x₁ := hstep
        _ ≤ x₁ + e4Eps * ω := le_self_add
        _ ≤ x₂ := hgap
        _ = e4Mid2 := hx2_eq
    have : e4Unit ≤ e4Eps * ω := (add_le_add_iff_left e4Mid1).1 hcontra
    exact e4Eps_mul_omega_lt_e4Unit.not_ge this
  -- Force `x₀ = e4Src`
  have hx0_eq : x₀ = e4Src := by
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hx0_ge
    have hsrc_dvd : e4Src ∣ x₀ := e4_source_dvd hR h01 h12 h23 h2_01 h1_12 h2_23
    have hstep := add_le_of_dvd_lt (dvd_refl e4Src) hsrc_dvd hgt
    have hgap := e4_mid1_gap hR h01 h12 h23 h2_01 h1_12 h2_23
    have hcontra : e4Mid1 + e4Src ≤ e4Mid1 := by
      calc e4Mid1 + e4Src = (e4Src + e4Src) + e4Src := by rw [e4Mid1_eq_add]
        _ ≤ x₀ + e4Src := add_le_add hstep le_rfl
        _ ≤ x₁ := hgap
        _ = e4Mid1 := hx1_eq
    exact (lt_add_of_pos e4Mid1 e4Src_pos).not_ge hcontra
  exact ⟨hx0_eq, hx1_eq, hx2_eq, hx3_eq⟩

/-- **Exact-atom equivalence for `E₄`**: realization at or below `e4Top` is equivalent to the
three literal positive atoms at the uniquely forced coordinates. -/
theorem exact_e4_iff_atoms (hR : presents (· ≤ 2) false rows) :
    (∃ x₀ x₁ x₂ x₃ : Ord, x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ ≤ e4Top ∧
        rows 2 x₀ x₁ ∧ rows 1 x₁ x₂ ∧ rows 2 x₂ x₃) ↔
      (rows 2 e4Src e4Mid1 ∧ rows 1 e4Mid1 e4Mid2 ∧ rows 2 e4Mid2 e4Top) := by
  constructor
  · rintro ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hx3, h2_01, h1_12, h2_23⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      e4_coordinates_forced hR h01 h12 h23 h2_01 h1_12 h2_23 hx3
    exact ⟨h2_01, h1_12, h2_23⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e4Src, e4Mid1, e4Mid2, e4Top,
      e4Src_lt_e4Mid1, e4Mid1_lt_e4Mid2, e4Mid2_lt_e4Top, le_rfl, h1, h2, h3⟩

/-- **Canonical-value equivalence**: `e4Value = e4Top` iff the three literal positive atoms hold. -/
theorem e4Value_eq_e4Top_iff (hR : presents (· ≤ 2) false rows) :
    e4Value = e4Top ↔
      (rows 2 e4Src e4Mid1 ∧ rows 1 e4Mid1 e4Mid2 ∧ rows 2 e4Mid2 e4Top) := by
  constructor
  · intro heq
    obtain ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hx3, h2_01, h1_12, h2_23⟩ :=
      exists_e4_of_e4Value hR
    rw [heq] at hx3
    exact (exact_e4_iff_atoms hR).1 ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hx3, h2_01, h1_12, h2_23⟩
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm ?_ e4_exact_wilken_lower_bound
    obtain ⟨-, hmin⟩ := e4Value_spec hR
    let f : Fin (size e4Code) → Ord := fun i =>
      match i.val with
      | 0 => e4Src
      | 1 => e4Mid1
      | 2 => e4Mid2
      | _ => e4Top
    have hlt_of : ∀ {i j : Fin (size e4Code)}, i.val < j.val → f i < f j := by
      intro i j hij
      have hi : i.val < 4 := by rw [← e4Code_size]; exact i.isLt
      have hj : j.val < 4 := by rw [← e4Code_size]; exact j.isLt
      have h03 : e4Src < e4Top :=
        (e4Src_lt_e4Mid1.trans e4Mid1_lt_e4Mid2).trans e4Mid2_lt_e4Top
      interval_cases hv : i.val <;> interval_cases hw : j.val <;>
        simp only [f, hv, hw] at hij ⊢
      · exact e4Src_lt_e4Mid1
      · exact e4Src_lt_e4Mid1.trans e4Mid1_lt_e4Mid2
      · exact h03
      · exact e4Mid1_lt_e4Mid2
      · exact e4Mid1_lt_e4Mid2.trans e4Mid2_lt_e4Top
      · exact e4Mid2_lt_e4Top
    have hmono : StrictMono f := fun i j hij => hlt_of hij
    have hrel : ∀ k ≤ 2, ∀ i j : Fin (size e4Code), rel e4Code k i j → rows k (f i) (f j) := by
      intro k hk i j hr
      have hi : i.val < 4 := by rw [← e4Code_size]; exact i.isLt
      have hj : j.val < 4 := by rw [← e4Code_size]; exact j.isLt
      interval_cases k
      · simp only [rel] at hr
        exact (hR.1 _ _).2 (hmono.monotone (show i ≤ j from hr))
      · rw [e4Code_first hi hj] at hr
        rcases hr.eq_or_lt with heq | hlt
        · rw [Fin.ext heq]; exact rows_refl hR (by decide : 0 < 1) (by decide) _
        · interval_cases hv : i.val <;> interval_cases hw : j.val <;>
            simp only [f, hv, hw] at hlt ⊢
          · exact rowOne_of_rowTwo hR h1
          · exact presented_row_trans hR (by decide : 1 ≤ 2) (rowOne_of_rowTwo hR h1) h2
          · exact presented_row_trans hR (by decide : 1 ≤ 2)
              (presented_row_trans hR (by decide : 1 ≤ 2) (rowOne_of_rowTwo hR h1) h2)
              (rowOne_of_rowTwo hR h3)
          · exact h2
          · exact presented_row_trans hR (by decide : 1 ≤ 2) h2 (rowOne_of_rowTwo hR h3)
          · exact rowOne_of_rowTwo hR h3
      · rw [e4Code_second hi hj] at hr
        rcases hr with heq | ⟨hv, hw⟩ | ⟨hv, hw⟩
        · rw [Fin.ext heq]; exact rows_refl hR (by decide : 0 < 2) (by decide) _
        · simp only [f, hv, hw]; exact h1
        · simp only [f, hv, hw]; exact h3
    have hmax : IsGreatest (Set.range f) e4Top := by
      refine ⟨⟨⟨3, by rw [e4Code_size]; decide⟩, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val < 4 := by rw [← e4Code_size]; exact i.isLt
      interval_cases hv : i.val <;> simp only [f, hv]
      · exact ((e4Src_lt_e4Mid1.trans e4Mid1_lt_e4Mid2).trans e4Mid2_lt_e4Top).le
      · exact (e4Mid1_lt_e4Mid2.trans e4Mid2_lt_e4Top).le
      · exact e4Mid2_lt_e4Top.le
      · exact le_rfl
    exact hmin ⟨f, ⟨hmono, hrel⟩, hmax⟩

/-- No ordinal strictly below `e4Src` is the source of any `E₄`-configuration. -/
theorem e4_subsrc_no_e4 (hR : presents (· ≤ 2) false rows) {x₀ x₁ x₂ x₃ : Ord}
    (hx0 : x₀ < e4Src) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h2_01 : rows 2 x₀ x₁) (h1_12 : rows 1 x₁ x₂) (h2_23 : rows 2 x₂ x₃) : False :=
  hx0.not_ge (e4_source_le hR h01 h12 h23 h2_01 h1_12 h2_23)

/-! ### 4. Wilken 2021 §3.1 line 1228 shifted-tail reduction & `A₂` comparison -/

/-- **Wilken 2021 §3.1 line 1228 remark**: given `rows 2 e4Src e4Mid1`, `rows 1 0 (ε₀ * ω)`,
and the initial-segment isomorphism `IsoBelow rows e4Mid1 0 (ε₀ * (ω + 1) + 1)`, the second and
third atoms follow automatically from A-R1032's first pair, pinning `e4Value = e4Top`. -/
theorem e4_atoms_of_first_atom_and_iso (hR : presents (· ≤ 2) false rows)
    (h1 : rows 2 e4Src e4Mid1)
    (h0_om : rows 1 0 (e4Eps * ω))
    (hI : IsoBelow rows e4Mid1 0 (e4Eps * (ω + 1) + 1)) :
    e4Value = e4Top := by
  have hlt1 : e4Eps * ω < e4Eps * (ω + 1) + 1 := by
    calc e4Eps * ω < e4Eps * (ω + 1) := by
          rw [mul_add, mul_one]; exact lt_add_of_pos _ e4Eps_pos
      _ < e4Eps * (ω + 1) + 1 := lt_add_one _
  have hlt2 : e4Eps * (ω + 1) < e4Eps * (ω + 1) + 1 := lt_add_one _
  have h2 : rows 1 e4Mid1 e4Mid2 := by
    have := (hI.row (Or.inl rfl) (zero_le : 0 ≤ e4Eps * ω) hlt1).2 (by simpa using h0_om)
    simpa [e4Mid2] using this
  have h3 : rows 2 e4Mid2 e4Top := by
    have hfp : rows 2 (e4Eps * ω) (e4Eps * (ω + 1)) := by
      have h0 := firstPair_witness_of_presents hR
      change rows 2 (ε₀ * ω) (ε₀ * ω + ε₀) at h0
      have hε : ε₀ = e4Eps := rfl
      rw [hε, ← mul_add_one] at h0
      exact h0
    have hac : e4Eps * ω ≤ e4Eps * (ω + 1) := by
      rw [mul_add, mul_one]; exact le_self_add
    have := (hI.row (Or.inr rfl) hac hlt2).2 (by simpa using hfp)
    simpa [e4Mid2, e4Top] using this
  exact (e4Value_eq_e4Top_iff hR).2 ⟨h1, h2, h3⟩

/-- Strict comparison between `RnWilkenMuLandmarks`'s `A₂` lower bound and Wilken's `E₄`
top `e4Top`. -/
theorem a2_bound_lt_e4Top :
    e4Unit * (e4Eps + 1) + e4Eps * (ω + 1) < e4Top := by
  unfold e4Top e4Mid1 e4Src
  have h3 : e4Unit * (e4Eps + 1) + e4Eps * (ω + 1) < e4Unit * e4Eps * 2 := by
    calc e4Unit * (e4Eps + 1) + e4Eps * (ω + 1)
        < e4Unit * (e4Eps + 1) + e4Unit :=
          (add_lt_add_iff_left _).2 e4Eps_mul_omega_succ_lt_e4Unit
      _ = e4Unit * (e4Eps + 2) := by
          calc e4Unit * (e4Eps + 1) + e4Unit
              = e4Unit * (e4Eps + 1) + e4Unit * 1 := by rw [mul_one]
            _ = e4Unit * ((e4Eps + 1) + 1) := by rw [← mul_add]
            _ = e4Unit * (e4Eps + 2) := by rw [add_assoc]; norm_num
      _ ≤ e4Unit * (e4Eps * 2) := mul_le_mul_right (by
          calc e4Eps + 2 ≤ e4Eps + e4Eps := add_le_add_right two_lt_e4Eps.le e4Eps
            _ = e4Eps * 2 := by
              calc e4Eps + e4Eps = e4Eps * (1 + 1) := by rw [mul_add, mul_one]
                _ = e4Eps * 2 := by norm_num) e4Unit
      _ = e4Unit * e4Eps * 2 := by rw [mul_assoc]
  exact h3.trans (lt_add_of_pos _ (mul_pos e4Eps_pos (by simp)))

/-! ### 5. `R1Calculator` (`by decide`) row-1 shadows below `ε₀` -/

section R1Shadows

open R1Calculator

private def nOmega : ONote := .oadd (.oadd .zero 1 .zero) 1 .zero
private def nOmegaPlus1 : ONote := .oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)
private def nOmegaPlus2 : ONote := .oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 2 .zero)

/-- Corroborates the `< ε₀` row-1 shadow of the `E₄` tail (`ω ↦ ω + 1`). -/
theorem r1check_e4_tail_shadow :
    endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus2, by decide⟩ = false := by
  decide

end R1Shadows

end LogicUnity.CrossRepo.RnE4DirectUpper

/-! ### 6. Axiom audit -/

#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4Eps_mul_omega_lt_e4Unit
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4_mid1_dvd
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4_coordinates_forced
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.exact_e4_iff_atoms
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4Value_eq_e4Top_iff
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4_subsrc_no_e4
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.e4_atoms_of_first_atom_and_iso
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.a2_bound_lt_e4Top
#print axioms LogicUnity.CrossRepo.RnE4DirectUpper.r1check_e4_tail_shadow
