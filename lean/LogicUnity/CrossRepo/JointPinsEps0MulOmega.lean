import LogicUnity.CrossRepo.JointPinsEps0StageOneClosure

/-!
# JOINTPINS (`E`-Side): Unconditional ZFC Classification of `E` on `[0, ε₀ · ω]` and Sharpness of `CutLowerData ε₀`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side):
*"Does the closure stop at stage one (`S_E = C_E`)?"*

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `PLAll`) and compile against the unmodified repository (`d9c248f`) together with the
inbox module `LogicUnity.CrossRepo.JointPinsEps0StageOneClosure`.

## Main results

1. **Descending `omegaTower` sums in `PureR1` (`Section 1: TowerSums`):**
   - `principalSum_towerNote_succ`: `(principalSum (towerNote (k + 1))).repr = omegaTower (k + 1) + (principalSum (towerNote k)).repr`.
   - `towerSumNote M d j`: descending sum `omegaTower (M + d + 2) + … + omegaTower (M + d + 2 - j)`.
   - `pureR1_towerSum_reach`: for `j₁ ≤ j₂ ≤ d` and `z < omegaTower (M + 1)`,
     `PureR1.R1 (towerSum M d j₁) (towerSum M d j₂ + z)`.
   - `pureR1_towerSum_add_iff`: for `j ≤ d` and `0 < z₁`, `z₂ < omegaTower (M + 1)`,
     `PureR1.R1 (towerSum M d j + z₁) (towerSum M d j + z₂) ↔ PureR1.R1 z₁ z₂`.

2. **Exact ZFC classification of `E` on `[0, ε₀ · ω)` (`Section 2: BelowEps0MulOmega`):**
   - `E_eq_below_top_of_lt_eps0_mul_omega`: for every `E n x y` with `y n < ε₀ · ω`,
     `∀ i < n, x i = y i`.
   - `reach_lt_eps0_mul_omega_iff`: for `y < ε₀ · ω`, exact characterization of `Reach x y`
     in normal form `x = ε₀ · q₁ + r₁`, `y = ε₀ · q₂ + r₂` (`r₁, r₂ < ε₀`).
   - `E_succ_lt_eps0_mul_omega_iff`: for `y (k + 1) < ε₀ · ω`,
     `E (k + 1) x y ↔ Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧ (x (k + 1) = y (k + 1) ∨ ∃ r, y k < r ∧ r ≤ x (k + 1) ∧ Reach r (y (k + 1)))`.

3. **Limit at `ε₀ · ω` (`Section 3: AtEps0MulOmega`):**
   - `reach_eps0_mul_omega`: `∀ q : ℕ, 1 ≤ q → Reach (ε₀ · q) (ε₀ · ω)`.
   - `E_eq_below_top_of_le_eps0_mul_omega`: interior no-move through `y n ≤ ε₀ · ω`.
   - `eps0_mul_omega_lt_top_of_proper_move`: every proper moving-pin row `E n x y`
     (`∃ i < n, x i < y i`) satisfies `ε₀ · ω < y n`.
   - `reach_eps0_mul_omega_iff` & `E_succ_eps0_mul_omega_iff`: exact `Reach` and `E (k + 1)`
     classification at roof `y (k + 1) = ε₀ · ω`.

4. **Exact sharpness of `CutLowerData ε₀` on `(ε₀, ε₀ · ω]` (`Section 4: CutSharpness`):**
   - `not_pinnedBelowIn_of_reach`: `Reach a B → a < B → ¬ PinnedBelowIn B a`.
   - `not_pinnedBelowIn_eps0_of_le_eps0_mul_omega`, `not_pinnedDownIn_of_le_eps0_mul_omega`,
     `not_cutLowerData_of_le_eps0_mul_omega`: for every `B` with `ε₀ < B ≤ ε₀ · ω`,
     `¬ PinnedBelowIn B ε₀`, `¬ PinnedDownIn B`, and `¬ CutLowerData B`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5: R1Checks`).**
-/

namespace LogicUnity.CrossRepo.JointPinsEps0MulOmega

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

private abbrev O := Ordinal.{0}

/-! ### Section 0: Normal Form Below `ε₀ · ω` -/

section NormalForm

theorem eps0_pos : (0 : O) < eps0 := by
  have h0 : (0 : O) < omegaTower 0 := by simp [omegaTower]
  exact h0.trans (omegaTower_lt_eps0 0)

theorem eps0_ne_zero : eps0 ≠ 0 := eps0_pos.ne'

theorem lt_eps0_mul_omega_iff {α : O} :
    α < eps0 * ω ↔ ∃ (q : ℕ) (r : O), r < eps0 ∧ α = eps0 * (q : O) + r := by
  constructor
  · intro hlt
    have hdiv : α / eps0 < ω := (Ordinal.lt_mul_iff_div_lt eps0_ne_zero).mp hlt
    obtain ⟨q, hq⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨q, α % eps0, Ordinal.mod_lt α eps0_ne_zero, ?_⟩
    rw [← hq, Ordinal.div_add_mod]
  · rintro ⟨q, r, hr, rfl⟩
    have h1 : eps0 * (q : O) + r < eps0 * (q : O) + eps0 := add_lt_add_right hr _
    have h2 : eps0 * (q : O) + eps0 = eps0 * ((q + 1 : ℕ) : O) := by
      push_cast; rw [mul_add, mul_one]
    have h3 : eps0 * ((q + 1 : ℕ) : O) < eps0 * ω :=
      (Ordinal.isNormal_mul_right eps0_pos).strictMono (Ordinal.natCast_lt_omega0 (q + 1))
    exact h1.trans_le (h2 ▸ h3.le)

theorem eps0_mul_nat_add_lt_eps0_mul_omega (q : ℕ) {r : O} (hr : r < eps0) :
    eps0 * (q : O) + r < eps0 * ω :=
  lt_eps0_mul_omega_iff.mpr ⟨q, r, hr, rfl⟩

theorem eps0_mul_nat_lt_eps0_mul_omega (q : ℕ) : eps0 * (q : O) < eps0 * ω := by
  simpa using eps0_mul_nat_add_lt_eps0_mul_omega q eps0_pos

theorem eps0_mul_add_lt_iff {q₁ q₂ : ℕ} {r₁ r₂ : O} (hr₁ : r₁ < eps0) (hr₂ : r₂ < eps0) :
    eps0 * (q₁ : O) + r₁ < eps0 * (q₂ : O) + r₂ ↔
      q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ < r₂) := by
  constructor
  · intro hlt
    rcases lt_trichotomy q₁ q₂ with hq | rfl | hq
    · exact Or.inl hq
    · exact Or.inr ⟨rfl, (add_lt_add_iff_left _).mp hlt⟩
    · exfalso
      have hle : q₂ + 1 ≤ q₁ := hq
      have h1 : eps0 * (q₂ : O) + r₂ < eps0 * ((q₂ + 1 : ℕ) : O) := by
        have hmul : eps0 * ((q₂ + 1 : ℕ) : O) = eps0 * (q₂ : O) + eps0 := by
          push_cast; rw [mul_add, mul_one]
        rw [hmul]; exact add_lt_add_right hr₂ _
      have h2 : eps0 * ((q₂ + 1 : ℕ) : O) ≤ eps0 * (q₁ : O) :=
        mul_le_mul_right (Nat.cast_le.mpr hle) eps0
      exact not_lt_of_ge (h2.trans le_self_add) (hlt.trans h1)
  · rintro (hq | ⟨rfl, hr⟩)
    · have hle : q₁ + 1 ≤ q₂ := hq
      have h1 : eps0 * (q₁ : O) + r₁ < eps0 * ((q₁ + 1 : ℕ) : O) := by
        have hmul : eps0 * ((q₁ + 1 : ℕ) : O) = eps0 * (q₁ : O) + eps0 := by
          push_cast; rw [mul_add, mul_one]
        rw [hmul]; exact add_lt_add_right hr₁ _
      have h2 : eps0 * ((q₁ + 1 : ℕ) : O) ≤ eps0 * (q₂ : O) :=
        mul_le_mul_right (Nat.cast_le.mpr hle) eps0
      exact h1.trans_le (h2.trans le_self_add)
    · exact add_lt_add_right hr _

theorem eps0_mul_add_le_iff {q₁ q₂ : ℕ} {r₁ r₂ : O} (hr₁ : r₁ < eps0) (hr₂ : r₂ < eps0) :
    eps0 * (q₁ : O) + r₁ ≤ eps0 * (q₂ : O) + r₂ ↔
      q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ ≤ r₂) := by
  rw [← not_lt, eps0_mul_add_lt_iff hr₂ hr₁]
  push Not
  constructor
  · intro ⟨h1, h2⟩
    rcases (Nat.le_iff_lt_or_eq.mp h1) with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, h2 rfl⟩
  · rintro (hlt | ⟨rfl, hle⟩)
    · exact ⟨hlt.le, fun h => (Nat.ne_of_lt hlt h.symm).elim⟩
    · exact ⟨le_rfl, fun _ => hle⟩

theorem eps0_mul_add_eq_iff {q₁ q₂ : ℕ} {r₁ r₂ : O} (hr₁ : r₁ < eps0) (hr₂ : r₂ < eps0) :
    eps0 * (q₁ : O) + r₁ = eps0 * (q₂ : O) + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  constructor
  · intro heq
    have h1 := (eps0_mul_add_le_iff hr₁ hr₂).mp heq.le
    have h2 := (eps0_mul_add_le_iff hr₂ hr₁).mp heq.ge
    rcases h1 with hlt | ⟨rfl, hr12⟩
    · rcases h2 with hgt | ⟨heq', _⟩
      · omega
      · omega
    · rcases h2 with hgt | ⟨_, hr21⟩
      · omega
      · exact ⟨rfl, le_antisymm hr12 hr21⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem eps0_mul_nat_add_mod_eq (q : ℕ) {r : O} (hr : r < eps0) :
    (eps0 * (q : O) + r) / eps0 = (q : O) ∧ (eps0 * (q : O) + r) % eps0 = r := by
  have hlt_ω : (eps0 * (q : O) + r) / eps0 < ω :=
    (Ordinal.lt_mul_iff_div_lt eps0_ne_zero).mp (eps0_mul_nat_add_lt_eps0_mul_omega q hr)
  obtain ⟨q', hq'⟩ := Ordinal.lt_omega0.mp hlt_ω
  have hmod_lt : (eps0 * (q : O) + r) % eps0 < eps0 := Ordinal.mod_lt _ eps0_ne_zero
  have heq : eps0 * (q' : O) + (eps0 * (q : O) + r) % eps0 = eps0 * (q : O) + r := by
    rw [← hq', Ordinal.div_add_mod]
  obtain ⟨rfl, hrm⟩ := (eps0_mul_add_eq_iff hmod_lt hr).mp heq
  exact ⟨hq', hrm⟩

private lemma shape_right_le' {n : ℕ} {u v : ℕ → O} (h : Shape n u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : v i ≤ v j :=
  hij.eq_or_lt.elim (fun heq => heq ▸ le_rfl) (fun hlt => (h.right i j hlt hj).le)

end NormalForm

/-! ### Section 1: Descending `omegaTower` Sums in `PureR1` -/

section TowerSums

theorem principalSum_towerNote_succ (k : ℕ) :
    (R1Calculator.principalSum (towerNote (k + 1)).val).repr =
      omegaTower (k + 1) + (R1Calculator.principalSum (towerNote k).val).repr := by
  haveI : (towerNote k).val.NF := (towerNote k).2
  have hstep := R1Calculator.principalSum_step_repr (e := (towerNote k).val) (a := 0) 1
    ((towerNote k).2.oadd 1 ONote.NFBelow.zero)
  change (R1Calculator.principalSum (ONote.oadd (towerNote k).val 1 0)).repr = _
  have h0 : (R1Calculator.principalSum 0).repr = 0 := rfl
  rw [hstep, h0, add_zero, PNat.val_ofNat, Nat.cast_one, mul_one]
  have hpow : ω ^ (towerNote k).val.repr = omegaTower (k + 1) := by
    change ω ^ (towerNote k).repr = omegaTower (k + 1)
    rw [towerNote_repr k]
    rfl
  rw [hpow]

theorem omegaTower_le_principalSum_towerNote (k : ℕ) :
    omegaTower k ≤ (R1Calculator.principalSum (towerNote k).val).repr := by
  cases k with
  | zero =>
    simp [towerNote, omegaTower, R1Calculator.principalSum]
  | succ k =>
    rw [principalSum_towerNote_succ k]
    exact le_self_add

/-- Descending sum of `j + 1` consecutive `omegaTower` terms starting at `M + d + 2`:
`omegaTower (M + d + 2) + omegaTower (M + d + 1) + … + omegaTower (M + d + 2 - j)`. -/
def towerSumNote (M d : ℕ) : ℕ → NONote
  | 0 => towerNote (M + d + 2)
  | j + 1 => ⟨(towerSumNote M d j).val + (towerNote (M + d + 2 - (j + 1))).val,
      ONote.add_nf _ _⟩

/-- Ordinal value of `towerSumNote M d j`. -/
noncomputable def towerSum (M d j : ℕ) : O := (towerSumNote M d j).repr

theorem towerSum_zero (M d : ℕ) : towerSum M d 0 = omegaTower (M + d + 2) := by
  simp [towerSum, towerSumNote, towerNote_repr]

theorem towerSum_succ (M d j : ℕ) :
    towerSum M d (j + 1) = towerSum M d j + omegaTower (M + d + 2 - (j + 1)) := by
  change ((towerSumNote M d j).val + (towerNote (M + d + 2 - (j + 1))).val).repr = _
  rw [ONote.repr_add]
  change towerSum M d j + (towerNote (M + d + 2 - (j + 1))).repr = _
  rw [towerNote_repr]

theorem towerNote_val_ne_zero (k : ℕ) : (towerNote k).val ≠ 0 := by
  cases k <;> simp [towerNote]

theorem towerSum_pos (M d j : ℕ) : (0 : O) < towerSum M d j := by
  induction j with
  | zero =>
    rw [towerSum_zero]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  | succ j ih =>
    rw [towerSum_succ]
    exact lt_of_lt_of_le ih le_self_add

theorem towerSumNote_val_ne_zero (M d j : ℕ) : (towerSumNote M d j).val ≠ 0 := by
  intro h
  have hr : towerSum M d j = 0 := by simp [towerSum, NONote.repr, h]
  exact (towerSum_pos M d j).ne' hr

theorem towerSum_mono (M d : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    towerSum M d j₁ ≤ towerSum M d j₂ := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih =>
    rw [towerSum_succ]
    exact ih.trans le_self_add

theorem towerSum_lt_eps0 (M d j : ℕ) : towerSum M d j < eps0 :=
  nonote_repr_lt_eps0 (towerSumNote M d j)

theorem towerSum_add_lt_eps0 (M d j : ℕ) {z : O} (hz : z < eps0) :
    towerSum M d j + z < eps0 := by
  rw [← omega_opow_eps0]
  exact Ordinal.isPrincipal_add_omega0_opow eps0
    (by simpa [omega_opow_eps0] using towerSum_lt_eps0 M d j)
    (by simpa [omega_opow_eps0] using hz)

theorem towerSum_add_lt_succ (M d j : ℕ) (hj : j < d) {z : O} (hz : z < omegaTower (M + 1)) :
    towerSum M d j + z < towerSum M d (j + 1) := by
  rw [towerSum_succ]
  apply add_lt_add_right
  refine hz.trans (omegaTower_strictMono ?_)
  omega

theorem towerSum_add_lt_of_lt (M d : ℕ) {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ ≤ d)
    {z : O} (hz : z < omegaTower (M + 1)) :
    towerSum M d j₁ + z < towerSum M d j₂ := by
  have h1 : towerSum M d j₁ + z < towerSum M d (j₁ + 1) :=
    towerSum_add_lt_succ M d j₁ (by omega) hz
  exact h1.trans_le (towerSum_mono M d hj)

theorem endpoint_towerSumNote_repr (M d j : ℕ) (hj : j ≤ d) :
    (R1Calculator.endpointNF (towerSumNote M d j)).repr =
      towerSum M d j + (R1Calculator.principalSum (towerNote (M + d + 1 - j)).val).repr := by
  cases j with
  | zero =>
    change (R1Calculator.endpoint (ONote.oadd (towerNote (M + d + 1)).val 1 0)).repr = _
    rw [R1Calculator.endpoint_principal_repr (towerNote (M + d + 1)).val (towerNote (M + d + 1)).2]
    have hpow : (ONote.oadd (towerNote (M + d + 1)).val 1 0).repr = towerSum M d 0 := by
      change (towerNote (M + d + 2)).repr = towerSum M d 0
      rw [towerNote_repr, towerSum_zero]
    rw [hpow]
    simp
  | succ j =>
    change (R1Calculator.endpoint ((towerSumNote M d j).val + (towerNote (M + d + 2 - (j + 1))).val)).repr = _
    rw [R1Calculator.endpoint_add_right_repr (towerSumNote M d j).2
      (towerNote (M + d + 2 - (j + 1))).2 (towerNote_val_ne_zero _)]
    have hk : M + d + 2 - (j + 1) = (M + d + 1 - (j + 1)) + 1 := by omega
    rw [hk]
    change towerSum M d j + (R1Calculator.endpoint (ONote.oadd (towerNote (M + d + 1 - (j + 1))).val 1 0)).repr = _
    rw [R1Calculator.endpoint_principal_repr _ (towerNote _).2]
    have hpow : (ONote.oadd (towerNote (M + d + 1 - (j + 1))).val 1 0).repr =
        omegaTower ((M + d + 1 - (j + 1)) + 1) := by
      change (towerNote ((M + d + 1 - (j + 1)) + 1)).repr = _
      exact towerNote_repr _
    rw [hpow, towerSum_succ, hk, add_assoc]
    exact (add_assoc _ _ _).symm

/-- `towerSum M d j₂ + omegaTower (M + 1) ≤ (endpointNF (towerSumNote M d j₁)).repr`
for all `j₁ ≤ j₂ ≤ d`. -/
theorem towerSum_add_le_endpoint (M d : ℕ) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2d : j₂ ≤ d) :
    towerSum M d j₂ + omegaTower (M + 1) ≤
      (R1Calculator.endpointNF (towerSumNote M d j₁)).repr := by
  -- Prove by induction on `j₂ - j₁` using `principalSum_towerNote_succ`.
  suffices h : ∀ t : ℕ, j₁ + t ≤ d →
      towerSum M d (j₁ + t) + (R1Calculator.principalSum (towerNote (M + d + 1 - (j₁ + t))).val).repr =
        (R1Calculator.endpointNF (towerSumNote M d j₁)).repr by
    have hEq := h (j₂ - j₁) (by omega)
    have hj : j₁ + (j₂ - j₁) = j₂ := by omega
    rw [hj] at hEq
    rw [← hEq]
    apply add_le_add_right
    have hle1 : omegaTower (M + 1) ≤ omegaTower (M + d + 1 - j₂) := by
      rcases Nat.eq_or_lt_of_le (show M + 1 ≤ M + d + 1 - j₂ by omega) with heq | hlt
      · rw [heq]
      · exact (omegaTower_strictMono hlt).le
    exact hle1.trans (omegaTower_le_principalSum_towerNote _)
  intro t ht
  induction t with
  | zero =>
    simp [endpoint_towerSumNote_repr M d j₁ (by omega)]
  | succ t iht =>
    have hprev := iht (by omega)
    rw [← hprev]
    have hidx : M + d + 1 - (j₁ + t) = (M + d + 1 - (j₁ + t + 1)) + 1 := by omega
    have hidx2 : M + d + 2 - (j₁ + t + 1) = (M + d + 1 - (j₁ + t + 1)) + 1 := by omega
    rw [show j₁ + (t + 1) = (j₁ + t) + 1 by omega]
    rw [towerSum_succ, hidx, principalSum_towerNote_succ, hidx2, add_assoc]

theorem pureR1_towerSum_reach (M d : ℕ) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2d : j₂ ≤ d)
    {z : O} (hz : z < omegaTower (M + 1)) :
    R1Calculator.PureR1.R1 (towerSum M d j₁) (towerSum M d j₂ + z) := by
  change R1Calculator.PureR1.R1 (towerSumNote M d j₁).repr (towerSum M d j₂ + z)
  rw [R1Calculator.PureR1.endpoint_semantic]
  refine ⟨(towerSum_mono M d h12).trans le_self_add, ?_⟩
  exact (add_le_add_right hz.le _).trans (towerSum_add_le_endpoint M d h12 h2d)

theorem pureR1_towerSum_add_iff (M d j : ℕ) {z₁ : O} (hz1_pos : (0 : O) < z₁)
    (hz1_lt : z₁ < eps0) (z₂ : O) :
    R1Calculator.PureR1.R1 (towerSum M d j + z₁) (towerSum M d j + z₂) ↔
      R1Calculator.PureR1.R1 z₁ z₂ := by
  obtain ⟨u, hu⟩ := exists_nonote_of_lt_eps0 hz1_lt
  have hu0 : u.val ≠ 0 := by
    intro h
    apply hz1_pos.ne'
    rw [← hu]; simp [NONote.repr, h]
  rw [← hu]
  exact pureR1_add_left_iff (towerSumNote M d j) u hu0 z₂

end TowerSums

/-! ### Section 2: Exact ZFC Classification of `E` on `[0, ε₀ · ω)` -/

section BelowEps0MulOmega

/-- Normal-form specification of `Reach x y` for `x, y < ε₀ · ω`. -/
def ReachSpec (x y : O) : Prop :=
  ∃ (q₁ q₂ : ℕ) (r₁ r₂ : O), r₁ < eps0 ∧ r₂ < eps0 ∧
    x = eps0 * (q₁ : O) + r₁ ∧ y = eps0 * (q₂ : O) + r₂ ∧
    ((q₁ = 0 ∧ q₂ = 0 ∧ R1Calculator.PureR1.R1 r₁ r₂) ∨
     (0 < q₁ ∧ q₁ = q₂ ∧ (r₁ = 0 ∨ R1Calculator.PureR1.R1 r₁ r₂)) ∨
     (0 < q₁ ∧ q₁ < q₂ ∧ r₁ = 0))

theorem reachSpec_iff {q₁ q₂ : ℕ} {r₁ r₂ : O} (hr₁ : r₁ < eps0) (hr₂ : r₂ < eps0) :
    ReachSpec (eps0 * (q₁ : O) + r₁) (eps0 * (q₂ : O) + r₂) ↔
      (q₁ = 0 ∧ q₂ = 0 ∧ R1Calculator.PureR1.R1 r₁ r₂) ∨
      (0 < q₁ ∧ q₁ = q₂ ∧ (r₁ = 0 ∨ R1Calculator.PureR1.R1 r₁ r₂)) ∨
      (0 < q₁ ∧ q₁ < q₂ ∧ r₁ = 0) := by
  constructor
  · rintro ⟨q₁', q₂', r₁', r₂', hr₁', hr₂', h1, h2, hcond⟩
    obtain ⟨rfl, rfl⟩ := (eps0_mul_add_eq_iff hr₁ hr₁').mp h1
    obtain ⟨rfl, rfl⟩ := (eps0_mul_add_eq_iff hr₂ hr₂').mp h2
    exact hcond
  · intro hcond
    exact ⟨q₁, q₂, r₁, r₂, hr₁, hr₂, rfl, rfl, hcond⟩

theorem reachSpec_of_mul_le {q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (h12 : q₁ ≤ q₂) {r₂ : O} (hr₂ : r₂ < eps0) :
    ReachSpec (eps0 * (q₁ : O)) (eps0 * (q₂ : O) + r₂) := by
  refine ⟨q₁, q₂, 0, r₂, eps0_pos, hr₂, by simp, rfl, ?_⟩
  rcases h12.eq_or_lt with rfl | hlt
  · exact Or.inr (Or.inl ⟨hq1, rfl, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨hq1, hlt, rfl⟩)

theorem reachSpec_le {x y : O} (h : ReachSpec x y) : x ≤ y := by
  obtain ⟨q₁, q₂, r₁, r₂, hr₁, hr₂, rfl, rfl, hcond⟩ := h
  rw [eps0_mul_add_le_iff hr₁ hr₂]
  rcases hcond with ⟨rfl, rfl, hR⟩ | ⟨_, rfl, hr0 | hR⟩ | ⟨_, hlt, rfl⟩
  · exact Or.inr ⟨rfl, R1Calculator.PureR1.R1_le hR⟩
  · exact Or.inr ⟨rfl, hr0 ▸ zero_le⟩
  · exact Or.inr ⟨rfl, R1Calculator.PureR1.R1_le hR⟩
  · exact Or.inl hlt

private lemma le_endpoint_repr (x : NONote) : x.repr ≤ (R1Calculator.endpointNF x).repr :=
  ((R1Calculator.PureR1.endpoint_semantic x x.repr).mp (R1Calculator.PureR1.R1_refl _)).2

private lemma pureR1_zero_right_eq {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

/-- Helper 1: If `f` is a response preserving `Reach` below `α` and sends `v_target` to `u_target`
with `ε₀ · q ≤ u_target ≤ v_target < α`, then `ε₀ · j ≤ f (ε₀ · j)` for all `1 ≤ j ≤ q`. -/
private lemma push_multiples_ge {α : O} (hα : α ≤ eps0 * ω)
    (ih_reach : ∀ {a b : O}, b < α → (Reach a b ↔ ReachSpec a b))
    {F : Finset O} {f : O → O}
    (hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q : ℕ} (hq : 1 ≤ q) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_lt : v_target < α)
    (hu_le_v : u_target ≤ v_target) (hu_ge : eps0 * (q : O) ≤ u_target)
    (hfu : f v_target = u_target)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
  obtain ⟨qu, ru, hru_lt, hu_eq⟩ := lt_eps0_mul_omega_iff.mp (hu_le_v.trans_lt (hv_lt.trans_le hα))
  obtain ⟨qv, rv, hrv_lt, hv_eq⟩ := lt_eps0_mul_omega_iff.mp (hv_lt.trans_le hα)
  have hq_le_qu : q ≤ qu := by
    have hle := hu_ge
    rw [hu_eq, ← add_zero (eps0 * (q : O))] at hle
    rcases (eps0_mul_add_le_iff eps0_pos hru_lt).mp hle with hlt | ⟨rfl, _⟩
    · exact hlt.le
    · exact le_rfl
  have hqu_le_qv : qu ≤ qv := by
    have hle := hu_le_v
    rw [hu_eq, hv_eq] at hle
    rcases (eps0_mul_add_le_iff hru_lt hrv_lt).mp hle with hlt | ⟨rfl, _⟩
    · exact hlt.le
    · exact le_rfl
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · -- `j + 1 = 1`
      have hR1 : Reach (eps0 * ((1 : ℕ) : O)) v_target := by
        rw [ih_reach hv_lt, hv_eq]
        exact reachSpec_of_mul_le le_rfl (hq.trans (hq_le_qu.trans hqu_le_qv)) hrv_lt
      have hRf : Reach (f (eps0 * ((1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul 1 le_rfl hq) _ hv_mem hR1
      have hu_ge_eps0 : eps0 ≤ u_target := by
        have h1 : eps0 * ((1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr hq) eps0
        simpa using h1.trans hu_ge
      have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRf hu_ge_eps0
      simpa using hge
    · have hprev : eps0 * (j : O) ≤ f (eps0 * (j : O)) := ihj hjpos (by omega)
      have hlt_step : f (eps0 * (j : O)) < f (eps0 * ((j + 1 : ℕ) : O)) := by
        refine hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq) ?_
        exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : eps0 * (j : O) < f (eps0 * ((j + 1 : ℕ) : O)) := hprev.trans_lt hlt_step
      have hsub_lt : f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O) < eps0 := by
        have h1 : eps0 * (j : O) + (f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)) <
            eps0 * (j : O) + eps0 := by
          rw [Ordinal.add_sub_cancel_of_le hge_j.le]
          have hmul : eps0 * (j : O) + eps0 = eps0 * ((j + 1 : ℕ) : O) := by
            push_cast; rw [mul_add, mul_one]
          rwa [hmul]
        exact (add_lt_add_iff_left _).mp h1
      set s : O := f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)
      have hs_eq : f (eps0 * ((j + 1 : ℕ) : O)) = eps0 * (j : O) + s :=
        (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : (0 : O) < s := by
        by_contra! hs0
        have hs_zero : s = 0 := le_antisymm hs0 zero_le
        rw [hs_eq, hs_zero, add_zero] at hge_j
        exact lt_irrefl _ hge_j
      have hR_next : Reach (eps0 * ((j + 1 : ℕ) : O)) v_target := by
        rw [ih_reach hv_lt, hv_eq]
        exact reachSpec_of_mul_le (by omega) (hjq.trans (hq_le_qu.trans hqu_le_qv)) hrv_lt
      have hRf_next : Reach (f (eps0 * ((j + 1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem hR_next
      have hu_lt_α : u_target < α := hu_le_v.trans_lt hv_lt
      have hspec : ReachSpec (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) := by
        rw [← hs_eq, ← hu_eq]
        exact (ih_reach hu_lt_α).mp hRf_next
      rcases (reachSpec_iff hsub_lt hru_lt).mp hspec with ⟨hj0, _, _⟩ | ⟨_, hjeq, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

/-- Helper 2: Interior no-move for any `E m u v` with `v m ≤ α ≤ ε₀ · ω`, given `Reach ↔ ReachSpec`
strictly below `α`. -/
private lemma no_move_from_ih {α : O} (hα : α ≤ eps0 * ω)
    (ih_reach : ∀ {a b : O}, b < α → (Reach a b ↔ ReachSpec a b))
    {m : ℕ} {u v : ℕ → O} (hE : E m u v) (hvm : v m ≤ α) :
    ∀ i < m, u i = v i := by
  classical
  intro i hi
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hv_lt_α : v i < α := (hE.shape.right i m hi le_rfl).trans_le hvm
  have hu_ge_eps0 : eps0 ≤ u i := by
    by_contra! hlt
    exact hne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
  obtain ⟨q₁, r₁, hr₁, hu_eq⟩ := lt_eps0_mul_omega_iff.mp
    (hlt_uv.trans (hv_lt_α.trans_le hα))
  obtain ⟨q₂, r₂, hr₂, hv_eq⟩ := lt_eps0_mul_omega_iff.mp (hv_lt_α.trans_le hα)
  have hq1_pos : 1 ≤ q₁ := by
    by_contra! hq0
    have hq_zero : q₁ = 0 := by omega
    rw [hu_eq, hq_zero] at hu_ge_eps0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hu_ge_eps0
    exact not_lt_of_ge hu_ge_eps0 hr₁
  have hq12 : q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ < r₂) := by
    rw [hu_eq, hv_eq] at hlt_uv
    exact (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt_uv
  rcases hq12 with hq_lt | ⟨rfl, hr_lt⟩
  · -- Case `q₁ < q₂`: pin `r₁ + 1` via `exists_isominimal_below`.
    have hr1s_lt : r₁ + 1 < eps0 := by
      rw [← omega_opow_eps0]
      exact Ordinal.isPrincipal_add_omega0_opow eps0
        (by simpa [omega_opow_eps0] using hr₁)
        (by
          have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
          simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
      by_contra! hall
      exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
    let c : O := omegaTower (n + 1)
    have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
    have hr1s_c : r₁ + 1 < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
    have hend : ∀ s ≤ r₁ + 1, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
      intro s hs rn hrn
      have hs_lt : rn.repr < ω ^ omegaTower n := by
        rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
      change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
      exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
    obtain ⟨U, hUc, hr1sU, hU⟩ := exists_isominimal_below hr1s_c hc_lt hend
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => eps0 * (q₁ : O) + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
          have hle : eps0 * (j : O) ≤ v i := by
            rw [hv_eq]
            exact (mul_le_mul_right (Nat.cast_le.mpr (hjq.trans hq_lt.le)) eps0).trans le_self_add
          exact hle.trans_lt hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          have hlt_vi : eps0 * (q₁ : O) + x < v i := by
            rw [hv_eq]
            exact (eps0_mul_add_lt_iff ((hUc x hx).trans hc_lt) hr₂).mpr (Or.inl hq_lt)
          exact hlt_vi.trans hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hF_U : ∀ x ∈ U, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge hα ih_reach rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hv_lt_α hlt_uv.le (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
    have hf_U_range : ∀ x ∈ U, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
        f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
      intro x hx
      have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
      have hlt : f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
        rw [← hu_eq, ← hf_vi]
        refine rf.mono _ (hF_U x hx) _ hviF ?_
        rw [hv_eq]
        exact (eps0_mul_add_lt_iff ((hUc x hx).trans hc_lt) hr₂).mpr (Or.inl hq_lt)
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
    have hg_add : ∀ x ∈ U, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2
      rw [← hg_add x hx] at h
      exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hylt_α : eps0 * (q₁ : O) + y < α := by
          refine ((eps0_mul_add_lt_iff ((hUc y hy).trans hc_lt) hr₂).mpr (Or.inl hq_lt)).trans ?_
          rwa [← hv_eq]
        have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
          rw [ih_reach hylt_α, reachSpec_iff ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt)]
          exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
        have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
            hRxy_E (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgy_lt_α : eps0 * (q₁ : O) + g y < α := by
          rw [hg_add y hy]
          exact (hf_U_range y hy).2.trans (hu_eq ▸ hlt_uv.trans hv_lt_α)
        have hgx_pos : (0 : O) < g x := by
          have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
          exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
        have hspec := (ih_reach hgy_lt_α).mp hRf
        rcases (reachSpec_iff ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁)).mp hspec with
          ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd hgx0 hgx_pos.ne'
        · exact hR
        · omega
    have hle := hU g hg_mono hg_keep
    have hlt := hg_lt_r1 (r₁ + 1) hr1sU
    exact not_lt_of_ge hle (hlt.trans (lt_add_one r₁))
  · -- Case `q₁ = q₂` and `r₁ < r₂`: use `not_eq_of_R1_preserving`.
    obtain ⟨G, hGle, hr2G, hG⟩ := not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := Mset ∪ G.image (fun x => eps0 * (q₁ : O) + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
        have hle : eps0 * (j : O) ≤ v i := by
          rw [hv_eq]
          exact (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans le_self_add
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        have hle : eps0 * (q₁ : O) + x ≤ v i := by
          rw [hv_eq]; exact add_le_add_right (hGle x hx) _
        exact hle.trans_lt hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hF_G : ∀ x ∈ G, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge hα ih_reach rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hv_lt_α hlt_uv.le (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
    have hf_G_range : ∀ x ∈ G, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
        f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
      intro x hx
      have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
      have hle : f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF (hv_eq ▸ add_lt_add_right hlt _)).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
    have hg_add : ∀ x ∈ G, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2
      rw [← hg_add x hx] at h
      exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hylt_α : eps0 * (q₁ : O) + y < α :=
          (add_le_add_right (hGle y hy) _).trans_lt (hv_eq ▸ hv_lt_α)
        have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
          rw [ih_reach hylt_α, reachSpec_iff ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂)]
          exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
        have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
            hRxy_E (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgy_lt_α : eps0 * (q₁ : O) + g y < α := by
          rw [hg_add y hy]
          exact (hf_G_range y hy).2.trans_lt (hu_eq ▸ hlt_uv.trans hv_lt_α)
        have hgx_pos : (0 : O) < g x := by
          have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
          exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
        have hspec := (ih_reach hgy_lt_α).mp hRf
        rcases (reachSpec_iff ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁)).mp hspec with
          ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd hgx0 hgx_pos.ne'
        · exact hR
        · omega
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (eps0 * (q₁ : O))).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- Helper 3: If `0 < r₁ < c < ε₀`, `¬ PureR1.R1 r₁ c`, and `ε₀ · q + c ≤ α ≤ ε₀ · ω` (`q ≥ 1`),
then `¬ Reach (ε₀ · q + r₁) α`, given `Reach ↔ ReachSpec` strictly below `α`. -/
private lemma not_reach_shifted_of_not_pureR1 {α : O} (_ : α ≤ eps0 * ω)
    (ih_reach : ∀ {a b : O}, b < α → (Reach a b ↔ ReachSpec a b))
    {q : ℕ} (hq : 1 ≤ q) {r₁ c : O} (hr1_pos : (0 : O) < r₁) (hr1c : r₁ < c) (hc : c < eps0)
    (hnotR1 : ¬ R1Calculator.PureR1.R1 r₁ c) (hcle : eps0 * (q : O) + c ≤ α) :
    ¬ Reach (eps0 * (q : O) + r₁) α := by
  classical
  intro hReach
  obtain ⟨rn, hrn⟩ := exists_nonote_of_lt_eps0 (hr1c.trans hc)
  have hrn0 : rn.val ≠ 0 := by
    intro h; apply hr1_pos.ne'; rw [← hrn]; simp [NONote.repr, h]
  let σn : NONote := ⟨initPart rn.val, initPart_nf rn.2⟩
  let σ : O := σn.repr
  let e : ONote := R1Calculator.lastExponent rn.val
  have he_nf : e.NF := R1Calculator.lastExponent_nf rn.2
  have hσ_lt : σ < r₁ := by
    rw [← hrn]; exact initPart_repr_lt rn.2 hrn0
  have hσ_add : σ + ω ^ e.repr = r₁ := by
    rw [← hrn]; exact initPart_add_lastExponent rn.2 hrn0
  have hend : ∀ s, σ < s → s ≤ r₁ → ∀ sn : NONote, sn.repr = s →
      (R1Calculator.endpointNF sn).repr < c := by
    intro s hs1 hs2 sn hsn
    rcases hs2.eq_or_lt with hsr1 | hlt_r1
    · subst hsr1
      by_contra! hge
      have hR1 : R1Calculator.PureR1.R1 s c := by
        rw [← hsn]
        exact (R1Calculator.PureR1.endpoint_semantic sn c).mpr ⟨hsn.symm ▸ hr1c.le, hge⟩
      exact hnotR1 hR1
    · -- `σ < s < σ + ω ^ e.repr`: shift down by `σ` and apply `endpoint_lt_principal_bound`.
      set t : O := s - σ
      have ht_add : σ + t = s := Ordinal.add_sub_cancel_of_le hs1.le
      have ht_pos : (0 : O) < t := by
        by_contra! ht0
        have : t = 0 := le_antisymm ht0 zero_le
        rw [this, add_zero] at ht_add
        exact hs1.ne ht_add
      have ht_lt : t < ω ^ e.repr := by
        rw [← add_lt_add_iff_left σ, ht_add, hσ_add]; exact hlt_r1
      obtain ⟨tn, htn⟩ := exists_nonote_of_lt_eps0 ((Ordinal.sub_le_self s σ).trans_lt (hlt_r1.trans (hr1c.trans hc)))
      have htn0 : tn.val ≠ 0 := by
        intro h; apply ht_pos.ne'; change s - σ = 0; rw [← htn]; simp [NONote.repr, h]
      have hep_eq : (R1Calculator.endpointNF sn).repr = σ + (R1Calculator.endpointNF tn).repr := by
        haveI : σn.val.NF := σn.2
        haveI : tn.val.NF := tn.2
        let σt : NONote := ⟨σn.val + tn.val, ONote.add_nf _ _⟩
        have hσt_repr : σt.repr = sn.repr := by
          change (σn.val + tn.val).repr = sn.repr
          rw [ONote.repr_add]
          change σ + tn.repr = sn.repr
          rw [htn, ht_add, hsn]
        have h1 : (R1Calculator.endpointNF sn).repr = (R1Calculator.endpointNF σt).repr := by
          have hR1_1 := (R1Calculator.PureR1.endpoint_semantic sn (R1Calculator.endpointNF σt).repr).mp
            (by
              rw [hσt_repr.symm]
              exact (R1Calculator.PureR1.endpoint_semantic σt _).mpr ⟨le_endpoint_repr σt, le_rfl⟩)
          have hR1_2 := (R1Calculator.PureR1.endpoint_semantic σt (R1Calculator.endpointNF sn).repr).mp
            (by
              rw [hσt_repr]
              exact (R1Calculator.PureR1.endpoint_semantic sn _).mpr ⟨le_endpoint_repr sn, le_rfl⟩)
          exact le_antisymm hR1_2.2 hR1_1.2
        rw [h1]
        change (R1Calculator.endpoint (σn.val + tn.val)).repr = _
        exact R1Calculator.endpoint_add_right_repr σn.2 tn.2 htn0
      rw [hep_eq]
      have hep_t : (R1Calculator.endpointNF tn).repr < ω ^ e.repr := by
        change (R1Calculator.endpoint tn.val).repr < ω ^ e.repr
        exact R1Calculator.endpoint_lt_principal_bound tn.2 (by change tn.repr < ω ^ e.repr; rw [htn]; exact ht_lt)
      exact ((add_lt_add_right hep_t σ).trans_eq hσ_add).trans hr1c
  obtain ⟨U, hUc, hσU, hr1U, hU⟩ := exists_relative_isominimal hσ_lt hr1c hc hend
  let F : Finset O := insert (eps0 * (q : O)) (U.image (fun x => eps0 * (q : O) + x))
  have hlowF : ∀ p ∈ F, p < α := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have h0c : eps0 * (q : O) < eps0 * (q : O) + c := by
        simpa using add_lt_add_right (hr1_pos.trans hr1c) (eps0 * (q : O))
      exact h0c.trans_le hcle
    · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      exact (add_lt_add_right (hUc x hx) _).trans_le hcle
  obtain ⟨f, rf⟩ := hReach.respond F hlowF
  have hF_0 : eps0 * (q : O) ∈ F := Finset.mem_insert_self _ _
  have hF_U : ∀ x ∈ U, eps0 * (q : O) + x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hf_0 : f (eps0 * (q : O)) = eps0 * (q : O) :=
    rf.fix _ hF_0 (by simpa using add_lt_add_right hr1_pos (eps0 * (q : O)))
  have hf_σ : f (eps0 * (q : O) + σ) = eps0 * (q : O) + σ :=
    rf.fix _ (hF_U σ hσU) (add_lt_add_right hσ_lt _)
  have hf_U_range : ∀ x ∈ U, eps0 * (q : O) ≤ f (eps0 * (q : O) + x) ∧
      f (eps0 * (q : O) + x) < eps0 * (q : O) + r₁ := by
    intro x hx
    have hge : eps0 * (q : O) ≤ f (eps0 * (q : O) + x) := by
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
      · simp [← h0, hf_0]
      · exact (hf_0 ▸ (rf.mono _ hF_0 _ (hF_U x hx)
          (by simpa using add_lt_add_right hpos (eps0 * (q : O))))).le
    exact ⟨hge, rf.bound _ (hF_U x hx)⟩
  let g : O → O := fun x => f (eps0 * (q : O) + x) - eps0 * (q : O)
  have hg_add : ∀ x ∈ U, eps0 * (q : O) + g x = f (eps0 * (q : O) + x) := fun x hx =>
    Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
  have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
    have h := (hf_U_range x hx).2
    rw [← hg_add x hx] at h
    exact (add_lt_add_iff_left _).mp h
  have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
    rw [← add_lt_add_iff_left (eps0 * (q : O)), hg_add x hx, hg_add y hy]
    exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
  have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
    intro x hx y hy hRxy
    rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
    · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
      rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
    · have hylt_α : eps0 * (q : O) + y < α := (add_lt_add_right (hUc y hy) _).trans_le hcle
      have hRxy_E : Reach (eps0 * (q : O) + x) (eps0 * (q : O) + y) := by
        rw [ih_reach hylt_α, reachSpec_iff ((hUc x hx).trans hc) ((hUc y hy).trans hc)]
        exact Or.inr (Or.inl ⟨hq, rfl, Or.inr hRxy⟩)
      have hRf : Reach (eps0 * (q : O) + g x) (eps0 * (q : O) + g y) := by
        rw [hg_add x hx, hg_add y hy]
        exact rf.keep 0 (fun _ => eps0 * (q : O) + x) (fun _ => eps0 * (q : O) + y)
          hRxy_E (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
      have hgy_lt_α : eps0 * (q : O) + g y < α := by
        rw [hg_add y hy]
        exact (hf_U_range y hy).2.trans ((add_lt_add_right hr1c _).trans_le hcle)
      have hgx_pos : (0 : O) < g x := by
        have h1 : eps0 * (q : O) < eps0 * (q : O) + g x := by
          rw [hg_add x hx]
          calc eps0 * (q : O) = f (eps0 * (q : O)) := hf_0.symm
            _ < f (eps0 * (q : O) + x) :=
              rf.mono _ hF_0 _ (hF_U x hx)
                (by simpa using add_lt_add_right hxpos (eps0 * (q : O)))
        exact (add_lt_add_iff_left (eps0 * (q : O))).mp (by simpa using h1)
      have hspec := (ih_reach hgy_lt_α).mp hRf
      rcases (reachSpec_iff ((hg_lt_r1 x hx).trans (hr1c.trans hc))
          ((hg_lt_r1 y hy).trans (hr1c.trans hc))).mp hspec with
        ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
      · omega
      · exact absurd hgx0 hgx_pos.ne'
      · exact hR
      · omega
  have hσ_le_gσ : σ ≤ g σ := by
    have hEq : g σ = σ := by
      apply (add_right_inj (eps0 * (q : O))).mp
      rw [hg_add σ hσU, hf_σ]
    exact hEq.ge
  exact not_lt_of_ge (hU g hg_mono hg_keep hσ_le_gσ) (hg_lt_r1 r₁ hr1U)

/-- Helper 4: If `E (k + 1) x y` fixes `y k = ε₀ · q + c`, has `x (k + 1) = ε₀ · q + r₁` with
`c < r₁ < b_top < ε₀`, `ε₀ · q + b_top ≤ y (k + 1) ≤ α ≤ ε₀ · ω` (`q ≥ 1`), and every `s ∈ (c, r₁]`
has `endpoint s < b_top`, then `False`. -/
private lemma not_E_succ_shifted_of_no_root {α : O} (hα : α ≤ eps0 * ω)
    (ih_reach : ∀ {a b : O}, b < α → (Reach a b ↔ ReachSpec a b))
    {k : ℕ} {x y : ℕ → O} (hE : E (k + 1) x y) (heq_k : x k = y k)
    {q : ℕ} (hq : 1 ≤ q) {c r₁ b_top : O}
    (hyk : y k = eps0 * (q : O) + c) (hxtop : x (k + 1) = eps0 * (q : O) + r₁)
    (hcr1 : c < r₁) (hr1b : r₁ < b_top) (hb_lt : b_top < eps0)
    (hble : eps0 * (q : O) + b_top ≤ y (k + 1)) (hytop : y (k + 1) ≤ α)
    (hend : ∀ s, c < s → s ≤ r₁ → ∀ sn : NONote, sn.repr = s →
      (R1Calculator.endpointNF sn).repr < b_top) :
    False := by
  classical
  obtain ⟨U, hUc, hcU, hr1U, hU⟩ := exists_relative_isominimal hcr1 hr1b hb_lt hend
  let Mset : Finset O := (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O))
  let F : Finset O := Mset ∪ U.image (fun z => eps0 * (q : O) + z)
  have hlowF : ∀ p ∈ F, p < y (k + 1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
      have h1 : eps0 * (j : O) ≤ eps0 * (q : O) := mul_le_mul_right (Nat.cast_le.mpr hjq) eps0
      have hb_pos : (0 : O) < b_top := (zero_le.trans_lt hcr1).trans hr1b
      exact (h1.trans_lt (by simpa using add_lt_add_right hb_pos (eps0 * (q : O)))).trans_le hble
    · rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
      exact (add_lt_add_right (hUc z hz) _).trans_le hble
  obtain ⟨f, rf⟩ := hE.respond F hlowF
  have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
  have hF_U : ∀ z ∈ U, eps0 * (q : O) + z ∈ F := fun z hz =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  have hykF : y k ∈ F := hyk ▸ hF_U c hcU
  have hf_yk : f (y k) = y k := (rf.pin k (Nat.le_succ k) hykF).trans heq_k
  have hyk_lt_α : y k < α := (hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl).trans_le hytop
  have hf_q : eps0 * (q : O) ≤ f (eps0 * (q : O)) :=
    push_multiples_ge hα ih_reach rf.mono
      (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
      hq hykF hyk_lt_α le_rfl (hyk ▸ le_self_add) hf_yk hF_mul q hq le_rfl
  have hf_U_range : ∀ z ∈ U, eps0 * (q : O) ≤ f (eps0 * (q : O) + z) ∧
      f (eps0 * (q : O) + z) < eps0 * (q : O) + r₁ := by
    intro z hz
    have hge : eps0 * (q : O) ≤ f (eps0 * (q : O) + z) := by
      rcases (zero_le : (0 : O) ≤ z).eq_or_lt with h0 | hpos
      · simpa [← h0] using hf_q
      · exact hf_q.trans (rf.mono _ (hF_mul q hq le_rfl) _ (hF_U z hz)
          (by simpa using add_lt_add_right hpos (eps0 * (q : O)))).le
    exact ⟨hge, hxtop ▸ rf.bound _ (hF_U z hz)⟩
  let g : O → O := fun z => f (eps0 * (q : O) + z) - eps0 * (q : O)
  have hg_add : ∀ z ∈ U, eps0 * (q : O) + g z = f (eps0 * (q : O) + z) := fun z hz =>
    Ordinal.add_sub_cancel_of_le (hf_U_range z hz).1
  have hg_lt_r1 : ∀ z ∈ U, g z < r₁ := fun z hz => by
    have h := (hf_U_range z hz).2
    rw [← hg_add z hz] at h
    exact (add_lt_add_iff_left _).mp h
  have hg_mono : ∀ a ∈ U, ∀ b ∈ U, a < b → g a < g b := fun a ha b hb hab => by
    rw [← add_lt_add_iff_left (eps0 * (q : O)), hg_add a ha, hg_add b hb]
    exact rf.mono _ (hF_U a ha) _ (hF_U b hb) (add_lt_add_right hab _)
  have hg_keep : ∀ a ∈ U, ∀ b ∈ U,
      R1Calculator.PureR1.R1 a b → R1Calculator.PureR1.R1 (g a) (g b) := by
    intro a ha b hb hRab
    rcases (zero_le : (0 : O) ≤ a).eq_or_lt with ha0 | hapos
    · have hb0 : b = 0 := pureR1_zero_right_eq (ha0 ▸ hRab)
      rw [← ha0, hb0]; exact R1Calculator.PureR1.R1_refl _
    · have hblt_α : eps0 * (q : O) + b < α :=
        ((add_lt_add_right (hUc b hb) _).trans_le hble).trans_le hytop
      have hRab_E : Reach (eps0 * (q : O) + a) (eps0 * (q : O) + b) := by
        rw [ih_reach hblt_α, reachSpec_iff ((hUc a ha).trans hb_lt) ((hUc b hb).trans hb_lt)]
        exact Or.inr (Or.inl ⟨hq, rfl, Or.inr hRab⟩)
      have hRf : Reach (eps0 * (q : O) + g a) (eps0 * (q : O) + g b) := by
        rw [hg_add a ha, hg_add b hb]
        exact rf.keep 0 (fun _ => eps0 * (q : O) + a) (fun _ => eps0 * (q : O) + b)
          hRab_E (fun _ _ => ⟨hF_U a ha, hF_U b hb⟩)
      have hgb_lt_α : eps0 * (q : O) + g b < α := by
        rw [hg_add b hb]
        exact ((hf_U_range b hb).2.trans ((add_lt_add_right hr1b _).trans_le hble)).trans_le hytop
      have hga_pos : (0 : O) < g a := by
        have h1 : eps0 * (q : O) < eps0 * (q : O) + g a := by
          rw [hg_add a ha]
          exact hf_q.trans_lt (rf.mono _ (hF_mul q hq le_rfl) _ (hF_U a ha)
            (by simpa using add_lt_add_right hapos (eps0 * (q : O))))
        exact (add_lt_add_iff_left (eps0 * (q : O))).mp (by simpa using h1)
      have hspec := (ih_reach hgb_lt_α).mp hRf
      rcases (reachSpec_iff ((hg_lt_r1 a ha).trans (hr1b.trans hb_lt))
          ((hg_lt_r1 b hb).trans (hr1b.trans hb_lt))).mp hspec with
        ⟨hq0, _, _⟩ | ⟨_, _, hga0 | hR⟩ | ⟨_, hlt, _⟩
      · omega
      · exact absurd hga0 hga_pos.ne'
      · exact hR
      · omega
  have hc_le_gc : c ≤ g c := by
    have hEq : g c = c := by
      apply (add_right_inj (eps0 * (q : O))).mp
      rw [hg_add c hcU, ← hyk, hf_yk, hyk]
    exact hEq.ge
  exact not_lt_of_ge (hU g hg_mono hg_keep hc_le_gc) (hg_lt_r1 r₁ hr1U)

/-- Helper 5 (Case B1): Constructing `Reach (ε₀ · q₁ + r₁) (ε₀ · q₁ + r₂)` for `q₁ ≥ 1`,
`0 < r₁ < r₂ < ε₀`, `PureR1.R1 r₁ r₂`, from IH below `ε₀ · q₁ + r₂`. -/
private lemma reach_same_block_of_ih {q₁ : ℕ} (hq1 : 1 ≤ q₁) {r₁ r₂ : O}
    (hr1_pos : (0 : O) < r₁) (hr12 : r₁ < r₂) (hr2_lt : r₂ < eps0)
    (hR1 : R1Calculator.PureR1.R1 r₁ r₂)
    (ih_nomove : ∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m < eps0 * (q₁ : O) + r₂ →
      ∀ i < m, u i = v i)
    (ih_reach : ∀ {a b : O}, b < eps0 * (q₁ : O) + r₂ → (Reach a b ↔ ReachSpec a b))
    (ih_succ : ∀ {k : ℕ} {u v : ℕ → O}, v (k + 1) < eps0 * (q₁ : O) + r₂ →
      (E (k + 1) u v ↔ Shape (k + 1) u v ∧ (∀ i ≤ k, u i = v i) ∧
        (u (k + 1) = v (k + 1) ∨ ∃ r, v k < r ∧ r ≤ u (k + 1) ∧ Reach r (v (k + 1))))) :
    Reach (eps0 * (q₁ : O) + r₁) (eps0 * (q₁ : O) + r₂) := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => add_le_add_right hr12.le _⟩, fun F hlow => ?_⟩
  let Fhi : Finset O := F.filter (fun p => eps0 * (q₁ : O) ≤ p)
  let G : Finset O := insert 0 (Fhi.image (fun p => p - eps0 * (q₁ : O)))
  have hlowG : ∀ z ∈ G, z < r₂ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hr1_pos.trans hr12
    · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      obtain ⟨hpF, hpge⟩ := Finset.mem_filter.mp hp
      have hplt : eps0 * (q₁ : O) + (p - eps0 * (q₁ : O)) < eps0 * (q₁ : O) + r₂ := by
        rw [Ordinal.add_sub_cancel_of_le hpge]; exact hlow p hpF
      exact (add_lt_add_iff_left _).mp hplt
  have hR_base : Reach r₁ r₂ := (reach_iff_pureR1_of_lt_eps0 hr2_lt).mpr hR1
  obtain ⟨g, rg⟩ := hR_base.respond G hlowG
  have hg0 : g 0 = 0 := rg.fix 0 (Finset.mem_insert_self _ _) hr1_pos
  have hmemG : ∀ p ∈ F, eps0 * (q₁ : O) ≤ p → p - eps0 * (q₁ : O) ∈ G := fun p hp hge =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hge⟩, rfl⟩)
  let f : O → O := fun p => if p < eps0 * (q₁ : O) then p else eps0 * (q₁ : O) + g (p - eps0 * (q₁ : O))
  have hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hblt : b < eps0 * (q₁ : O)
    · have halt : a < eps0 * (q₁ : O) := hab.trans hblt
      simpa [f, halt, hblt] using hab
    · by_cases halt : a < eps0 * (q₁ : O)
      · simp only [f, if_pos halt, if_neg hblt]
        exact halt.trans_le le_self_add
      · simp only [f, if_neg halt, if_neg hblt]
        have hage : eps0 * (q₁ : O) ≤ a := not_lt.mp halt
        have hbge : eps0 * (q₁ : O) ≤ b := not_lt.mp hblt
        have hsub : a - eps0 * (q₁ : O) < b - eps0 * (q₁ : O) := by
          rw [← add_lt_add_iff_left (eps0 * (q₁ : O)),
            Ordinal.add_sub_cancel_of_le hage, Ordinal.add_sub_cancel_of_le hbge]
          exact hab
        exact add_lt_add_right (rg.mono _ (hmemG a ha hage) _ (hmemG b hb hbge) hsub) _
  have hf_fix : ∀ a ∈ F, a < eps0 * (q₁ : O) + r₁ → f a = a := by
    intro a ha halt
    by_cases hlt : a < eps0 * (q₁ : O)
    · simp [f, hlt]
    · simp only [f, if_neg hlt]
      have hage : eps0 * (q₁ : O) ≤ a := not_lt.mp hlt
      have hsub : a - eps0 * (q₁ : O) < r₁ := by
        rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), Ordinal.add_sub_cancel_of_le hage]
        exact halt
      rw [rg.fix _ (hmemG a ha hage) hsub, Ordinal.add_sub_cancel_of_le hage]
  have hf_bound : ∀ a ∈ F, f a < eps0 * (q₁ : O) + r₁ := by
    intro a ha
    by_cases hlt : a < eps0 * (q₁ : O)
    · simp only [f, if_pos hlt]
      exact hlt.trans (by simpa using add_lt_add_right hr1_pos (eps0 * (q₁ : O)))
    · simp only [f, if_neg hlt]
      exact add_lt_add_right (rg.bound _ (hmemG a ha (not_lt.mp hlt))) _
  refine ⟨f, hf_mono, hf_fix, fun i hi ha => ?_, hf_bound, fun m u v hEuv hin => ?_⟩
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact absurd (hlow _ ha) (lt_irrefl _)
  · have hvm_lt : v m < eps0 * (q₁ : O) + r₂ := hlow (v m) (hin m le_rfl).2
    by_cases hvm_lo : v m < eps0 * (q₁ : O)
    · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hui : u i < eps0 * (q₁ : O) :=
          ((hEuv.shape.le i hi).trans (shape_right_le' hEuv.shape hi le_rfl)).trans_lt hvm_lo
        simp [f, hui]
      · have hvi : v i < eps0 * (q₁ : O) := (shape_right_le' hEuv.shape hi le_rfl).trans_lt hvm_lo
        simp [f, hvi]
    · have hvm_ge : eps0 * (q₁ : O) ≤ v m := not_lt.mp hvm_lo
      have hu_eq : ∀ i < m, u i = v i := ih_nomove hEuv hvm_lt
      rcases (hEuv.shape.le m le_rfl).eq_or_lt with htop_eq | htop_lt
      · have heq_all : ∀ i ≤ m, f (u i) = f (v i) := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt_i
          · rw [htop_eq]
          · rw [hu_eq i hlt_i]
        have hfu_mono : ∀ i j, i < j → j ≤ m → f (u i) < f (u j) := fun i j hij hj =>
          hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1 (hEuv.shape.left i j hij hj)
        exact (E.refl hfu_mono).congr (fun _ _ => rfl) (fun i hi => heq_all i hi)
      · have hfv_lt_top : f (v m) < eps0 * (q₁ : O) + r₂ :=
          (hf_bound (v m) (hin m le_rfl).2).trans (add_lt_add_right hr12 _)
        have hfv_eq : f (v m) = eps0 * (q₁ : O) + g (v m - eps0 * (q₁ : O)) := by
          simp [f, hvm_lo]
        have hgv_lt : g (v m - eps0 * (q₁ : O)) < eps0 :=
          (rg.bound _ (hmemG (v m) (hin m le_rfl).2 hvm_ge)).trans (hr12.trans hr2_lt)
        cases m with
        | zero =>
          have hRuv : Reach (u 0) (v 0) := hEuv.congr
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          have hspec := (ih_reach hvm_lt).mp hRuv
          have hRf : Reach (f (u 0)) (f (v 0)) := by
            rw [ih_reach hfv_lt_top]
            by_cases hu_lo : u 0 < eps0 * (q₁ : O)
            · have hf_u : f (u 0) = u 0 := by simp [f, hu_lo]
              rw [hf_u, hfv_eq]
              obtain ⟨qu, qv, ru, rv, hru, hrv, hu_eq', hv_eq', hcond⟩ := hspec
              have hqv : qv = q₁ := by
                have h1 : eps0 * (q₁ : O) ≤ v 0 := hvm_ge
                have h2 : v 0 < eps0 * (q₁ : O) + r₂ := hvm_lt
                rw [hv_eq'] at h1 h2
                have hle1 := (eps0_mul_add_le_iff eps0_pos hrv).mp (by simpa using h1)
                have hlt2 := (eps0_mul_add_lt_iff hrv hr2_lt).mp h2
                omega
              have hqu_lt : qu < q₁ := by
                rw [hu_eq'] at hu_lo
                rcases (eps0_mul_add_lt_iff hru eps0_pos).mp (by simpa using hu_lo) with h | ⟨_, h⟩
                · exact h
                · exact absurd h not_lt_zero
              rcases hcond with ⟨_, hqv0, _⟩ | ⟨_, hqeq, _⟩ | ⟨hqu_pos, _, hru0⟩
              · omega
              · omega
              · rw [hu_eq', hru0, add_zero]
                exact reachSpec_of_mul_le hqu_pos hqu_lt.le hgv_lt
            · have hu_ge : eps0 * (q₁ : O) ≤ u 0 := not_lt.mp hu_lo
              have hfu_eq : f (u 0) = eps0 * (q₁ : O) + g (u 0 - eps0 * (q₁ : O)) := by
                simp [f, hu_lo]
              rw [hfu_eq, hfv_eq]
              set a := u 0 - eps0 * (q₁ : O)
              set b := v 0 - eps0 * (q₁ : O)
              have ha_add : eps0 * (q₁ : O) + a = u 0 := Ordinal.add_sub_cancel_of_le hu_ge
              have hb_add : eps0 * (q₁ : O) + b = v 0 := Ordinal.add_sub_cancel_of_le hvm_ge
              have ha_lt : a < r₂ := hlowG a (hmemG (u 0) (hin 0 le_rfl).1 hu_ge)
              have hb_lt : b < r₂ := hlowG b (hmemG (v 0) (hin 0 le_rfl).2 hvm_ge)
              have hga_lt : g a < eps0 :=
                (rg.bound a (hmemG (u 0) (hin 0 le_rfl).1 hu_ge)).trans (hr12.trans hr2_lt)
              rw [reachSpec_iff hga_lt hgv_lt]
              rcases (zero_le : (0 : O) ≤ a).eq_or_lt with ha0 | hapos
              · exact Or.inr (Or.inl ⟨hq1, rfl, Or.inl (by rw [← ha0, hg0])⟩)
              · rw [← ha_add, ← hb_add, reachSpec_iff (ha_lt.trans hr2_lt) (hb_lt.trans hr2_lt)] at hspec
                rcases hspec with ⟨hq0, _, _⟩ | ⟨_, _, ha0' | hRab⟩ | ⟨_, hlt, _⟩
                · omega
                · exact absurd ha0' hapos.ne'
                · have hR_ab : Reach a b := (reach_iff_pureR1_of_lt_eps0 (hb_lt.trans hr2_lt)).mpr hRab
                  have hRg : Reach (g a) (g b) :=
                    rg.keep 0 (fun _ => a) (fun _ => b) hR_ab
                      (fun _ _ => ⟨hmemG (u 0) (hin 0 le_rfl).1 hu_ge,
                        hmemG (v 0) (hin 0 le_rfl).2 hvm_ge⟩)
                  exact Or.inr (Or.inl ⟨hq1, rfl, Or.inr ((reach_iff_pureR1_of_lt_eps0 hgv_lt).mp hRg)⟩)
                · omega
          exact hRf.congr
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; rfl)
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; rfl)
        | succ k =>
          have hsh_f : Shape (k + 1) (f ∘ u) (f ∘ v) :=
            ⟨fun i j hij hj => hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1
                (hEuv.shape.left i j hij hj),
             fun i j hij hj => hf_mono _ (hin i (hij.le.trans hj)).2 _ (hin j hj).2
                (hEuv.shape.right i j hij hj),
             fun i hi => by
               rcases (hEuv.shape.le i hi).eq_or_lt with heq | hlt
               · simp [heq]
               · exact (hf_mono _ (hin i hi).1 _ (hin i hi).2 hlt).le⟩
          have heq_f : ∀ i ≤ k, (f ∘ u) i = (f ∘ v) i := fun i hi =>
            congrArg f (hu_eq i (Nat.lt_succ_of_le hi))
          obtain ⟨_, _, htop_eq' | ⟨r, hvk_r, hr_u, hR_rv⟩⟩ := (ih_succ hvm_lt).mp hEuv
          · exact absurd htop_eq' htop_lt.ne
          · -- Produce `r'` with `f (v k) < r' ≤ f (u (k + 1))` and `Reach r' (f (v (k + 1)))`.
            suffices ∃ r', f (v k) < r' ∧ r' ≤ f (u (k + 1)) ∧ Reach r' (f (v (k + 1))) by
              obtain ⟨r', h1, h2, h3⟩ := this
              exact E_of_reach_between hsh_f heq_f h1 h2 h3
            by_cases hvk_lo : v k < eps0 * (q₁ : O)
            · -- `f (v k) = v k < ε₀ · q₁`
              by_cases hu_lo : u (k + 1) < eps0 * (q₁ : O)
              · -- Then `r ≤ u (k + 1) < ε₀ · q₁`, so `r = ε₀ · q` with `1 ≤ q < q₁`.
                have hr_lo : r < eps0 * (q₁ : O) := hr_u.trans_lt hu_lo
                have hspec_r := (ih_reach hvm_lt).mp hR_rv
                obtain ⟨qr, qv, rr, rv, hrr, hrv, hr_eq', hv_eq', hcond⟩ := hspec_r
                have hqv : qv = q₁ := by
                  have h1 : eps0 * (q₁ : O) ≤ v (k + 1) := hvm_ge
                  have h2 : v (k + 1) < eps0 * (q₁ : O) + r₂ := hvm_lt
                  rw [hv_eq'] at h1 h2
                  have hle1 := (eps0_mul_add_le_iff eps0_pos hrv).mp (by simpa using h1)
                  have hlt2 := (eps0_mul_add_lt_iff hrv hr2_lt).mp h2
                  omega
                have hqr_lt : qr < q₁ := by
                  rw [hr_eq'] at hr_lo
                  rcases (eps0_mul_add_lt_iff hrr eps0_pos).mp (by simpa using hr_lo) with h | ⟨_, h⟩
                  · exact h
                  · exact absurd h not_lt_zero
                rcases hcond with ⟨_, hqv0, _⟩ | ⟨_, hqeq, _⟩ | ⟨hqr_pos, _, hrr0⟩
                · omega
                · omega
                · refine ⟨r, by simpa [f, hvk_lo] using hvk_r, by simpa [f, hu_lo] using hr_u, ?_⟩
                  rw [ih_reach hfv_lt_top, hr_eq', hrr0, add_zero, hfv_eq]
                  exact reachSpec_of_mul_le hqr_pos hqr_lt.le hgv_lt
              · -- `v k < ε₀ · q₁ ≤ u (k + 1)`, so take `r' = ε₀ · q₁`!
                refine ⟨eps0 * (q₁ : O), by simp [f, hvk_lo], ?_, ?_⟩
                · simp only [f, if_neg hu_lo]; exact le_self_add
                · rw [ih_reach hfv_lt_top, hfv_eq]
                  exact reachSpec_of_mul_le hq1 le_rfl hgv_lt
            · -- `ε₀ · q₁ ≤ v k < r ≤ u (k + 1) < v (k + 1)`
              have hvk_ge : eps0 * (q₁ : O) ≤ v k := not_lt.mp hvk_lo
              have hr_ge : eps0 * (q₁ : O) ≤ r := hvk_ge.trans hvk_r.le
              have hu_ge : eps0 * (q₁ : O) ≤ u (k + 1) := hr_ge.trans hr_u
              set c := v k - eps0 * (q₁ : O)
              set r0 := r - eps0 * (q₁ : O)
              set a := u (k + 1) - eps0 * (q₁ : O)
              set b := v (k + 1) - eps0 * (q₁ : O)
              have hc_add : eps0 * (q₁ : O) + c = v k := Ordinal.add_sub_cancel_of_le hvk_ge
              have hr0_add : eps0 * (q₁ : O) + r0 = r := Ordinal.add_sub_cancel_of_le hr_ge
              have ha_add : eps0 * (q₁ : O) + a = u (k + 1) := Ordinal.add_sub_cancel_of_le hu_ge
              have hb_add : eps0 * (q₁ : O) + b = v (k + 1) := Ordinal.add_sub_cancel_of_le hvm_ge
              have hcr0 : c < r0 := by
                rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hc_add, hr0_add]; exact hvk_r
              have hr0a : r0 ≤ a := by
                rw [← add_le_add_iff_left (eps0 * (q₁ : O)), hr0_add, ha_add]; exact hr_u
              have hab : a < b := by
                rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), ha_add, hb_add]; exact htop_lt
              have hb_lt : b < r₂ := hlowG b (hmemG (v (k + 1)) (hin (k + 1) le_rfl).2 hvm_ge)
              have hr0_pos : (0 : O) < r0 := zero_le.trans_lt hcr0
              have hR1_r0b : R1Calculator.PureR1.R1 r0 b := by
                have hspec_r := (ih_reach hvm_lt).mp hR_rv
                rw [← hr0_add, ← hb_add, reachSpec_iff ((hr0a.trans_lt hab).trans (hb_lt.trans hr2_lt))
                  (hb_lt.trans hr2_lt)] at hspec_r
                rcases hspec_r with ⟨hq0, _, _⟩ | ⟨_, _, hr00 | hR⟩ | ⟨_, hlt, _⟩
                · omega
                · exact absurd hr00 hr0_pos.ne'
                · exact hR
                · omega
              -- Build `E 1 (c, a) (c, b)` on `G` and transport via `g`!
              let u1 : ℕ → O := fun i => if i = 0 then c else a
              let v1 : ℕ → O := fun i => if i = 0 then c else b
              have hE1 : E 1 u1 v1 := by
                refine (E_succ_iff_of_lt_eps0 (hb_lt.trans hr2_lt)).mpr ⟨⟨?_, ?_, ?_⟩, ?_, r0, ?_, ?_, hR1_r0b⟩
                · intro i j hij hj; have hi : i = 0 := by omega
                  have hj1 : j = 1 := by omega
                  subst hi; subst hj1; simp [u1, hcr0.trans_le hr0a]
                · intro i j hij hj; have hi : i = 0 := by omega
                  have hj1 : j = 1 := by omega
                  subst hi; subst hj1; simp [v1, (hcr0.trans_le hr0a).trans hab]
                · intro i hi; rcases Nat.eq_zero_or_pos i with rfl | hpos
                  · simp [u1, v1]
                  · have hi1 : i = 1 := by omega
                    subst hi1; simp [u1, v1, hab.le]
                · intro i hi; have hi0 : i = 0 := by omega
                  subst hi0; rfl
                · simpa [v1] using hcr0
                · simpa [u1] using hr0a
              have hin1 : ∀ i ≤ 1, u1 i ∈ G ∧ v1 i ∈ G := fun i hi => by
                rcases Nat.eq_zero_or_pos i with rfl | hpos
                · exact ⟨hmemG (v k) (hin k (Nat.le_succ k)).2 hvk_ge,
                    hmemG (v k) (hin k (Nat.le_succ k)).2 hvk_ge⟩
                · have hi1 : i = 1 := by omega
                  subst hi1
                  exact ⟨hmemG (u (k + 1)) (hin (k + 1) le_rfl).1 hu_ge,
                    hmemG (v (k + 1)) (hin (k + 1) le_rfl).2 hvm_ge⟩
              have hEg : E 1 (g ∘ u1) (g ∘ v1) := rg.keep 1 u1 v1 hE1 hin1
              obtain ⟨_, _, r0', hgc_r0', hr0'_ga, hR1_r0'gb⟩ :=
                (E_succ_iff_of_lt_eps0 (by simpa [v1] using hgv_lt)).mp hEg
              simp only [Function.comp_apply, u1, v1, ↓reduceIte] at hgc_r0' hr0'_ga hR1_r0'gb
              have hga_lt : g a < eps0 :=
                (rg.bound a (hmemG (u (k + 1)) (hin (k + 1) le_rfl).1 hu_ge)).trans (hr12.trans hr2_lt)
              refine ⟨eps0 * (q₁ : O) + r0', ?_, ?_, ?_⟩
              · simp only [f, if_neg hvk_lo]; exact add_lt_add_right hgc_r0' _
              · simp only [f, if_neg (not_lt_of_ge hu_ge)]; exact add_le_add_right hr0'_ga _
              · rw [ih_reach hfv_lt_top, hfv_eq, reachSpec_iff (hr0'_ga.trans_lt hga_lt) hgv_lt]
                exact Or.inr (Or.inl ⟨hq1, rfl, Or.inr hR1_r0'gb⟩)

/-- Helper 6 (Case B2): Constructing `Reach (ε₀ · q₁) (ε₀ · q₂ + r₂)` for `1 ≤ q₁ ≤ q₂`,
`r₂ < ε₀`, `ε₀ · q₁ < ε₀ · q₂ + r₂`, from IH below `ε₀ · q₂ + r₂`. -/
private lemma reach_mul_block_of_ih {q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (h12 : q₁ ≤ q₂)
    {r₂ : O} (hr2_lt : r₂ < eps0) (hlt_top : eps0 * (q₁ : O) < eps0 * (q₂ : O) + r₂)
    (ih_nomove : ∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m < eps0 * (q₂ : O) + r₂ →
      ∀ i < m, u i = v i)
    (ih_reach : ∀ {a b : O}, b < eps0 * (q₂ : O) + r₂ → (Reach a b ↔ ReachSpec a b))
    (ih_succ : ∀ {k : ℕ} {u v : ℕ → O}, v (k + 1) < eps0 * (q₂ : O) + r₂ →
      (E (k + 1) u v ↔ Shape (k + 1) u v ∧ (∀ i ≤ k, u i = v i) ∧
        (u (k + 1) = v (k + 1) ∨ ∃ r, v k < r ∧ r ≤ u (k + 1) ∧ Reach r (v (k + 1))))) :
    Reach (eps0 * (q₁ : O)) (eps0 * (q₂ : O) + r₂) := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hlt_top.le⟩, fun F hlow => ?_⟩
  let d : ℕ := q₂ - q₁
  -- Choose `M : ℕ` so every remainder `p % ε₀` for `p ∈ F` is `< omegaTower (M + 1)`.
  have hM : ∃ M : ℕ, ∀ p ∈ F, p % eps0 < omegaTower (M + 1) := by
    let Rset : Finset O := F.image (fun p => p % eps0)
    by_cases hRne : Rset.Nonempty
    · have hmax_lt : Rset.max' hRne < eps0 := by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.max'_mem Rset hRne)
        rw [← hp]; exact Ordinal.mod_lt p eps0_ne_zero
      have hex : ∃ n : ℕ, Rset.max' hRne < omegaTower n := by
        by_contra! hall
        exact not_le_of_gt hmax_lt (Ordinal.iSup_le hall)
      obtain ⟨n, hn⟩ := hex
      refine ⟨n, fun p hp => ?_⟩
      have hmem : p % eps0 ∈ Rset := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      exact (Rset.le_max' _ hmem).trans_lt (hn.trans (omegaTower_strictMono (Nat.lt_succ_self n)))
    · exact ⟨0, fun p hp => (hRne ⟨p % eps0, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩).elim⟩
  obtain ⟨M, hM⟩ := hM
  -- Helper: decompose any `p < ε₀ · q₂ + r₂` with `ε₀ · q₁ ≤ p` into `j ≤ d` and `z < ε₀`.
  have hdecomp : ∀ p, eps0 * (q₁ : O) ≤ p → p < eps0 * (q₂ : O) + r₂ →
      ∃ j ≤ d, p = eps0 * ((q₁ + j : ℕ) : O) + p % eps0 ∧ p % eps0 < eps0 := by
    intro p hge hlt
    obtain ⟨q, r, hr, hp_eq⟩ := lt_eps0_mul_omega_iff.mp
      (hlt.trans (eps0_mul_nat_add_lt_eps0_mul_omega q₂ hr2_lt))
    have hq_ge : q₁ ≤ q := by
      rw [hp_eq, ← add_zero (eps0 * (q₁ : O))] at hge
      rcases (eps0_mul_add_le_iff eps0_pos hr).mp hge with h | ⟨rfl, _⟩
      · exact h.le
      · exact le_rfl
    have hq_le : q ≤ q₂ := by
      rw [hp_eq] at hlt
      rcases (eps0_mul_add_lt_iff hr hr2_lt).mp hlt with h | ⟨rfl, _⟩
      · exact h.le
      · exact le_rfl
    have hmod : p % eps0 = r := by rw [hp_eq]; exact (eps0_mul_nat_add_mod_eq q hr).2
    refine ⟨q - q₁, by omega, ?_, hmod ▸ hr⟩
    rw [hmod, show q₁ + (q - q₁) = q by omega]; exact hp_eq
  -- Define `f`: fix `< ε₀ · q₁`, map `ε₀ · (q₁ + j) + z ↦ ε₀ · (q₁ - 1) + (towerSum M d j + z)`.
  let f : O → O := fun p =>
    if p < eps0 * (q₁ : O) then p
    else if h : p < eps0 * ω then
      let q := Classical.choose (Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt eps0_ne_zero).mp h))
      eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d (q - q₁) + p % eps0)
    else 0
  have hf_ge_eq : ∀ {p : O} {j : ℕ} {z : O}, z < eps0 →
      p = eps0 * ((q₁ + j : ℕ) : O) + z →
      f p = eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d j + z) := by
    intro p j z hz hp_eq
    have hplt : p < eps0 * ω := hp_eq ▸ eps0_mul_nat_add_lt_eps0_mul_omega (q₁ + j) hz
    have hpge : eps0 * (q₁ : O) ≤ p := by
      rw [hp_eq]
      exact (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_add_right q₁ j)) eps0).trans le_self_add
    have hnotlt : ¬ p < eps0 * (q₁ : O) := not_lt_of_ge hpge
    have hdivmod := eps0_mul_nat_add_mod_eq (q₁ + j) hz
    have hq_eq : Classical.choose (Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt eps0_ne_zero).mp hplt)) =
        q₁ + j := by
      have hspec := Classical.choose_spec
        (Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt eps0_ne_zero).mp hplt))
      have hdiv_p : p / eps0 = ((q₁ + j : ℕ) : O) := hp_eq ▸ hdivmod.1
      exact Nat.cast_injective (hspec.symm.trans hdiv_p)
    simp only [f, if_neg hnotlt, dif_pos hplt, hq_eq, Nat.add_sub_cancel_left]
    rw [hp_eq, hdivmod.2]
  have hf_lt_bound : ∀ p ∈ F, p < eps0 * (q₁ : O) →
      p < eps0 * ((q₁ - 1 : ℕ) : O) + towerSum M d 0 := by
    intro p hp hplt
    obtain ⟨q, r, hr, hp_eq⟩ := lt_eps0_mul_omega_iff.mp
      (hplt.trans (eps0_mul_nat_lt_eps0_mul_omega q₁))
    have hq_lt : q < q₁ := by
      rw [hp_eq, ← add_zero (eps0 * (q₁ : O))] at hplt
      rcases (eps0_mul_add_lt_iff hr eps0_pos).mp hplt with h | ⟨_, h⟩
      · exact h
      · exact absurd h (not_lt_zero)
    have hmod : p % eps0 = r := by rw [hp_eq]; exact (eps0_mul_nat_add_mod_eq q hr).2
    have hr_M : r < omegaTower (M + 1) := hmod ▸ hM p hp
    rw [hp_eq, eps0_mul_add_lt_iff hr (towerSum_lt_eps0 M d 0)]
    rcases (Nat.le_iff_lt_or_eq.mp (show q ≤ q₁ - 1 by omega)) with hql | rfl
    · exact Or.inl hql
    · refine Or.inr ⟨rfl, ?_⟩
      rw [towerSum_zero]
      exact hr_M.trans (omegaTower_strictMono (by omega))
  have hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hblt : b < eps0 * (q₁ : O)
    · have halt : a < eps0 * (q₁ : O) := hab.trans hblt
      simpa [f, halt, hblt] using hab
    · have hbge : eps0 * (q₁ : O) ≤ b := not_lt.mp hblt
      obtain ⟨jb, hjb_le, hb_eq, hzb_lt⟩ := hdecomp b hbge (hlow b hb)
      have hfb : f b = eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d jb + b % eps0) :=
        hf_ge_eq hzb_lt hb_eq
      by_cases halt : a < eps0 * (q₁ : O)
      · rw [show f a = a by simp [f, halt], hfb]
        exact (hf_lt_bound a ha halt).trans_le
          (add_le_add_right ((towerSum_mono M d (Nat.zero_le jb)).trans le_self_add) _)
      · have hage : eps0 * (q₁ : O) ≤ a := not_lt.mp halt
        obtain ⟨ja, hja_le, ha_eq, hza_lt⟩ := hdecomp a hage (hlow a ha)
        have hfa : f a = eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d ja + a % eps0) :=
          hf_ge_eq hza_lt ha_eq
        rw [hfa, hfb]
        apply add_lt_add_right
        rw [ha_eq, hb_eq, eps0_mul_add_lt_iff hza_lt hzb_lt] at hab
        rcases hab with hj_lt | ⟨hj_eq, hz_lt⟩
        · have hjab : ja < jb := by omega
          exact (towerSum_add_lt_of_lt M d hjab hjb_le (hM a ha)).trans_le le_self_add
        · have hjab : ja = jb := by omega
          rw [hjab]; exact add_lt_add_right hz_lt _
  have hf_fix : ∀ a ∈ F, a < eps0 * (q₁ : O) → f a = a := fun a _ hlt => by simp [f, hlt]
  have hf_bound : ∀ a ∈ F, f a < eps0 * (q₁ : O) := by
    intro a ha
    by_cases halt : a < eps0 * (q₁ : O)
    · simp [f, halt]
    · obtain ⟨ja, _, ha_eq, hza_lt⟩ := hdecomp a (not_lt.mp halt) (hlow a ha)
      rw [hf_ge_eq hza_lt ha_eq, ← add_zero (eps0 * (q₁ : O)),
        eps0_mul_add_lt_iff (towerSum_add_lt_eps0 M d ja hza_lt) eps0_pos]
      exact Or.inl (by omega)
  refine ⟨f, hf_mono, hf_fix, fun i hi ha => ?_, hf_bound, fun m u v hEuv hin => ?_⟩
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact absurd (hlow _ ha) (lt_irrefl _)
  · have hvm_lt : v m < eps0 * (q₂ : O) + r₂ := hlow (v m) (hin m le_rfl).2
    by_cases hvm_lo : v m < eps0 * (q₁ : O)
    · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hui : u i < eps0 * (q₁ : O) :=
          ((hEuv.shape.le i hi).trans (shape_right_le' hEuv.shape hi le_rfl)).trans_lt hvm_lo
        simp [f, hui]
      · have hvi : v i < eps0 * (q₁ : O) := (shape_right_le' hEuv.shape hi le_rfl).trans_lt hvm_lo
        simp [f, hvi]
    · have hvm_ge : eps0 * (q₁ : O) ≤ v m := not_lt.mp hvm_lo
      have hu_eq : ∀ i < m, u i = v i := ih_nomove hEuv hvm_lt
      rcases (hEuv.shape.le m le_rfl).eq_or_lt with htop_eq | htop_lt
      · have heq_all : ∀ i ≤ m, f (u i) = f (v i) := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt_i
          · rw [htop_eq]
          · rw [hu_eq i hlt_i]
        have hfu_mono : ∀ i j, i < j → j ≤ m → f (u i) < f (u j) := fun i j hij hj =>
          hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1 (hEuv.shape.left i j hij hj)
        exact (E.refl hfu_mono).congr (fun _ _ => rfl) (fun i hi => heq_all i hi)
      · have hfv_lt_top : f (v m) < eps0 * (q₂ : O) + r₂ :=
          (hf_bound (v m) (hin m le_rfl).2).trans hlt_top
        obtain ⟨jv, hjv_le, hv_eq, hzv_lt⟩ := hdecomp (v m) hvm_ge hvm_lt
        have hzv_M : v m % eps0 < omegaTower (M + 1) := hM (v m) (hin m le_rfl).2
        have hfv_eq : f (v m) = eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d jv + v m % eps0) :=
          hf_ge_eq hzv_lt hv_eq
        -- Helper: for any `r` with `Reach r (v m)`, build `r'` with `Reach r' (f (v m))`.
        have hreach_transport : ∀ {r : O}, Reach r (v m) →
            (r < eps0 * (q₁ : O) → Reach r (f (v m))) ∧
            (∀ {jr : ℕ} {zr : O}, jr ≤ d → zr < eps0 → r = eps0 * ((q₁ + jr : ℕ) : O) + zr →
              Reach (eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d jr + zr)) (f (v m))) := by
          intro r hRrv
          have hspec := (ih_reach hvm_lt).mp hRrv
          constructor
          · intro hr_lo
            obtain ⟨qr, qv', rr, rv', hrr, hrv', hr_eq', hv_eq', hcond⟩ := hspec
            have hqv' : qv' = q₁ + jv := by
              rw [hv_eq] at hv_eq'
              exact (eps0_mul_add_eq_iff hzv_lt hrv').mp hv_eq' |>.1.symm
            have hqr_lt : qr < q₁ := by
              rw [hr_eq', ← add_zero (eps0 * (q₁ : O))] at hr_lo
              rcases (eps0_mul_add_lt_iff hrr eps0_pos).mp hr_lo with h | ⟨_, h⟩
              · exact h
              · exact absurd h not_lt_zero
            rcases hcond with ⟨_, hqv0, _⟩ | ⟨_, hqeq, _⟩ | ⟨hqr_pos, _, hrr0⟩
            · omega
            · omega
            · rw [ih_reach hfv_lt_top, hr_eq', hrr0, add_zero, hfv_eq]
              exact reachSpec_of_mul_le hqr_pos (by omega) (towerSum_add_lt_eps0 M d jv hzv_lt)
          · intro jr zr hjr hzr hr_eq'
            rw [hr_eq', hv_eq, reachSpec_iff hzr hzv_lt] at hspec
            rw [ih_reach hfv_lt_top, hfv_eq,
              reachSpec_iff (towerSum_add_lt_eps0 M d jr hzr) (towerSum_add_lt_eps0 M d jv hzv_lt)]
            have hR1_img : R1Calculator.PureR1.R1 (towerSum M d jr + zr) (towerSum M d jv + v m % eps0) := by
              rcases hspec with ⟨hq0, _, _⟩ | ⟨_, hqeq, hzr0 | hR1_z⟩ | ⟨_, hqlt, hzr0⟩
              · omega
              · have hjeq : jr = jv := by omega
                rw [hjeq, hzr0, add_zero]
                exact pureR1_towerSum_reach M d le_rfl hjv_le hzv_M
              · have hjeq : jr = jv := by omega
                rw [hjeq]
                rcases (zero_le : (0 : O) ≤ zr).eq_or_lt with h0 | hpos
                · rw [← h0, add_zero]; exact pureR1_towerSum_reach M d le_rfl hjv_le hzv_M
                · exact (pureR1_towerSum_add_iff M d jv hpos hzr _).mpr hR1_z
              · have hjlt : jr < jv := by omega
                rw [hzr0, add_zero]
                exact pureR1_towerSum_reach M d hjlt.le hjv_le hzv_M
            rcases Nat.eq_zero_or_pos (q₁ - 1) with hq0 | hqpos
            · exact Or.inl ⟨hq0, hq0, hR1_img⟩
            · exact Or.inr (Or.inl ⟨hqpos, rfl, Or.inr hR1_img⟩)
        cases m with
        | zero =>
          have hRuv : Reach (u 0) (v 0) := hEuv.congr
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          have hRf : Reach (f (u 0)) (f (v 0)) := by
            by_cases hu_lo : u 0 < eps0 * (q₁ : O)
            · rw [show f (u 0) = u 0 by simp [f, hu_lo]]
              exact (hreach_transport hRuv).1 hu_lo
            · obtain ⟨ju, hju_le, hu_eq', hzu_lt⟩ := hdecomp (u 0) (not_lt.mp hu_lo) (htop_lt.trans hvm_lt)
              rw [hf_ge_eq hzu_lt hu_eq']
              exact (hreach_transport hRuv).2 hju_le hzu_lt hu_eq'
          exact hRf.congr
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; rfl)
            (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; rfl)
        | succ k =>
          have hsh_f : Shape (k + 1) (f ∘ u) (f ∘ v) :=
            ⟨fun i j hij hj => hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1
                (hEuv.shape.left i j hij hj),
             fun i j hij hj => hf_mono _ (hin i (hij.le.trans hj)).2 _ (hin j hj).2
                (hEuv.shape.right i j hij hj),
             fun i hi => by
               rcases (hEuv.shape.le i hi).eq_or_lt with heq | hlt
               · simp [heq]
               · exact (hf_mono _ (hin i hi).1 _ (hin i hi).2 hlt).le⟩
          have heq_f : ∀ i ≤ k, (f ∘ u) i = (f ∘ v) i := fun i hi =>
            congrArg f (hu_eq i (Nat.lt_succ_of_le hi))
          obtain ⟨_, _, htop_eq' | ⟨r, hvk_r, hr_u, hR_rv⟩⟩ := (ih_succ hvm_lt).mp hEuv
          · exact absurd htop_eq' htop_lt.ne
          · suffices ∃ r', f (v k) < r' ∧ r' ≤ f (u (k + 1)) ∧ Reach r' (f (v (k + 1))) by
              obtain ⟨r', h1, h2, h3⟩ := this
              exact E_of_reach_between hsh_f heq_f h1 h2 h3
            by_cases hr_lo : r < eps0 * (q₁ : O)
            · have hvk_lo : v k < eps0 * (q₁ : O) := hvk_r.trans hr_lo
              refine ⟨r, by simpa [f, hvk_lo] using hvk_r, ?_, (hreach_transport hR_rv).1 hr_lo⟩
              by_cases hu_lo : u (k + 1) < eps0 * (q₁ : O)
              · simpa [f, hu_lo] using hr_u
              · obtain ⟨ju, _, hu_eq', hzu_lt⟩ :=
                  hdecomp (u (k + 1)) (not_lt.mp hu_lo) (htop_lt.trans hvm_lt)
                rw [hf_ge_eq hzu_lt hu_eq']
                -- Since `Reach r (v (k + 1))` and `r < ε₀ · q₁`, `r = ε₀ · qr` with `qr ≤ q₁ - 1`.
                have hspec := (ih_reach hvm_lt).mp hR_rv
                obtain ⟨qr, qv', rr, rv', hrr, hrv', hr_eq', hv_eq', hcond⟩ := hspec
                have hqv' : qv' = q₁ + jv := by
                  rw [hv_eq] at hv_eq'
                  exact (eps0_mul_add_eq_iff hzv_lt hrv').mp hv_eq' |>.1.symm
                have hqr_lt : qr < q₁ := by
                  rw [hr_eq', ← add_zero (eps0 * (q₁ : O))] at hr_lo
                  rcases (eps0_mul_add_lt_iff hrr eps0_pos).mp hr_lo with h | ⟨_, h⟩
                  · exact h
                  · exact absurd h not_lt_zero
                rcases hcond with ⟨_, hqv0, _⟩ | ⟨_, hqeq, _⟩ | ⟨_, _, hrr0⟩
                · omega
                · omega
                · rw [hr_eq', hrr0, add_zero]
                  exact (mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0).trans le_self_add
            · -- `ε₀ · q₁ ≤ r ≤ u (k + 1) < v (k + 1)`
              have hr_ge : eps0 * (q₁ : O) ≤ r := not_lt.mp hr_lo
              have hu_ge : eps0 * (q₁ : O) ≤ u (k + 1) := hr_ge.trans hr_u
              obtain ⟨jr, hjr_le, hr_eq', hzr_lt⟩ := hdecomp r hr_ge (hr_u.trans_lt (htop_lt.trans hvm_lt))
              obtain ⟨ju, hju_le, hu_eq', hzu_lt⟩ := hdecomp (u (k + 1)) hu_ge (htop_lt.trans hvm_lt)
              -- Show `r % eps0 < omegaTower (M + 1)`: either `r % eps0 = 0` or `r % eps0 ≤ v (k + 1) % eps0`.
              have hzr_M : r % eps0 < omegaTower (M + 1) := by
                have hspec := (ih_reach hvm_lt).mp hR_rv
                rw [hr_eq', hv_eq, reachSpec_iff hzr_lt hzv_lt] at hspec
                rcases hspec with ⟨hq0, _, _⟩ | ⟨_, _, hz0 | hR1_z⟩ | ⟨_, _, hz0⟩
                · omega
                · rw [hz0]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
                · exact (R1Calculator.PureR1.R1_le hR1_z).trans_lt hzv_M
                · rw [hz0]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
              refine ⟨eps0 * ((q₁ - 1 : ℕ) : O) + (towerSum M d jr + r % eps0), ?_, ?_,
                (hreach_transport hR_rv).2 hjr_le hzr_lt hr_eq'⟩
              · -- `f (v k) < ε₀ · (q₁ - 1) + (towerSum M d jr + r % eps0)`
                by_cases hvk_lo : v k < eps0 * (q₁ : O)
                · rw [show f (v k) = v k by simp [f, hvk_lo]]
                  exact (hf_lt_bound (v k) (hin k (Nat.le_succ k)).2 hvk_lo).trans_le
                    (add_le_add_right ((towerSum_mono M d (Nat.zero_le jr)).trans le_self_add) _)
                · obtain ⟨jvk, hjvk_le, hvk_eq', hzvk_lt⟩ :=
                    hdecomp (v k) (not_lt.mp hvk_lo) (hvk_r.trans (hr_u.trans_lt (htop_lt.trans hvm_lt)))
                  rw [hf_ge_eq hzvk_lt hvk_eq']
                  apply add_lt_add_right
                  rw [hvk_eq', hr_eq', eps0_mul_add_lt_iff hzvk_lt hzr_lt] at hvk_r
                  rcases hvk_r with hj_lt | ⟨hj_eq, hz_lt⟩
                  · have h1 : jvk < jr := by omega
                    exact (towerSum_add_lt_of_lt M d h1 hjr_le
                      (hM (v k) (hin k (Nat.le_succ k)).2)).trans_le le_self_add
                  · have h1 : jvk = jr := by omega
                    rw [h1]; exact add_lt_add_right hz_lt _
              · -- `ε₀ · (q₁ - 1) + (towerSum M d jr + r % eps0) ≤ f (u (k + 1))`
                rw [hf_ge_eq hzu_lt hu_eq']
                apply add_le_add_right
                rw [hr_eq', hu_eq', eps0_mul_add_le_iff hzr_lt hzu_lt] at hr_u
                rcases hr_u with hj_lt | ⟨hj_eq, hz_le⟩
                · have h1 : jr < ju := by omega
                  exact (towerSum_add_lt_of_lt M d h1 hju_le hzr_M).le.trans le_self_add
                · have h1 : jr = ju := by omega
                  rw [h1]; exact add_le_add_right hz_le _

/-- Simultaneous transfinite induction classifying `E` completely at every roof `α < ε₀ · ω`. -/
private theorem classify_lt_eps0_mul_omega (α : O) (hα : α < eps0 * ω) :
    (∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m = α → ∀ i < m, u i = v i) ∧
    (∀ {a : O}, Reach a α ↔ ReachSpec a α) ∧
    (∀ {k : ℕ} {u v : ℕ → O}, v (k + 1) = α →
      (E (k + 1) u v ↔ Shape (k + 1) u v ∧ (∀ i ≤ k, u i = v i) ∧
        (u (k + 1) = v (k + 1) ∨ ∃ r, v k < r ∧ r ≤ u (k + 1) ∧ Reach r (v (k + 1))))) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have ih_nomove : ∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m < α → ∀ i < m, u i = v i :=
      fun hE hlt => (ih _ hlt (hlt.trans hα)).1 hE rfl
    have ih_reach : ∀ {a b : O}, b < α → (Reach a b ↔ ReachSpec a b) :=
      fun hlt => (ih _ hlt (hlt.trans hα)).2.1
    have ih_succ : ∀ {k : ℕ} {u v : ℕ → O}, v (k + 1) < α →
        (E (k + 1) u v ↔ Shape (k + 1) u v ∧ (∀ i ≤ k, u i = v i) ∧
          (u (k + 1) = v (k + 1) ∨ ∃ r, v k < r ∧ r ≤ u (k + 1) ∧ Reach r (v (k + 1)))) :=
      fun hlt => (ih _ hlt (hlt.trans hα)).2.2 rfl
    -- Property (A): interior no-move at roof `α`.
    have hA : ∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m = α → ∀ i < m, u i = v i :=
      fun hE hvm => no_move_from_ih hα.le ih_reach hE hvm.le
    -- Property (B): width-0 `Reach a α ↔ ReachSpec a α`.
    have hB : ∀ {a : O}, Reach a α ↔ ReachSpec a α := by
      intro a
      obtain ⟨q₂, r₂, hr₂, hα_eq⟩ := lt_eps0_mul_omega_iff.mp hα
      rcases Nat.eq_zero_or_pos q₂ with rfl | hq2_pos
      · -- `α = r₂ < ε₀`
        have hα_lt : α < eps0 := by simpa [hα_eq] using hr₂
        rw [reach_iff_pureR1_of_lt_eps0 hα_lt]
        constructor
        · intro hR1
          have ha_lt : a < eps0 := (R1Calculator.PureR1.R1_le hR1).trans_lt hα_lt
          exact ⟨0, 0, a, α, ha_lt, hα_lt, by simp, by simp, Or.inl ⟨rfl, rfl, hR1⟩⟩
        · rintro ⟨q₁, q₂', r₁, r₂', hr₁, hr₂', rfl, hα', hcond⟩
          have hq2'0 : q₂' = 0 ∧ r₂' = α :=
            (eps0_mul_add_eq_iff hr₂' hα_lt).mp (by rw [← hα']; simp)
          rcases hcond with ⟨rfl, _, hR1⟩ | ⟨hq1p, heq, _⟩ | ⟨hq1p, hlt, _⟩
          · simpa [hq2'0.2] using hR1
          · omega
          · omega
      · -- `q₂ ≥ 1`
        constructor
        · intro hR
          have ha_le : a ≤ α := reach_le hR
          rcases ha_le.eq_or_lt with rfl | ha_lt
          · rw [hα_eq, reachSpec_iff hr₂ hr₂]
            exact Or.inr (Or.inl ⟨hq2_pos, rfl, Or.inr (R1Calculator.PureR1.R1_refl r₂)⟩)
          · have ha_ge : eps0 ≤ a :=
              cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR
                (by
                  rw [hα_eq]
                  have h1 : eps0 * ((1 : ℕ) : O) ≤ eps0 * (q₂ : O) :=
                    mul_le_mul_right (Nat.cast_le.mpr hq2_pos) eps0
                  simpa using h1.trans le_self_add)
            obtain ⟨q₁, r₁, hr₁, ha_eq⟩ := lt_eps0_mul_omega_iff.mp (ha_lt.trans hα)
            have hq1_pos : 1 ≤ q₁ := by
              by_contra! hq0
              have hq_zero : q₁ = 0 := by omega
              rw [ha_eq, hq_zero] at ha_ge
              simp only [Nat.cast_zero, mul_zero, zero_add] at ha_ge
              exact not_lt_of_ge ha_ge hr₁
            rw [ha_eq, hα_eq] at ha_lt
            rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp ha_lt with hq_lt | ⟨rfl, hr_lt⟩
            · -- `1 ≤ q₁ < q₂`: must have `r₁ = 0`.
              rw [ha_eq, hα_eq, reachSpec_iff hr₁ hr₂]
              refine Or.inr (Or.inr ⟨hq1_pos, hq_lt, ?_⟩)
              by_contra hr1_ne0
              have hr1_pos : (0 : O) < r₁ := pos_iff_ne_zero.mpr hr1_ne0
              obtain ⟨rn, hrn⟩ := exists_nonote_of_lt_eps0 hr₁
              let c : O := (R1Calculator.endpointNF rn).repr + 1
              have hc_lt : c < eps0 := by
                rw [← omega_opow_eps0]
                exact Ordinal.isPrincipal_add_omega0_opow eps0
                  (by simpa [omega_opow_eps0] using nonote_repr_lt_eps0 (R1Calculator.endpointNF rn))
                  (by
                    have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
                    simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
              have hr1c : r₁ < c := (hrn ▸ le_endpoint_repr rn).trans_lt (lt_add_one _)
              have hnotR1 : ¬ R1Calculator.PureR1.R1 r₁ c := by
                intro hR1
                have hle := ((R1Calculator.PureR1.endpoint_semantic rn c).mp (hrn.symm ▸ hR1)).2
                exact not_lt_of_ge hle (lt_add_one _)
              have hcle : eps0 * (q₁ : O) + c ≤ α := by
                rw [hα_eq]
                exact ((eps0_mul_add_lt_iff hc_lt hr₂).mpr (Or.inl hq_lt)).le
              exact not_reach_shifted_of_not_pureR1 hα.le ih_reach hq1_pos hr1_pos hr1c hc_lt
                hnotR1 hcle (ha_eq ▸ hR)
            · -- `q₁ = q₂`, `r₁ < r₂`: either `r₁ = 0` or `PureR1.R1 r₁ r₂`.
              rw [ha_eq, hα_eq, reachSpec_iff hr₁ hr₂]
              refine Or.inr (Or.inl ⟨hq1_pos, rfl, ?_⟩)
              by_cases hr10 : r₁ = 0
              · exact Or.inl hr10
              · refine Or.inr ?_
                by_contra hnotR1
                exact not_reach_shifted_of_not_pureR1 hα.le ih_reach hq1_pos
                  (pos_iff_ne_zero.mpr hr10) hr_lt hr₂ hnotR1 (hα_eq ▸ le_rfl) (ha_eq ▸ hR)
        · -- Backward: `ReachSpec a α → Reach a α`
          intro hspec
          rcases (reachSpec_le hspec).eq_or_lt with heq | ha_lt
          · rw [heq]; exact reach_refl α
          · obtain ⟨q₁, q₂', r₁, r₂', hr₁, hr₂', ha_eq, hα_eq', hcond⟩ := hspec
            obtain ⟨hqeq, hreq⟩ := (eps0_mul_add_eq_iff hr₂ hr₂').mp (hα_eq.symm.trans hα_eq')
            subst hqeq; subst hreq
            rcases hcond with ⟨_, hq20, _⟩ | ⟨hq1p, rfl, rfl | hR1⟩ | ⟨hq1p, hqlt, rfl⟩
            · omega
            · rw [ha_eq, add_zero, hα_eq]
              exact reach_mul_block_of_ih hq1p le_rfl hr₂
                (by simpa [ha_eq, hα_eq] using ha_lt)
                (fun hE hlt => ih_nomove hE (hα_eq.symm ▸ hlt))
                (fun hlt => ih_reach (hα_eq.symm ▸ hlt))
                (fun hlt => ih_succ (hα_eq.symm ▸ hlt))
            · rcases (zero_le : (0 : O) ≤ r₁).eq_or_lt with h0 | hr1_pos
              · rw [ha_eq, ← h0, add_zero, hα_eq]
                exact reach_mul_block_of_ih hq1p le_rfl hr₂
                  (by simpa [ha_eq, ← h0, hα_eq] using ha_lt)
                  (fun hE hlt => ih_nomove hE (hα_eq.symm ▸ hlt))
                  (fun hlt => ih_reach (hα_eq.symm ▸ hlt))
                  (fun hlt => ih_succ (hα_eq.symm ▸ hlt))
              · have hr12 : r₁ < r₂ := by
                  rw [ha_eq, hα_eq] at ha_lt
                  exact (add_lt_add_iff_left _).mp ha_lt
                rw [ha_eq, hα_eq]
                exact reach_same_block_of_ih hq1p hr1_pos hr12 hr₂ hR1
                  (fun hE hlt => ih_nomove hE (hα_eq.symm ▸ hlt))
                  (fun hlt => ih_reach (hα_eq.symm ▸ hlt))
                  (fun hlt => ih_succ (hα_eq.symm ▸ hlt))
            · rw [ha_eq, add_zero, hα_eq]
              exact reach_mul_block_of_ih hq1p hqlt.le hr₂
                (by simpa [ha_eq, hα_eq] using ha_lt)
                (fun hE hlt => ih_nomove hE (hα_eq.symm ▸ hlt))
                (fun hlt => ih_reach (hα_eq.symm ▸ hlt))
                (fun hlt => ih_succ (hα_eq.symm ▸ hlt))
    -- Property (C): higher width `E (k + 1) u v` at roof `v (k + 1) = α`.
    have hC : ∀ {k : ℕ} {u v : ℕ → O}, v (k + 1) = α →
        (E (k + 1) u v ↔ Shape (k + 1) u v ∧ (∀ i ≤ k, u i = v i) ∧
          (u (k + 1) = v (k + 1) ∨ ∃ r, v k < r ∧ r ≤ u (k + 1) ∧ Reach r (v (k + 1)))) := by
      intro k u v hvtop
      constructor
      · intro hE
        have hsh : Shape (k + 1) u v := hE.shape
        have heq : ∀ i ≤ k, u i = v i := fun i hi => hA hE hvtop i (Nat.lt_succ_of_le hi)
        refine ⟨hsh, heq, ?_⟩
        rcases (hsh.le (k + 1) le_rfl).eq_or_lt with htop_eq | htop_lt
        · exact Or.inl htop_eq
        · refine Or.inr ?_
          obtain ⟨q₂, r₂, hr₂, hα_eq⟩ := lt_eps0_mul_omega_iff.mp hα
          rcases Nat.eq_zero_or_pos q₂ with rfl | hq2_pos
          · have hv_lt : v (k + 1) < eps0 := by rw [hvtop, hα_eq]; simpa using hr₂
            obtain ⟨_, _, r, hvk_r, hr_u, hR1⟩ := (E_succ_iff_of_lt_eps0 hv_lt).mp hE
            exact ⟨r, hvk_r, hr_u, (reach_iff_pureR1_of_lt_eps0 hv_lt).mpr hR1⟩
          · have hu_ge : eps0 ≤ u (k + 1) :=
              cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hE
                (by
                  rw [hvtop, hα_eq]
                  have h1 : eps0 * ((1 : ℕ) : O) ≤ eps0 * (q₂ : O) :=
                    mul_le_mul_right (Nat.cast_le.mpr hq2_pos) eps0
                  simpa using h1.trans le_self_add)
            obtain ⟨q₁, r₁, hr₁, hu_eq⟩ := lt_eps0_mul_omega_iff.mp
              ((htop_lt.trans_eq hvtop).trans hα)
            have hq1_pos : 1 ≤ q₁ := by
              by_contra! hq0
              have hq_zero : q₁ = 0 := by omega
              rw [hu_eq, hq_zero] at hu_ge
              simp only [Nat.cast_zero, mul_zero, zero_add] at hu_ge
              exact not_lt_of_ge hu_ge hr₁
            have hq12 : q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ < r₂) := by
              have h := htop_lt
              rw [hu_eq, hvtop, hα_eq] at h
              exact (eps0_mul_add_lt_iff hr₁ hr₂).mp h
            by_cases hvk_lt : v k < eps0 * (q₁ : O)
            · refine ⟨eps0 * (q₁ : O), hvk_lt, hu_eq ▸ le_self_add, ?_⟩
              rw [hvtop, hB, hα_eq]
              have hqle : q₁ ≤ q₂ := hq12.elim (fun h => h.le) (fun h => h.1.le)
              exact reachSpec_of_mul_le hq1_pos hqle hr₂
            · -- `ε₀ · q₁ ≤ v k < u (k + 1) = ε₀ · q₁ + r₁`
              have hvk_ge : eps0 * (q₁ : O) ≤ v k := not_lt.mp hvk_lt
              have hvk_lt_u : v k < u (k + 1) := by
                rw [← heq k le_rfl]; exact hsh.left k (k + 1) (Nat.lt_succ_self k) le_rfl
              set c := v k - eps0 * (q₁ : O)
              have hc_add : eps0 * (q₁ : O) + c = v k := Ordinal.add_sub_cancel_of_le hvk_ge
              have hcr1 : c < r₁ := by
                rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hc_add, ← hu_eq]; exact hvk_lt_u
              rcases hq12 with hq_lt | ⟨rfl, hr_lt⟩
              · -- `q₁ < q₂`: impossible via `not_E_succ_shifted_of_no_root`!
                obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ < omegaTower n := by
                  by_contra! hall
                  exact not_le_of_gt hr₁ (Ordinal.iSup_le hall)
                let b_top : O := omegaTower (n + 1)
                have hb_lt : b_top < eps0 := omegaTower_lt_eps0 (n + 1)
                have hr1b : r₁ < b_top := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
                have hble : eps0 * (q₁ : O) + b_top ≤ v (k + 1) := by
                  rw [hvtop, hα_eq]
                  exact ((eps0_mul_add_lt_iff hb_lt hr₂).mpr (Or.inl hq_lt)).le
                have hend : ∀ s, c < s → s ≤ r₁ → ∀ sn : NONote, sn.repr = s →
                    (R1Calculator.endpointNF sn).repr < b_top := by
                  intro s _ hs sn hsn
                  have hs_lt : sn.repr < ω ^ omegaTower n := by
                    rw [hsn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
                  change (R1Calculator.endpoint sn.val).repr < ω ^ omegaTower n
                  exact R1Calculator.endpoint_lt_principal_bound sn.2 hs_lt
                exact (not_E_succ_shifted_of_no_root hα.le ih_reach hE (heq k le_rfl) hq1_pos
                  hc_add.symm hu_eq hcr1 hr1b hb_lt hble hvtop.le hend).elim
              · -- `q₁ = q₂`, `c < r₁ < r₂ < ε₀`: must have a `PureR1`-root in `(c, r₁]`.
                by_contra! hno
                have hend : ∀ s, c < s → s ≤ r₁ → ∀ sn : NONote, sn.repr = s →
                    (R1Calculator.endpointNF sn).repr < r₂ := by
                  intro s hcs hsr1 sn hsn
                  by_contra! hge
                  have hR1 : R1Calculator.PureR1.R1 s r₂ := by
                    rw [← hsn]
                    exact (R1Calculator.PureR1.endpoint_semantic sn r₂).mpr
                      ⟨hsn.symm ▸ (hsr1.trans_lt hr_lt).le, hge⟩
                  have hR : Reach (eps0 * (q₁ : O) + s) (v (k + 1)) := by
                    rw [hvtop, hB, hα_eq, reachSpec_iff (hsr1.trans_lt hr₁) hr₂]
                    exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hR1⟩)
                  exact hno (eps0 * (q₁ : O) + s)
                    (hc_add ▸ add_lt_add_right hcs _)
                    (hu_eq ▸ add_le_add_right hsr1 _) hR
                exact not_E_succ_shifted_of_no_root hα.le ih_reach hE (heq k le_rfl) hq1_pos
                  hc_add.symm hu_eq hcr1 hr_lt hr₂ (by rw [hvtop, hα_eq]) hvtop.le hend
      · rintro ⟨hsh, heq, htop_eq | ⟨r, hvk_r, hr_u, hR_rv⟩⟩
        · have heq_all : ∀ i ≤ k + 1, u i = v i := fun i hi => by
            rcases hi.eq_or_lt with rfl | hlt
            · exact htop_eq
            · exact heq i (Nat.lt_succ_iff.mp hlt)
          exact (E.refl hsh.left).congr (fun _ _ => rfl) (fun i hi => heq_all i hi)
        · exact E_of_reach_between hsh heq hvk_r hr_u hR_rv
    exact ⟨hA, hB, hC⟩

/-- **Unconditional ZFC interior no-move below `ε₀ · ω`:**
for every `E n x y` with `y n < ε₀ · ω`, every coordinate below the top is fixed. -/
theorem E_eq_below_top_of_lt_eps0_mul_omega {n : ℕ} {x y : ℕ → O}
    (hE : E n x y) (hy : y n < eps0 * ω) : ∀ i < n, x i = y i :=
  (classify_lt_eps0_mul_omega (y n) hy).1 hE rfl

/-- **Exact ZFC width-0 classification below `ε₀ · ω`:**
for `y < ε₀ · ω`, `Reach x y ↔ ReachSpec x y`. -/
theorem reach_lt_eps0_mul_omega_iff {x y : O} (hy : y < eps0 * ω) :
    Reach x y ↔ ReachSpec x y :=
  (classify_lt_eps0_mul_omega y hy).2.1

/-- Explicit normal-form corollary for `Reach (ε₀ · q₁ + r₁) (ε₀ · q₂ + r₂)`. -/
theorem reach_eps0_mul_add_iff {q₁ q₂ : ℕ} {r₁ r₂ : O} (hr₁ : r₁ < eps0) (hr₂ : r₂ < eps0) :
    Reach (eps0 * (q₁ : O) + r₁) (eps0 * (q₂ : O) + r₂) ↔
      (q₁ = 0 ∧ q₂ = 0 ∧ R1Calculator.PureR1.R1 r₁ r₂) ∨
      (0 < q₁ ∧ q₁ = q₂ ∧ (r₁ = 0 ∨ R1Calculator.PureR1.R1 r₁ r₂)) ∨
      (0 < q₁ ∧ q₁ < q₂ ∧ r₁ = 0) := by
  rw [reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₂ hr₂),
    reachSpec_iff hr₁ hr₂]

/-- Every positive multiple `ε₀ · q₁` reaches every `ε₀ · q₂ + r₂` with `1 ≤ q₁ ≤ q₂`, `r₂ < ε₀`. -/
theorem reach_eps0_mul_of_le {q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (h12 : q₁ ≤ q₂) {r₂ : O} (hr₂ : r₂ < eps0) :
    Reach (eps0 * (q₁ : O)) (eps0 * (q₂ : O) + r₂) := by
  rw [reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₂ hr₂)]
  exact reachSpec_of_mul_le hq1 h12 hr₂

/-- **Exact ZFC higher-width classification below `ε₀ · ω`:**
for `y (k + 1) < ε₀ · ω`, `E (k + 1) x y` holds iff `Shape`, all coordinates `≤ k` are fixed,
and either `x (k + 1) = y (k + 1)` or there is a `Reach`-root `r ∈ (y k, x (k + 1)]`. -/
theorem E_succ_lt_eps0_mul_omega_iff {k : ℕ} {x y : ℕ → O} (hy : y (k + 1) < eps0 * ω) :
    E (k + 1) x y ↔
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        (x (k + 1) = y (k + 1) ∨ ∃ r, y k < r ∧ r ≤ x (k + 1) ∧ Reach r (y (k + 1))) :=
  (classify_lt_eps0_mul_omega (y (k + 1)) hy).2.2 rfl

end BelowEps0MulOmega

/-! ### Section 3: Limit at `ε₀ · ω` -/

section AtEps0MulOmega

/-- Every positive finite multiple `ε₀ · q` (`q ≥ 1`) reaches `ε₀ · ω` unconditionally in ZFC. -/
theorem reach_eps0_mul_omega {q : ℕ} (hq : 1 ≤ q) : Reach (eps0 * (q : O)) (eps0 * ω) := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => (eps0_mul_nat_lt_eps0_mul_omega q).le⟩,
    fun F hlow => ?_⟩
  -- Since `F` is finite and `F ⊂ ε₀ · ω`, find `N ≥ q` with `∀ p ∈ F, p < ε₀ · N`.
  have hN : ∃ N : ℕ, q ≤ N ∧ ∀ p ∈ F, p < eps0 * (N : O) := by
    by_cases hFne : F.Nonempty
    · obtain ⟨N0, r, hr, hmax⟩ := lt_eps0_mul_omega_iff.mp (hlow _ (Finset.max'_mem F hFne))
      refine ⟨max q (N0 + 1), le_max_left _ _, fun p hp => ?_⟩
      have hp_le : p ≤ eps0 * (N0 : O) + r := hmax ▸ F.le_max' p hp
      have hlt1 : eps0 * (N0 : O) + r < eps0 * ((N0 + 1 : ℕ) : O) := by
        rw [← add_zero (eps0 * ((N0 + 1 : ℕ) : O)), eps0_mul_add_lt_iff hr eps0_pos]
        exact Or.inl (Nat.lt_succ_self N0)
      have hle2 : eps0 * ((N0 + 1 : ℕ) : O) ≤ eps0 * ((max q (N0 + 1) : ℕ) : O) :=
        mul_le_mul_right (Nat.cast_le.mpr (le_max_right _ _)) eps0
      exact (hp_le.trans_lt hlt1).trans_le hle2
    · exact ⟨q, le_rfl, fun p hp => (hFne ⟨p, hp⟩).elim⟩
  obtain ⟨N, hqN, hFN⟩ := hN
  have hR_N : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
    simpa using reach_eps0_mul_of_le hq hqN eps0_pos
  obtain ⟨f, rf⟩ := hR_N.respond F hFN
  exact ⟨f, rf.mono, rf.fix, fun i hi ha => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact absurd (hlow _ ha) (lt_irrefl _), rf.bound, rf.keep⟩

/-- In particular, `ε₀` reaches `ε₀ · ω` unconditionally in ZFC. -/
theorem reach_eps0_to_eps0_mul_omega : Reach eps0 (eps0 * ω) := by
  simpa using reach_eps0_mul_omega (q := 1) le_rfl

/-- **Unconditional ZFC interior no-move through `y n ≤ ε₀ · ω`:**
for every `E n x y` with `y n ≤ ε₀ · ω`, every coordinate below the top is fixed. -/
theorem E_eq_below_top_of_le_eps0_mul_omega {n : ℕ} {x y : ℕ → O}
    (hE : E n x y) (hy : y n ≤ eps0 * ω) : ∀ i < n, x i = y i :=
  no_move_from_ih le_rfl (fun hlt => reach_lt_eps0_mul_omega_iff hlt) hE hy

/-- **Proper moving-pin lower bound (`ε₀ · ω` barrier):**
every proper moving-pin row `E n x y` (`∃ i < n, x i < y i`) satisfies `ε₀ · ω < y n`. -/
theorem eps0_mul_omega_lt_top_of_proper_move {n : ℕ} {x y : ℕ → O}
    (hE : E n x y) {i : ℕ} (hi : i < n) (hlt : x i < y i) : eps0 * ω < y n := by
  by_contra! hle
  exact hlt.ne (E_eq_below_top_of_le_eps0_mul_omega hE hle i hi)

/-- **Exact width-0 `Reach` classification at roof `ε₀ · ω`:**
`Reach x (ε₀ · ω) ↔ x = ε₀ · ω ∨ ∃ q ≥ 1, x = ε₀ · q`. -/
theorem reach_eps0_mul_omega_iff {x : O} :
    Reach x (eps0 * ω) ↔ x = eps0 * ω ∨ ∃ q : ℕ, 1 ≤ q ∧ x = eps0 * (q : O) := by
  constructor
  · intro hR
    rcases (reach_le hR).eq_or_lt with rfl | hx_lt
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hx_ge : eps0 ≤ x :=
        cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR
          (by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le)
      obtain ⟨q, r, hr, hx_eq⟩ := lt_eps0_mul_omega_iff.mp hx_lt
      have hq_pos : 1 ≤ q := by
        by_contra! hq0
        have hq_zero : q = 0 := by omega
        rw [hx_eq, hq_zero] at hx_ge
        simp only [Nat.cast_zero, mul_zero, zero_add] at hx_ge
        exact not_lt_of_ge hx_ge hr
      refine ⟨q, hq_pos, ?_⟩
      suffices hr0 : r = 0 by rw [hx_eq, hr0, add_zero]
      by_contra hr_ne0
      have hr_pos : (0 : O) < r := pos_iff_ne_zero.mpr hr_ne0
      obtain ⟨rn, hrn⟩ := exists_nonote_of_lt_eps0 hr
      let c : O := (R1Calculator.endpointNF rn).repr + 1
      have hc_lt : c < eps0 := by
        rw [← omega_opow_eps0]
        exact Ordinal.isPrincipal_add_omega0_opow eps0
          (by simpa [omega_opow_eps0] using nonote_repr_lt_eps0 (R1Calculator.endpointNF rn))
          (by
            have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
            simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
      have hrc : r < c := (hrn ▸ le_endpoint_repr rn).trans_lt (lt_add_one _)
      have hnotR1 : ¬ R1Calculator.PureR1.R1 r c := by
        intro hR1
        have hle := ((R1Calculator.PureR1.endpoint_semantic rn c).mp (hrn.symm ▸ hR1)).2
        exact not_lt_of_ge hle (lt_add_one _)
      exact not_reach_shifted_of_not_pureR1 le_rfl (fun hlt => reach_lt_eps0_mul_omega_iff hlt)
        hq_pos hr_pos hrc hc_lt hnotR1 (eps0_mul_nat_add_lt_eps0_mul_omega q hc_lt).le
        (hx_eq ▸ hR)
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact reach_refl _
    · exact reach_eps0_mul_omega hq

/-- **Exact higher-width `E (k + 1)` classification at roof `y (k + 1) = ε₀ · ω`.** -/
theorem E_succ_eps0_mul_omega_iff {k : ℕ} {x y : ℕ → O} (hy : y (k + 1) = eps0 * ω) :
    E (k + 1) x y ↔
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        (x (k + 1) = eps0 * ω ∨
          ∃ q : ℕ, 1 ≤ q ∧ y k < eps0 * (q : O) ∧ eps0 * (q : O) ≤ x (k + 1)) := by
  constructor
  · intro hE
    have hsh : Shape (k + 1) x y := hE.shape
    have heq : ∀ i ≤ k, x i = y i := fun i hi =>
      E_eq_below_top_of_le_eps0_mul_omega hE hy.le i (Nat.lt_succ_of_le hi)
    refine ⟨hsh, heq, ?_⟩
    rcases (hsh.le (k + 1) le_rfl).eq_or_lt with htop_eq | htop_lt
    · exact Or.inl (htop_eq.trans hy)
    · refine Or.inr ?_
      have hx_ge : eps0 ≤ x (k + 1) :=
        cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hE
          (by rw [hy]; simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le)
      obtain ⟨q₁, r₁, hr₁, hx_eq⟩ := lt_eps0_mul_omega_iff.mp (hy ▸ htop_lt)
      have hq1_pos : 1 ≤ q₁ := by
        by_contra! hq0
        have hq_zero : q₁ = 0 := by omega
        rw [hx_eq, hq_zero] at hx_ge
        simp only [Nat.cast_zero, mul_zero, zero_add] at hx_ge
        exact not_lt_of_ge hx_ge hr₁
      by_cases hyk_lt : y k < eps0 * (q₁ : O)
      · exact ⟨q₁, hq1_pos, hyk_lt, hx_eq ▸ le_self_add⟩
      · exfalso
        have hyk_ge : eps0 * (q₁ : O) ≤ y k := not_lt.mp hyk_lt
        have hyk_lt_x : y k < x (k + 1) := by
          rw [← heq k le_rfl]; exact hsh.left k (k + 1) (Nat.lt_succ_self k) le_rfl
        set c := y k - eps0 * (q₁ : O)
        have hc_add : eps0 * (q₁ : O) + c = y k := Ordinal.add_sub_cancel_of_le hyk_ge
        have hcr1 : c < r₁ := by
          rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hc_add, ← hx_eq]; exact hyk_lt_x
        obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ < omegaTower n := by
          by_contra! hall
          exact not_le_of_gt hr₁ (Ordinal.iSup_le hall)
        let b_top : O := omegaTower (n + 1)
        have hb_lt : b_top < eps0 := omegaTower_lt_eps0 (n + 1)
        have hr1b : r₁ < b_top := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
        have hble : eps0 * (q₁ : O) + b_top ≤ y (k + 1) :=
          hy ▸ (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hb_lt).le
        have hend : ∀ s, c < s → s ≤ r₁ → ∀ sn : NONote, sn.repr = s →
            (R1Calculator.endpointNF sn).repr < b_top := by
          intro s _ hs sn hsn
          have hs_lt : sn.repr < ω ^ omegaTower n := by
            rw [hsn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
          change (R1Calculator.endpoint sn.val).repr < ω ^ omegaTower n
          exact R1Calculator.endpoint_lt_principal_bound sn.2 hs_lt
        exact not_E_succ_shifted_of_no_root le_rfl (fun hlt => reach_lt_eps0_mul_omega_iff hlt)
          hE (heq k le_rfl) hq1_pos hc_add.symm hx_eq hcr1 hr1b hb_lt hble hy.le hend
  · rintro ⟨hsh, heq, htop_eq | ⟨q, hq, hyk_lt, hle_x⟩⟩
    · have heq_all : ∀ i ≤ k + 1, x i = y i := fun i hi => by
        rcases hi.eq_or_lt with rfl | hlt
        · exact htop_eq.trans hy.symm
        · exact heq i (Nat.lt_succ_iff.mp hlt)
      exact (E.refl hsh.left).congr (fun _ _ => rfl) (fun i hi => heq_all i hi)
    · exact E_of_reach_between hsh heq hyk_lt hle_x (hy ▸ reach_eps0_mul_omega hq)

end AtEps0MulOmega

/-! ### Section 4: Exact Sharpness of `CutLowerData ε₀` on `(ε₀, ε₀ · ω]` -/

section CutSharpness

/-- **General obstruction to `PinnedBelowIn`:**
if `Reach a B` holds with `a < B`, then `a` is NOT `PinnedBelowIn B`
(any finite positive `E`-demand witnessed strictly below `B` with coordinate `a` can be
transported strictly below `a` by responding to `Reach a B`). -/
theorem not_pinnedBelowIn_of_reach {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {a B : Ω} (hR : Reach a B) (_ : a < B) : ¬ PinnedBelowIn B a := by
  classical
  rintro ⟨k, D, i, hlc, v, hv, hvi, htop⟩
  let F : Finset Ω := Finset.univ.image v
  have sub (j : Fin (k + 1)) : v j ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ j)
  have low : ∀ p ∈ F, p < B := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hv.1.monotone (Fin.le_last j)).trans_lt htop
  obtain ⟨f, rf⟩ := hR.respond F low
  have hreal : Realizes D (f ∘ v) := hv.map sub rf.mono rf.keep
  have hle : a ≤ f (v i) := hlc.2 (f ∘ v) hreal
  rw [hvi] at hle
  exact not_lt_of_ge hle (rf.bound a (hvi ▸ sub i))

/-- Every `B` with `ε₀ < B ≤ ε₀ · ω` satisfies `Reach ε₀ B`. -/
theorem reach_eps0_of_le_eps0_mul_omega {B : O} (h1 : eps0 ≤ B) (h2 : B ≤ eps0 * ω) :
    Reach eps0 B := by
  rcases h2.eq_or_lt with rfl | hlt
  · exact reach_eps0_to_eps0_mul_omega
  · obtain ⟨q, r, hr, rfl⟩ := lt_eps0_mul_omega_iff.mp hlt
    have hq_pos : 1 ≤ q := by
      by_contra! hq0
      have hq_zero : q = 0 := by omega
      rw [hq_zero] at h1
      simp only [Nat.cast_zero, mul_zero, zero_add] at h1
      exact not_lt_of_ge h1 hr
    simpa using reach_eps0_mul_of_le (q₁ := 1) le_rfl hq_pos hr

/-- For every `B` with `ε₀ < B ≤ ε₀ · ω`, `ε₀` is NOT `PinnedBelowIn B`. -/
theorem not_pinnedBelowIn_eps0_of_le_eps0_mul_omega {B : O} (h1 : eps0 < B) (h2 : B ≤ eps0 * ω) :
    ¬ PinnedBelowIn B eps0 :=
  not_pinnedBelowIn_of_reach (reach_eps0_of_le_eps0_mul_omega h1.le h2) h1

/-- For every `B` with `ε₀ < B ≤ ε₀ · ω`, `PinnedDownIn B` FAILS. -/
theorem not_pinnedDownIn_of_le_eps0_mul_omega {B : O} (h1 : eps0 < B) (h2 : B ≤ eps0 * ω) :
    ¬ PinnedDownIn B := fun hpd =>
  not_pinnedBelowIn_eps0_of_le_eps0_mul_omega h1 h2 (hpd eps0 h1)

/-- **Exact sharpness of `CutLowerData ε₀` on `(ε₀, ε₀ · ω]`:**
for every `B` with `ε₀ < B ≤ ε₀ · ω`, `CutLowerData B` FAILS. -/
theorem not_cutLowerData_of_le_eps0_mul_omega {B : O} (h1 : eps0 < B) (h2 : B ≤ eps0 * ω) :
    ¬ CutLowerData B := fun hcut =>
  not_pinnedDownIn_of_le_eps0_mul_omega h1 h2 hcut.pinnedDownIn

end CutSharpness

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1Checks

private def nWW : ONote := ONote.oadd (ONote.oadd (ONote.oadd 0 1 0) 1 0) 1 0
private def nWW2 : ONote := ONote.oadd nWW 1 0
private def nWW3 : ONote := ONote.oadd nWW2 1 0

/-- `towerNote 3 = ω^(ω^ω)` reaches `ω^(ω^ω) + ω^ω + ω + 1` under `R1Calculator.intervalCheck`. -/
theorem r1_check_towerSum_chain :
    R1Calculator.intervalCheck ⟨nWW2, by decide⟩
      ⟨nWW2 + nWW + ONote.omega + 1, by decide⟩ = true := by decide

/-- Descending two-term tower sum `ω^(ω^(ω^ω)) + ω^(ω^ω)` reaches `+ ω^ω + 7`. -/
theorem r1_check_towerSum_two_step :
    R1Calculator.intervalCheck ⟨nWW3 + nWW2, by decide⟩
      ⟨nWW3 + nWW2 + nWW + 7, by decide⟩ = true := by decide

/-- Shift invariance on positive offsets: `ω^(ω^ω) + ω` reaches `ω^(ω^ω) + ω + 1` (since `endpoint ω = ω + 1`). -/
theorem r1_check_towerSum_shift_pos :
    R1Calculator.intervalCheck ⟨nWW2 + ONote.omega, by decide⟩
      ⟨nWW2 + ONote.omega + 1, by decide⟩ = true := by decide

/-- Shift invariance negative check: `ω^(ω^ω) + 1` does NOT reach `ω^(ω^ω) + 2`. -/
theorem r1_check_towerSum_shift_neg :
    R1Calculator.intervalCheck ⟨nWW2 + 1, by decide⟩
      ⟨nWW2 + 2, by decide⟩ = false := by decide

/-- Non-crossing across descending tower blocks: `ω^(ω^ω) + ω` does NOT reach `ω^(ω^ω) + ω^ω`. -/
theorem r1_check_towerSum_no_cross :
    R1Calculator.intervalCheck ⟨nWW2 + ONote.omega, by decide⟩
      ⟨nWW2 + nWW, by decide⟩ = false := by decide

end R1Checks

#print axioms principalSum_towerNote_succ
#print axioms pureR1_towerSum_reach
#print axioms pureR1_towerSum_add_iff
#print axioms E_eq_below_top_of_lt_eps0_mul_omega
#print axioms reach_lt_eps0_mul_omega_iff
#print axioms reach_eps0_mul_add_iff
#print axioms reach_eps0_mul_of_le
#print axioms E_succ_lt_eps0_mul_omega_iff
#print axioms reach_eps0_mul_omega
#print axioms reach_eps0_to_eps0_mul_omega
#print axioms E_eq_below_top_of_le_eps0_mul_omega
#print axioms eps0_mul_omega_lt_top_of_proper_move
#print axioms reach_eps0_mul_omega_iff
#print axioms E_succ_eps0_mul_omega_iff
#print axioms not_pinnedBelowIn_of_reach
#print axioms not_pinnedBelowIn_eps0_of_le_eps0_mul_omega
#print axioms not_pinnedDownIn_of_le_eps0_mul_omega
#print axioms not_cutLowerData_of_le_eps0_mul_omega
#print axioms r1_check_towerSum_chain
#print axioms r1_check_towerSum_two_step
#print axioms r1_check_towerSum_shift_pos
#print axioms r1_check_towerSum_shift_neg
#print axioms r1_check_towerSum_no_cross

end LogicUnity.CrossRepo.JointPinsEps0MulOmega
