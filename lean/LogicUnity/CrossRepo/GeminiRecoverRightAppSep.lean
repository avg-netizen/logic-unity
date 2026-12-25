import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Right-Application `PairSep` Pullback and Unconditional All-`n` `Fin 2` Invariance
# for Unequal-Shift Right-Application Pairs `{w₁ · b, w₂ · b}`

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`, `N:integrate-gemini-10` §2) with general, stage-independent (`∀ n`),
`Leveled`-free algebraic laws for strong movers at arbitrary limit ranks `o, o'`:

1. **Asymptotic Shift Dominance on Arbitrary Cofinal Orbits**:
   - `act_lt_act_of_codeShift_lt`: if `codeShift w₁ < codeShift w₂`, then for every
     `x ≥ kappa z (max (codeThreshold w₁) (codeThreshold w₂))`, `(eval z w₁)(x) < (eval z w₂)(x)`.
   - `exists_kappa_lt_of_codeShift_lt`: for every `b : Code`, `eval z w₁` and `eval z w₂`
     strictly separate on the critical orbit `kappa (eval z b) r` whenever `codeShift w₁ < codeShift w₂`.
2. **Right-Application `PairSep` Pullback**:
   - `pairSep_app_right_of_exists_kappa_ne`: for all `w₁, w₂, b : Code`, if `eval z w₁` and
     `eval z w₂` disagree at any point `kappa (eval z b) r`, then `eval z (.app w₁ b)` and
     `eval z (.app w₂ b)` satisfy `PairSep` (distinct critical points at `r = 0`, or distinct
     values at the named critical point `γ z (index (w₁ · rightIter b r'))` at the least `r = r' + 1`).
   - `pairSep_app_right_of_codeShift_ne`: unconditional `PairSep` for `{.app w₁ b, .app w₂ b}`
     whenever `codeShift w₁ ≠ codeShift w₂` (including the shielded equal-shift, same-critical-point
     regime `crit b < min (crit w₁) (crit w₂)`).
   - `pairSep_app_right_comm_of_crit_lt`: `PairSep` for the equal-shift commutator right-application
     pair `{.app (.comp u v) u, .app (.comp v u) u}` whenever `crit u < crit v`.
3. **Unconditional All-`n` `Fin 2` Invariance Families (Zero `Leveled`, Zero Stage Bounds)**:
   - `two_invariant_app_right_of_codeShift_ne` and `two_invariant_appPrefixList_app_right_of_codeShift_ne`:
     for all `w₁, w₂, b : Code` with `codeShift w₁ ≠ codeShift w₂` and any `l : List Code`.
   - Zero-hypothesis specializations: `{(compPowCode u m) · b, (compPowCode u k) · b}`,
     `{(u ∘ v) · b, u · b}`, `{(u ∘ v) · b, v · b}`, `{(u · v) · b, (u ∘ v) · b}`, and
     `{(u ∘ rightIter u r) · u, (rightIter u r ∘ u) · u}` (`1 ≤ r`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverRightAppSep

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverKappaShiftCoinc GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Asymptotic Shift Dominance on Arbitrary Cofinal Orbits -/

section ShiftDominance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Any ordinal `x ≥ kappa z k₀` is bracketed in `[kappa z k, kappa z (k + 1))` for some `k ≥ k₀`. -/
theorem exists_kappa_bracket (z : Self ho) {k₀ : ℕ} {x : Set.Iio o}
    (hx : kappa Alg z k₀ ≤ x) :
    ∃ k : ℕ, k₀ ≤ k ∧ kappa Alg z k ≤ x ∧ x < kappa Alg z (k + 1) := by
  have hex : ∃ n : ℕ, x < kappa Alg z n := orbit_cofinal z x
  have hn_lt : x < kappa Alg z (Nat.find hex) := Nat.find_spec hex
  have hk₀_lt_n : k₀ < Nat.find hex :=
    (kappa_strictMono z).lt_iff_lt.mp (lt_of_le_of_lt hx hn_lt)
  cases hn : Nat.find hex with
  | zero => omega
  | succ k =>
    refine ⟨k, by omega, ?_, by simpa [hn] using hn_lt⟩
    exact not_lt.mp (Nat.find_min hex (show k < Nat.find hex by omega))

/-- **Asymptotic Shift Dominance**:
if `codeShift w₁ < codeShift w₂`, then `(eval z w₁)(x) < (eval z w₂)(x)` for every
`x ≥ kappa z (max (codeThreshold w₁) (codeThreshold w₂))`. -/
theorem act_lt_act_of_codeShift_lt (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ < codeShift w₂) {x : Set.Iio o}
    (hx : kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z w₁) x <
      (Alg).act (RealizeQiSource.eval Cmp z w₂) x := by
  obtain ⟨k, hk_ge, hkx, hxk⟩ := exists_kappa_bracket z hx
  have hk1 : codeThreshold w₁ ≤ k + 1 :=
    (le_max_left _ _).trans (hk_ge.trans (Nat.le_succ k))
  have hk2 : codeThreshold w₂ ≤ k :=
    (le_max_right _ _).trans hk_ge
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z w₁) x <
      kappa Alg z (k + 1 + codeShift w₁) := by
    rw [← eval_kappa_eventually z w₁ hk1]
    exact (Alg).act_strictMono _ hxk
  have h2 : kappa Alg z (k + 1 + codeShift w₁) ≤ kappa Alg z (k + codeShift w₂) :=
    (kappa_strictMono z).monotone (by omega)
  have h3 : kappa Alg z (k + codeShift w₂) ≤ (Alg).act (RealizeQiSource.eval Cmp z w₂) x := by
    rw [← eval_kappa_eventually z w₂ hk2]
    exact ((Alg).act_strictMono _).monotone hkx
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3

/-- For any `b : Code` and any `w₁, w₂ : Code` with `codeShift w₁ < codeShift w₂`,
`eval z w₁` is strictly below `eval z w₂` at some point of the critical orbit `kappa (eval z b) r`. -/
theorem exists_kappa_lt_of_codeShift_lt (z : Self ho) {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ < codeShift w₂) :
    ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) <
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r) := by
  obtain ⟨r, hr⟩ := orbit_cofinal (RealizeQiSource.eval Cmp z b)
    (kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)))
  exact ⟨r, act_lt_act_of_codeShift_lt z hshift hr.le⟩

/-- For any `b : Code` and any `w₁, w₂ : Code` with `codeShift w₁ ≠ codeShift w₂`,
`eval z w₁` and `eval z w₂` disagree at some point of `kappa (eval z b) r`. -/
theorem exists_kappa_ne_of_codeShift_ne (z : Self ho) {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ ≠ codeShift w₂) :
    ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r) := by
  rcases lt_or_gt_of_ne hshift with hlt | hgt
  · obtain ⟨r, hr⟩ := exists_kappa_lt_of_codeShift_lt z b hlt
    exact ⟨r, hr.ne⟩
  · obtain ⟨r, hr⟩ := exists_kappa_lt_of_codeShift_lt z b hgt
    exact ⟨r, hr.ne'⟩

end ShiftDominance

/-! ## Section 2. Right-Application `PairSep` Pullback & Shielded Equal-Critical-Point Regime -/

section RightAppPairSep

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Shielded Equal-Critical-Point Witness**:
whenever `crit b < min (crit w₁) (crit w₂)`, the right-application pair `{w₁ · b, w₂ · b}`
has both equal `codeShift` and equal critical point `crit b`. -/
theorem crit_app_right_eq_of_crit_lt (z : Self ho) (w₁ w₂ b : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z b) <
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂))) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ b)) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₂ b)) := by
  simp only [RealizeQiSource.eval, (Alg).crit_app]
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z w₁)
      ((Alg).crit (RealizeQiSource.eval Cmp z b)) =
      (Alg).crit (RealizeQiSource.eval Cmp z b) :=
    (RoadRecover.fixed_iff _ _).mpr (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : (Alg).act (RealizeQiSource.eval Cmp z w₂)
      ((Alg).crit (RealizeQiSource.eval Cmp z b)) =
      (Alg).crit (RealizeQiSource.eval Cmp z b) :=
    (RoadRecover.fixed_iff _ _).mpr (lt_of_lt_of_le hlt (min_le_right _ _))
  rw [h1, h2]

/-- **Right-Application `PairSep` Pullback**:
if `eval z w₁` and `eval z w₂` disagree at any point of the critical orbit `kappa (eval z b) r`,
then `eval z (.app w₁ b)` and `eval z (.app w₂ b)` satisfy `PairSep` (distinct critical points
when `r = 0`, or distinct values at the named critical point `γ z (index (w₁ · rightIter b r'))`
at the least `r = r' + 1`). -/
theorem pairSep_app_right_of_exists_kappa_ne (z : Self ho) (w₁ w₂ b : Code)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₂ b)) ∨
    RealizeQiSource.eval Cmp z (.app w₁ b) = RealizeQiSource.eval Cmp z (.app w₂ b) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ b)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app w₂ b)) (γ z k) := by
  let r := Nat.find hne
  have hr_ne : (Alg).act (RealizeQiSource.eval Cmp z w₁)
        (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
      (Alg).act (RealizeQiSource.eval Cmp z w₂)
        (kappa Alg (RealizeQiSource.eval Cmp z b) r) :=
    Nat.find_spec hne
  cases hr : r with
  | zero =>
    left
    rw [hr] at hr_ne
    simp only [RealizeQiSource.eval, (Alg).crit_app]
    exact hr_ne
  | succ r' =>
    right; right
    have hr'_eq : (Alg).act (RealizeQiSource.eval Cmp z w₁)
          (kappa Alg (RealizeQiSource.eval Cmp z b) r') =
        (Alg).act (RealizeQiSource.eval Cmp z w₂)
          (kappa Alg (RealizeQiSource.eval Cmp z b) r') := by
      have hmin := Nat.find_min hne (show r' < r by omega)
      exact not_not.mp hmin
    have H := levelled z
    have L := universeLaws ho
    let c : Code := .app w₁ (rightIter b r')
    have hgamma := RealizeQiUniversality.critical H z L c
    have hcrit_c : (Alg).crit (RealizeQiSource.eval Cmp z c) =
        (Alg).act (RealizeQiSource.eval Cmp z w₁)
          (kappa Alg (RealizeQiSource.eval Cmp z b) r') := by
      simp only [c, RealizeQiSource.eval, (Alg).crit_app, crit_eval_rightIter]
    refine ⟨RealizeQiComparison.index H c, ?_⟩
    rw [← hgamma, hcrit_c]
    have h1 : (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ b))
        ((Alg).act (RealizeQiSource.eval Cmp z w₁)
          (kappa Alg (RealizeQiSource.eval Cmp z b) r')) =
        (Alg).act (RealizeQiSource.eval Cmp z w₁)
          (kappa Alg (RealizeQiSource.eval Cmp z b) (r' + 1)) := by
      simp only [RealizeQiSource.eval, (Alg).act_app]
      rfl
    have h2 : (Alg).act (RealizeQiSource.eval Cmp z (.app w₂ b))
        ((Alg).act (RealizeQiSource.eval Cmp z w₁)
          (kappa Alg (RealizeQiSource.eval Cmp z b) r')) =
        (Alg).act (RealizeQiSource.eval Cmp z w₂)
          (kappa Alg (RealizeQiSource.eval Cmp z b) (r' + 1)) := by
      rw [hr'_eq]
      simp only [RealizeQiSource.eval, (Alg).act_app]
      rfl
    rw [h1, h2]
    simpa [hr] using hr_ne

/-- **Unconditional `PairSep` for Unequal-Shift Right-Application Pairs `{w₁ · b, w₂ · b}`**. -/
theorem pairSep_app_right_of_codeShift_ne (z : Self ho) {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ ≠ codeShift w₂) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₂ b)) ∨
    RealizeQiSource.eval Cmp z (.app w₁ b) = RealizeQiSource.eval Cmp z (.app w₂ b) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ b)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app w₂ b)) (γ z k) :=
  pairSep_app_right_of_exists_kappa_ne z w₁ w₂ b (exists_kappa_ne_of_codeShift_ne z b hshift)

/-- **Band-Crossing `PairSep` for Equal-Shift Right-Application Pairs**:
if some point `kappa (eval z b) r` falls in `[crit w₁, crit w₂)`, then `eval z w₁` moves it
while `eval z w₂` fixes it, discharging `PairSep` for `{w₁ · b, w₂ · b}`. -/
theorem pairSep_app_right_of_kappa_in_band (z : Self ho) (w₁ w₂ b : Code)
    (hband : ∃ r : ℕ,
      (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ kappa Alg (RealizeQiSource.eval Cmp z b) r ∧
      kappa Alg (RealizeQiSource.eval Cmp z b) r < (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₂ b)) ∨
    RealizeQiSource.eval Cmp z (.app w₁ b) = RealizeQiSource.eval Cmp z (.app w₂ b) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.app w₁ b)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app w₂ b)) (γ z k) := by
  obtain ⟨r, hge, hlt⟩ := hband
  refine pairSep_app_right_of_exists_kappa_ne z w₁ w₂ b ⟨r, ?_⟩
  have h1 : kappa Alg (RealizeQiSource.eval Cmp z b) r <
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) :=
    (crit_le_iff_lt_act _ _).mp hge
  have h2 : (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r) =
      kappa Alg (RealizeQiSource.eval Cmp z b) r :=
    (RoadRecover.fixed_iff _ _).mpr hlt
  rw [h2]
  exact h1.ne'

/-- For `crit a < crit b`, `(a ∘ b)(kappa a r) < (b ∘ a)(kappa a r)` at the last `kappa a r < crit b`. -/
theorem comp_comm_lt_at_kappa (a b : Self ho) (hab : (Alg).crit a < (Alg).crit b) :
    ∃ r : ℕ, kappa Alg a r < (Alg).crit b ∧
      (Alg).act ((Cmp).comp a b) (kappa Alg a r) <
        (Alg).act ((Cmp).comp b a) (kappa Alg a r) := by
  obtain ⟨r, _, hr_lt, hr_ge⟩ := exists_kappa_lt_crit_le_act a b hab
  refine ⟨r, hr_lt, ?_⟩
  rw [(Cmp).act_comp, (Cmp).act_comp]
  have hbfix : (Alg).act b (kappa Alg a r) = kappa Alg a r :=
    (RoadRecover.fixed_iff b _).mpr hr_lt
  rw [hbfix]
  exact (crit_le_iff_lt_act b ((Alg).act a (kappa Alg a r))).mp hr_ge

/-- **`PairSep` for Equal-Shift Commutator Right-Application Pairs `{(u ∘ v) · u, (v ∘ u) · u}`**
whenever `crit u < crit v`. -/
theorem pairSep_app_right_comm_of_crit_lt (z : Self ho) (u v : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z u) <
      (Alg).crit (RealizeQiSource.eval Cmp z v)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.app (.comp u v) u)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app (.comp v u) u)) ∨
    RealizeQiSource.eval Cmp z (.app (.comp u v) u) =
      RealizeQiSource.eval Cmp z (.app (.comp v u) u) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.app (.comp u v) u)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app (.comp v u) u)) (γ z k) := by
  obtain ⟨r, _, hr_lt⟩ := comp_comm_lt_at_kappa
    (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) hlt
  exact pairSep_app_right_of_exists_kappa_ne z (.comp u v) (.comp v u) u ⟨r, hr_lt.ne⟩

end RightAppPairSep

/-! ## Section 3. Unconditional All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- **Main Theorem 1 (Orbit-Separation Right-Application `Fin 2` Invariance)**:
for any `w₁, w₂, b : Code` whose evaluations under `z` disagree on `kappa (eval z b) r`,
`{.app w₁ b, .app w₂ b}` is unconditionally `Fin 2`-invariant across all movers and limit ranks. -/
theorem two_invariant_app_right_of_exists_kappa_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ b : Code)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) r))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ b, .app w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.app w₁ b, .app w₂ b} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' (w₁ := .app w₁ b) (w₂ := .app w₂ b) rfl
    (pairSep_app_right_of_exists_kappa_ne z w₁ w₂ b hne) P

/-- **Main Theorem 2 (Unconditional Unequal-Shift Right-Application `Fin 2` Invariance)**:
for ALL `w₁, w₂, b : Code` with `codeShift w₁ ≠ codeShift w₂`, arbitrary limit ranks `o, o'`,
arbitrary strong movers `z, z'`, and every `P : Pattern (Fin 2)` (zero critical-point or
`PairSep` hypotheses), `{.app w₁ b, .app w₂ b}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_right_of_codeShift_ne (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (b : Code) (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ b, .app w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.app w₁ b, .app w₂ b} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' (w₁ := .app w₁ b) (w₂ := .app w₂ b) rfl
    (pairSep_app_right_of_codeShift_ne z b hshift) P

/-- **Main Theorem 3 (Iterated Left-Application Prefix Lift)**:
for any prefix list `l : List Code` and any `w₁, w₂, b : Code` with `codeShift w₁ ≠ codeShift w₂`,
`{appPrefixList l (.app w₁ b), appPrefixList l (.app w₂ b)}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_appPrefixList_app_right_of_codeShift_ne (z : Self ho) (z' : Self ho')
    (l : List Code) {w₁ w₂ : Code} (b : Code) (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (.app w₁ b), appPrefixList l (.app w₂ b)} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (.app w₁ b), appPrefixList l (.app w₂ b)} : Set Code) P :=
  (recover_appPrefixList_pair_iff z z' l (.app w₁ b) (.app w₂ b)).mpr
    (fun Q => two_invariant_app_right_of_codeShift_ne z z' b hshift Q) P

private theorem codeShift_compPowCode (u : Code) :
    ∀ k : ℕ, codeShift (compPowCode u k) = (k + 1) * codeShift u
  | 0 => by simp [compPowCode]
  | k + 1 => by
    simp only [compPowCode, codeShift, codeShift_compPowCode u k]
    ring

/-- **Corollary 1 (Zero-Hypothesis Composition-Power Right-Application Family)**:
for ALL `u, b : Code` and ALL `m, k : ℕ`, `{(compPowCode u m) · b, (compPowCode u k) · b}`
is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_right_compPow (z : Self ho) (z' : Self ho')
    (u b : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (compPowCode u m) b, .app (compPowCode u k) b} : Set Code) P ↔
    Observes Cmp' z' ({.app (compPowCode u m) b, .app (compPowCode u k) b} : Set Code) P := by
  by_cases hmk : m = k
  · subst hmk
    have hset : ({.app (compPowCode u m) b, .app (compPowCode u m) b} : Set Code) =
        ({.app (compPowCode u m) b} : Set Code) := by simp
    rw [hset]
    exact two_invariant_singleton z z' (.app (compPowCode u m) b) P
  · refine two_invariant_app_right_of_codeShift_ne z z' b ?_ P
    rw [codeShift_compPowCode, codeShift_compPowCode]
    have hpos : 0 < codeShift u := Nat.lt_of_lt_of_le Nat.zero_lt_one (codeShift_pos u)
    intro heq
    exact hmk (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hpos heq))

/-- **Corollary 2 (Zero-Hypothesis `{(u ∘ v) · b, u · b}` Family)**. -/
theorem two_invariant_app_right_comp_left (z : Self ho) (z' : Self ho')
    (u v b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.comp u v) b, .app u b} : Set Code) P ↔
    Observes Cmp' z' ({.app (.comp u v) b, .app u b} : Set Code) P := by
  refine two_invariant_app_right_of_codeShift_ne z z' b ?_ P
  have hv := codeShift_pos v
  simp only [codeShift]
  omega

/-- **Corollary 3 (Zero-Hypothesis `{(u ∘ v) · b, v · b}` Family)**. -/
theorem two_invariant_app_right_comp_right (z : Self ho) (z' : Self ho')
    (u v b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.comp u v) b, .app v b} : Set Code) P ↔
    Observes Cmp' z' ({.app (.comp u v) b, .app v b} : Set Code) P := by
  refine two_invariant_app_right_of_codeShift_ne z z' b ?_ P
  have hu := codeShift_pos u
  simp only [codeShift]
  omega

/-- **Corollary 4 (Zero-Hypothesis `{(u · v) · b, (u ∘ v) · b}` Family)**. -/
theorem two_invariant_app_right_app_vs_comp (z : Self ho) (z' : Self ho')
    (u v b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.app u v) b, .app (.comp u v) b} : Set Code) P ↔
    Observes Cmp' z' ({.app (.app u v) b, .app (.comp u v) b} : Set Code) P := by
  refine two_invariant_app_right_of_codeShift_ne z z' b ?_ P
  have hu := codeShift_pos u
  simp only [codeShift]
  omega

/-- **Corollary 5 (Equal-Shift Band-Crossing Right-Application Invariance)**. -/
theorem two_invariant_app_right_of_kappa_in_band (z : Self ho) (z' : Self ho')
    (w₁ w₂ b : Code)
    (hband : ∃ r : ℕ,
      (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ kappa Alg (RealizeQiSource.eval Cmp z b) r ∧
      kappa Alg (RealizeQiSource.eval Cmp z b) r < (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ b, .app w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.app w₁ b, .app w₂ b} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' (w₁ := .app w₁ b) (w₂ := .app w₂ b) rfl
    (pairSep_app_right_of_kappa_in_band z w₁ w₂ b hband) P

/-- **Corollary 6 (Equal-Shift Commutator Right-Application Invariance `{(u ∘ v) · u, (v ∘ u) · u}`)**:
whenever `crit u < crit v` (note that when `u(crit u) < crit v`, these two words also share the
same critical point `u(crit u)` as well as the same shift). -/
theorem two_invariant_app_right_comm_of_crit_lt (z : Self ho) (z' : Self ho')
    (u v : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z u) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.comp u v) u, .app (.comp v u) u} : Set Code) P ↔
    Observes Cmp' z' ({.app (.comp u v) u, .app (.comp v u) u} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' (w₁ := .app (.comp u v) u) (w₂ := .app (.comp v u) u) rfl
    (pairSep_app_right_comm_of_crit_lt z u v hlt) P

/-- **Corollary 7 (Zero-Hypothesis Commutator Right-Application Family with `rightIter`)**:
for ALL `u : Code` and ALL `1 ≤ r`, `{(u ∘ rightIter u r) · u, (rightIter u r ∘ u) · u}`
is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_right_comm_rightIter (z : Self ho) (z' : Self ho')
    (u : Code) {r : ℕ} (hr : 1 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (.comp u (rightIter u r)) u, .app (.comp (rightIter u r) u) u} : Set Code) P ↔
    Observes Cmp' z' ({.app (.comp u (rightIter u r)) u, .app (.comp (rightIter u r) u) u} : Set Code) P := by
  refine two_invariant_app_right_comm_of_crit_lt z z' u (rightIter u r) ?_ P
  rw [crit_eval_rightIter]
  exact (kappa_strictMono (RealizeQiSource.eval Cmp z u)) (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)

end Fin2Invariance

#print axioms exists_kappa_bracket
#print axioms act_lt_act_of_codeShift_lt
#print axioms exists_kappa_lt_of_codeShift_lt
#print axioms exists_kappa_ne_of_codeShift_ne
#print axioms crit_app_right_eq_of_crit_lt
#print axioms pairSep_app_right_of_exists_kappa_ne
#print axioms pairSep_app_right_of_codeShift_ne
#print axioms pairSep_app_right_of_kappa_in_band
#print axioms comp_comm_lt_at_kappa
#print axioms pairSep_app_right_comm_of_crit_lt
#print axioms two_invariant_app_right_of_exists_kappa_ne
#print axioms two_invariant_app_right_of_codeShift_ne
#print axioms two_invariant_appPrefixList_app_right_of_codeShift_ne
#print axioms two_invariant_app_right_compPow
#print axioms two_invariant_app_right_comp_left
#print axioms two_invariant_app_right_comp_right
#print axioms two_invariant_app_right_app_vs_comp
#print axioms two_invariant_app_right_of_kappa_in_band
#print axioms two_invariant_app_right_comm_of_crit_lt
#print axioms two_invariant_app_right_comm_rightIter

end LogicUnity.CrossRepo.GeminiRecoverRightAppSep
