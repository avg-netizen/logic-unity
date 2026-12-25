import LogicUnity.CrossRepo.GeminiRecoverCompCoinc

/-!
# RECOVER: Universal Asymptotic Kappa-Shift Law, Equal-Shift Coincidence, and Unconditional `{v, u · v}` `Fin 2` Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with general, stage-independent (`∀ n`) laws covering left-nested
applications such as `(w · w) · w` and all left-power numerals `leftPow w m`:

1. **Universal Asymptotic Kappa-Shift Law (`eval_kappa_eventually_algebra`, `eval_kappa_eventually`)**:
   Define `codeShift : Code → ℕ` and `codeThreshold : Code → ℕ` by structural recursion:
   - `codeShift .gen = 1`, `codeShift (.app _ b) = codeShift b`,
     `codeShift (.comp a b) = codeShift a + codeShift b`;
   - `codeThreshold .gen = 0`,
     `codeThreshold (.comp a b) = max (codeThreshold a) (codeThreshold b)`,
     `codeThreshold (.app a b) = max (codeThreshold a) (codeThreshold b) + codeShift a`.
   Then in **every** `EmbeddingAlgebra` equipped with `ComposeLaws` (and in particular for
   every limit ordinal `o` and strong mover `z : Self ho`), for every `u : Code` and every
   `k ≥ codeThreshold u`:
   `act (eval z u) (kappa z k) = kappa z (k + codeShift u)`.
2. **Universal Equal-Shift Coincidence Law (`coinc_of_codeShift_eq`, `coinc_of_isAppOnly`)**:
   For every strong mover `z : Self ho` and every `w₁, w₂ : Code` with `codeShift w₁ = codeShift w₂`
   (in particular, every two `.app`-only codes), `eval z w₁` and `eval z w₂` agree at some
   point of `[max (crit w₁) (crit w₂), o)` (at one point, not on the whole interval; header corrected when filed,
   N:integrate-gemini-10).
3. **Unconditional All-`n` `Fin 2` Pattern Invariance**:
   - `two_invariant_of_codeShift_eq`: for any `w₁, w₂ : Code` with `codeShift w₁ = codeShift w₂`
     satisfying `PairSep z w₁ w₂` (automatically discharged when `crit w₁ ≠ crit w₂`,
     `two_invariant_of_codeShift_eq_crit_ne`).
   - `two_invariant_pair_app_right`: for **all** `u, v : Code` with **zero hypotheses**,
     `Observes Cmp z {v, .app u v} P ↔ Observes Cmp' z' {v, .app u v} P`.
   - `two_invariant_pair_leftCube`: `{w, .app (.app w w) w}` for all `w : Code`, zero hypotheses.
   - `two_invariant_pair_leftPow`: `{w, leftPow w m}` for all `w : Code` and `m : ℕ`, zero hypotheses.
   - `two_invariant_pair_app_left_of_codeShift_eq`: `{u, .app u v}` for all `u, v : Code` with
     `codeShift u = codeShift v` (in particular all `.app`-only `u, v`), zero `PairSep` hypothesis.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open scoped Classical

universe u v

/-! ## Section 1. Syntactic Shift, Threshold, App-Only Codes, and Left Powers -/

/-- Asymptotic kappa-orbit shift of a `Code` word:
    `.gen` shifts by `1`, `.comp` adds shifts, and `.app a b` inherits the shift of `b`. -/
def codeShift : Code → ℕ
  | .gen => 1
  | .app _ b => codeShift b
  | .comp a b => codeShift a + codeShift b

/-- Explicit kappa-orbit stabilization threshold for a `Code` word. -/
def codeThreshold : Code → ℕ
  | .gen => 0
  | .app a b => max (codeThreshold a) (codeThreshold b) + codeShift a
  | .comp a b => max (codeThreshold a) (codeThreshold b)

/-- Predicate that a `Code` word is built from `.gen` and `.app` alone (no `.comp`). -/
def IsAppOnly : Code → Prop
  | .gen => True
  | .app a b => IsAppOnly a ∧ IsAppOnly b
  | .comp _ _ => False

/-- Left-nested self-application powers of a `Code` word:
    `leftPow w 0 = w`, `leftPow w (m + 1) = (leftPow w m) · w`. -/
def leftPow (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .app (leftPow w m) w

/-- Right-nested self-application iterates of a `Code` word:
    `rightIter w 0 = w`, `rightIter w (m + 1) = w · (rightIter w m)`. -/
def rightIter (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .app w (rightIter w m)

theorem codeShift_pos : ∀ c : Code, 1 ≤ codeShift c
  | .gen => le_rfl
  | .app _ b => codeShift_pos b
  | .comp a b => by
    have ha := codeShift_pos a
    have hb := codeShift_pos b
    simp only [codeShift]
    omega

theorem codeShift_eq_one_of_isAppOnly : ∀ {c : Code}, IsAppOnly c → codeShift c = 1
  | .gen, _ => rfl
  | .app _ b, ⟨_, hb⟩ => codeShift_eq_one_of_isAppOnly (c := b) hb
  | .comp _ _, h => False.elim h

theorem codeShift_leftPow (w : Code) : ∀ m : ℕ, codeShift (leftPow w m) = codeShift w
  | 0 => rfl
  | _ + 1 => rfl

theorem codeShift_rightIter (w : Code) : ∀ m : ℕ, codeShift (rightIter w m) = codeShift w
  | 0 => rfl
  | m + 1 => codeShift_rightIter w m

theorem isAppOnly_leftPow {w : Code} (hw : IsAppOnly w) : ∀ m : ℕ, IsAppOnly (leftPow w m)
  | 0 => hw
  | m + 1 => ⟨isAppOnly_leftPow hw m, hw⟩

/-! ## Section 2. Universal Asymptotic Kappa-Shift Law in Any `EmbeddingAlgebra` -/

section AlgebraKappaShift

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E) (j : E.A)

/-- **Universal Asymptotic Kappa-Shift Law (Algebraic Form)**:
    in any `EmbeddingAlgebra` with `ComposeLaws`, every `Code` word `c` acts as a pure
    translation by `codeShift c` on the `kappa`-orbit of `j` from `codeThreshold c` onward. -/
theorem eval_kappa_eventually_algebra (c : Code) :
    ∀ k : ℕ, codeThreshold c ≤ k →
      E.act (RealizeQiSource.eval C j c) (kappa E j k) = kappa E j (k + codeShift c) := by
  induction c with
  | gen =>
    intro k _
    rfl
  | comp a b iha ihb =>
    intro k hk
    have hka : codeThreshold a ≤ k := le_trans (le_max_left _ _) hk
    have hkb : codeThreshold b ≤ k := le_trans (le_max_right _ _) hk
    simp only [RealizeQiSource.eval, C.act_comp, codeShift]
    rw [ihb k hkb, iha (k + codeShift b) (le_trans hka (Nat.le_add_right k (codeShift b)))]
    congr 1
    omega
  | app a b iha ihb =>
    intro k hk
    simp only [codeThreshold] at hk
    let m := k - codeShift a
    have hma : codeThreshold a ≤ m := by omega
    have hmb : codeThreshold b ≤ m := by omega
    have hmk : m + codeShift a = k := by omega
    have ha_m : E.act (RealizeQiSource.eval C j a) (kappa E j m) = kappa E j k := by
      rw [iha m hma, hmk]
    simp only [RealizeQiSource.eval, codeShift]
    rw [← ha_m, E.act_app, ihb m hmb,
      iha (m + codeShift b) (le_trans hma (Nat.le_add_right m (codeShift b)))]
    congr 1
    omega

/-- Evaluation of `rightIter w m` has critical point `kappa E (eval C j w) m`. -/
theorem crit_eval_rightIter (w : Code) :
    ∀ m : ℕ, E.crit (RealizeQiSource.eval C j (rightIter w m)) =
      kappa E (RealizeQiSource.eval C j w) m
  | 0 => rfl
  | m + 1 => by
    simp only [rightIter, RealizeQiSource.eval, E.crit_app]
    rw [crit_eval_rightIter w m]
    rfl

end AlgebraKappaShift

/-! ## Section 3. Universal Coincidence and Separation Laws on Strong Movers -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Asymptotic Kappa-Shift Law for Strong Movers**. -/
theorem eval_kappa_eventually (z : Self ho) (c : Code) {k : ℕ} (hk : codeThreshold c ≤ k) :
    (Alg).act (RealizeQiSource.eval Cmp z c) (kappa Alg z k) =
      kappa Alg z (k + codeShift c) :=
  eval_kappa_eventually_algebra Cmp z c k hk

/-- **Universal Equal-Shift Coincidence Law**:
    any two `Code` words with the same `codeShift` coincide on `[max (crit w₁) (crit w₂), o)`
    in every strong mover `z : Self ho` (witnessed on the `kappa`-orbit of `z`). -/
theorem coinc_of_codeShift_eq (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ = codeShift w₂) :
    ∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
        (Alg).act (RealizeQiSource.eval Cmp z w₂) x := by
  obtain ⟨k₀, hk₀⟩ := orbit_cofinal z
    (max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
         ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
  let k := max k₀ (max (codeThreshold w₁) (codeThreshold w₂))
  have hk0_le : k₀ ≤ k := le_max_left _ _
  have hk1 : codeThreshold w₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2 : codeThreshold w₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨kappa Alg z k, ?_, ?_⟩
  · exact le_trans hk₀.le ((kappa_strictMono z).monotone hk0_le)
  · rw [eval_kappa_eventually z w₁ hk1, eval_kappa_eventually z w₂ hk2, hshift]

/-- **Universal `.app`-Only Coincidence Law**:
    any two `.app`-only `Code` words coincide above `max (crit w₁) (crit w₂)` in every mover. -/
theorem coinc_of_isAppOnly (z : Self ho) {w₁ w₂ : Code}
    (h₁ : IsAppOnly w₁) (h₂ : IsAppOnly w₂) :
    ∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
        (Alg).act (RealizeQiSource.eval Cmp z w₂) x :=
  coinc_of_codeShift_eq z
    ((codeShift_eq_one_of_isAppOnly h₁).trans (codeShift_eq_one_of_isAppOnly h₂).symm)

/-- For any two strong movers `a, b : Self ho`, `crit (a · b) ≠ crit a`. -/
theorem crit_app_ne_left (a b : Self ho) :
    (Alg).crit ((Alg).app a b) ≠ (Alg).crit a := by
  rw [(Alg).crit_app]
  rcases lt_or_ge ((Alg).crit b) ((Alg).crit a) with hlt | hle
  · rw [(RoadRecover.fixed_iff a _).mpr hlt]
    exact hlt.ne
  · exact (lt_of_le_of_lt hle (act_gt_self_of_crit_le a hle)).ne'

/-- For any `z : Self ho` and any `u, v : Code`, `v` and `.app u v` are always separated
    either by their critical points or on a named critical-orbit point `γ z k`. -/
theorem pairSep_app_right (z : Self ho) (u v : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z v) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app u v)) ∨
    RealizeQiSource.eval Cmp z v = RealizeQiSource.eval Cmp z (.app u v) ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z v) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.app u v)) (γ z k) := by
  let a := RealizeQiSource.eval Cmp z u
  let b := RealizeQiSource.eval Cmp z v
  rcases le_or_gt ((Alg).crit a) ((Alg).crit b) with hle | hlt
  · left
    change (Alg).crit b ≠ (Alg).crit ((Alg).app a b)
    rw [(Alg).crit_app]
    exact (act_gt_self_of_crit_le a hle).ne
  · right; right
    obtain ⟨r, _, hr_lt, hr_ge⟩ := exists_kappa_lt_crit_le_act b a hlt
    have H := levelled z
    have L := universeLaws ho
    have hcrit_r : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter v r)) = kappa Alg b r :=
      crit_eval_rightIter Cmp z v r
    have hgamma := RealizeQiUniversality.critical H z L (rightIter v r)
    refine ⟨RealizeQiComparison.index H (rightIter v r), ?_⟩
    rw [← hgamma, hcrit_r]
    change (Alg).act b (kappa Alg b r) ≠ (Alg).act ((Alg).app a b) (kappa Alg b r)
    have ha_fix : (Alg).act a (kappa Alg b r) = kappa Alg b r :=
      (RoadRecover.fixed_iff a _).mpr hr_lt
    have happ : (Alg).act ((Alg).app a b) (kappa Alg b r) =
        (Alg).act a ((Alg).act b (kappa Alg b r)) := by
      conv_lhs => rw [← ha_fix]
      exact (Alg).act_app a b (kappa Alg b r)
    rw [happ]
    exact (act_gt_self_of_crit_le a hr_ge).ne

end MoverLaws

/-! ## Section 4. Unconditional All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Main Theorem 1 (Equal-Shift All-`n` `Fin 2` Invariance under `PairSep`)**:
    any two `Code` words with equal `codeShift` satisfying `hsep` are unconditionally
    `Fin 2`-invariant across arbitrary limit ranks and unrelated strong movers. -/
theorem two_invariant_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (hshift : codeShift w₁ = codeShift w₂)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P :=
  (two_invariant_pair_iff_coinc z z' w₁ w₂ hsep).mpr
    (iff_of_true (coinc_of_codeShift_eq z hshift) (coinc_of_codeShift_eq z' hshift)) P

/-- **Corollary 1a**: any two equal-shift `Code` words with distinct critical points
    are unconditionally `Fin 2`-invariant across all movers and limit ranks. -/
theorem two_invariant_of_codeShift_eq_crit_ne (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (hshift : codeShift w₁ = codeShift w₂)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' hshift (Or.inl hne) P

/-- **Corollary 1b**: any two `.app`-only `Code` words with distinct critical points
    are unconditionally `Fin 2`-invariant across all movers and limit ranks. -/
theorem two_invariant_appOnly_of_crit_ne (z : Self ho) (z' : Self ho')
    {w₁ w₂ : Code} (h₁ : IsAppOnly w₁) (h₂ : IsAppOnly w₂)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P :=
  two_invariant_of_codeShift_eq_crit_ne z z'
    ((codeShift_eq_one_of_isAppOnly h₁).trans (codeShift_eq_one_of_isAppOnly h₂).symm) hne P

/-- **Main Theorem 2 (Unconditional Right-Application Pair `{v, .app u v}` `Fin 2` Invariance)**:
    for **all** `u, v : Code`, arbitrary limit ranks `o, o'`, arbitrary strong movers `z, z'`,
    and every `P : Pattern (Fin 2)`, with **zero hypotheses**,
    `Observes Cmp z {v, .app u v} P ↔ Observes Cmp' z' {v, .app u v} P`. -/
theorem two_invariant_pair_app_right (z : Self ho) (z' : Self ho') (u v : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({v, .app u v} : Set Code) P ↔
    Observes Cmp' z' ({v, .app u v} : Set Code) P :=
  two_invariant_of_codeShift_eq z z' (w₁ := v) (w₂ := .app u v) rfl
    (pairSep_app_right z u v) P

/-- **Corollary 2a (Left-Nested Cube `{w, (w · w) · w}`)**:
    unconditional all-`n` `Fin 2` invariance for `{w, (w · w) · w}`, for every `w : Code`. -/
theorem two_invariant_pair_leftCube (z : Self ho) (z' : Self ho') (w : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, .app (.app w w) w} : Set Code) P ↔
    Observes Cmp' z' ({w, .app (.app w w) w} : Set Code) P :=
  two_invariant_pair_app_right z z' (.app w w) w P

/-- **Corollary 2b (All Left-Power Numerals `{w, leftPow w m}`)**:
    unconditional all-`n` `Fin 2` invariance for `{w, leftPow w m}`, for every `w : Code`
    and every `m : ℕ` (zero hypotheses). -/
theorem two_invariant_pair_leftPow (z : Self ho) (z' : Self ho') (w : Code) (m : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, leftPow w m} : Set Code) P ↔
    Observes Cmp' z' ({w, leftPow w m} : Set Code) P := by
  cases m with
  | zero =>
    have hset : ({w, leftPow w 0} : Set Code) = ({w} : Set Code) := by simp [leftPow]
    rw [hset]
    exact two_invariant_singleton z z' w P
  | succ n =>
    exact two_invariant_pair_app_right z z' (leftPow w n) w P

/-- **Main Theorem 3 (Unconditional Left-Application Pair `{u, .app u v}` for Equal Shift)**:
    for all `u, v : Code` with `codeShift u = codeShift v`, `{u, .app u v}` is unconditionally
    `Fin 2`-invariant across arbitrary limit ranks and strong movers (zero `PairSep` hypothesis). -/
theorem two_invariant_pair_app_left_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {u v : Code} (hshift : codeShift u = codeShift v)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({u, .app u v} : Set Code) P ↔
    Observes Cmp' z' ({u, .app u v} : Set Code) P :=
  two_invariant_of_codeShift_eq_crit_ne z z' (w₁ := u) (w₂ := .app u v) hshift
    (crit_app_ne_left (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v)).symm P

/-- **Corollary 3a (All `.app`-Only Left-Application Pairs `{u, .app u v}`)**:
    for all `.app`-only `u, v : Code`, `{u, .app u v}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_pair_app_left_appOnly (z : Self ho) (z' : Self ho')
    {u v : Code} (hu : IsAppOnly u) (hv : IsAppOnly v)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({u, .app u v} : Set Code) P ↔
    Observes Cmp' z' ({u, .app u v} : Set Code) P :=
  two_invariant_pair_app_left_of_codeShift_eq z z'
    ((codeShift_eq_one_of_isAppOnly hu).trans (codeShift_eq_one_of_isAppOnly hv).symm) P

end Fin2Invariance

#print axioms eval_kappa_eventually_algebra
#print axioms eval_kappa_eventually
#print axioms coinc_of_codeShift_eq
#print axioms coinc_of_isAppOnly
#print axioms crit_app_ne_left
#print axioms pairSep_app_right
#print axioms two_invariant_of_codeShift_eq
#print axioms two_invariant_of_codeShift_eq_crit_ne
#print axioms two_invariant_appOnly_of_crit_ne
#print axioms two_invariant_pair_app_right
#print axioms two_invariant_pair_leftCube
#print axioms two_invariant_pair_leftPow
#print axioms two_invariant_pair_app_left_of_codeShift_eq
#print axioms two_invariant_pair_app_left_appOnly

end LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
