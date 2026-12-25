import LogicUnity.CrossRepo.GeminiRecoverCompCoinc

/-!
# RECOVER: Asymptotic Dominance, Automatic Separation, Bounded Coincidence, and Unconditional All-`n` `Fin 2` Invariance for Unequal-Shift Code Pairs

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with general, stage-independent (`∀ n`) laws for **unequal-shift** pairs
`{w₁, w₂}` (`codeShift w₁ ≠ codeShift w₂`), complementary to the equal-shift coincidence laws:

1. **Universal Asymptotic Dominance Law (`act_lt_of_codeShift_lt_base`, `act_lt_of_codeShift_lt`)**:
   For any strong mover `z : Self ho`, any base code `w : Code`, and any `c₁, c₂ : Code` with
   `codeShift c₁ < codeShift c₂`, every ordinal `x ≥ kappa Alg (eval z w) (max (codeThreshold c₁) (codeThreshold c₂))`
   satisfies `(Alg).act (eval z (substCode w c₁)) x < (Alg).act (eval z (substCode w c₂)) x`.
2. **Automatic Named Separation (`pairSep_of_codeShift_ne_base`, `pairSep_of_codeShift_ne`)**:
   Every unequal-shift pair disagrees on the named critical point `kappa Alg (eval z w) T`
   (`T = max (codeThreshold c₁) (codeThreshold c₂)`), discharging `PairSep` unconditionally.
3. **Bounded Coincidence Reduction (`two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base`)**:
   For arbitrary limit ranks `o, o'`, arbitrary strong movers `z : Self ho`, `z' : Self ho'`,
   and any unequal-shift pair `{substCode w c₁, substCode w c₂}`, full `Fin 2` pattern invariance
   holds (with zero `PairSep` hypothesis) if and only if `z` and `z'` agree on coincidence strictly
   below `kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂))`.
4. **Sharpness (`coinc_at_crit_gen_comp_selfApp`)**:
   `w₁ = .gen` (`shift = 1, threshold = 0`) and `w₂ = .comp .gen (.app .gen .gen)`
   (`shift = 2, threshold = 1`) coincide at `crit z < kappa z 1` and strictly separate from
   `kappa z 1` onward in every mover.
5. **Unconditional All-`n` `Fin 2` Invariance Families**:
   - `two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base`: whenever
     `kappa Alg (eval z w) T ≤ max (crit₁) (crit₂)`, no coincidence exists and `Fin 2`
     invariance holds unconditionally.
   - `two_invariant_of_threshold_le_rightIter_compPow`: `{substCode w c, compPow (rightIter w k) r}`
     for all `w, c : Code` and `k, r : ℕ` with `codeThreshold c ≤ k` and `codeShift c ≠ r + 1`.
   - `two_invariant_leftPow_vs_rightIter_compPow`: `{leftPow w m, compPow (rightIter w k) r}`
     for all `w : Code` and `m ≤ k`, `1 ≤ r`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open scoped Classical

universe u v

/-! ## Section 1. Syntactic Shift, Threshold, Substitution, and Iterated Powers -/

/-- Asymptotic kappa-orbit shift of a `Code` word. -/
def codeShift : Code → ℕ
  | .gen => 1
  | .app _ b => codeShift b
  | .comp a b => codeShift a + codeShift b

/-- Explicit kappa-orbit stabilization threshold for a `Code` word. -/
def codeThreshold : Code → ℕ
  | .gen => 0
  | .app a b => max (codeThreshold a) (codeThreshold b) + codeShift a
  | .comp a b => max (codeThreshold a) (codeThreshold b)

/-- Substitute a base code `w` for `.gen` throughout a `Code` word. -/
def substCode (w : Code) : Code → Code
  | .gen => w
  | .app a b => .app (substCode w a) (substCode w b)
  | .comp a b => .comp (substCode w a) (substCode w b)

/-- Right-nested self-application iterates: `rightIter w 0 = w`,
    `rightIter w (m + 1) = w · (rightIter w m)`. -/
def rightIter (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .app w (rightIter w m)

/-- Left-nested self-application powers: `leftPow w 0 = w`,
    `leftPow w (m + 1) = (leftPow w m) · w`. -/
def leftPow (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .app (leftPow w m) w

/-- `(r + 1)`-fold composition power: `compPow w 0 = w`,
    `compPow w (r + 1) = w ∘ (compPow w r)`. -/
def compPow (w : Code) : ℕ → Code
  | 0 => w
  | r + 1 => .comp w (compPow w r)

theorem substCode_gen : ∀ c : Code, substCode .gen c = c
  | .gen => rfl
  | .app a b => by simp only [substCode, substCode_gen a, substCode_gen b]
  | .comp a b => by simp only [substCode, substCode_gen a, substCode_gen b]

theorem substCode_rightIter (w : Code) :
    ∀ m : ℕ, substCode w (rightIter .gen m) = rightIter w m
  | 0 => rfl
  | m + 1 => by simp only [rightIter, substCode, substCode_rightIter w m]

theorem substCode_leftPow (w : Code) :
    ∀ m : ℕ, substCode w (leftPow .gen m) = leftPow w m
  | 0 => rfl
  | m + 1 => by simp only [leftPow, substCode, substCode_leftPow w m]

theorem substCode_compPow (w c : Code) :
    ∀ r : ℕ, substCode w (compPow c r) = compPow (substCode w c) r
  | 0 => rfl
  | r + 1 => by simp only [compPow, substCode, substCode_compPow w c r]

theorem codeShift_pos : ∀ c : Code, 1 ≤ codeShift c
  | .gen => le_rfl
  | .app _ b => codeShift_pos b
  | .comp a b => by
    have ha := codeShift_pos a
    have hb := codeShift_pos b
    simp only [codeShift]
    omega

theorem codeShift_rightIter (w : Code) : ∀ m : ℕ, codeShift (rightIter w m) = codeShift w
  | 0 => rfl
  | m + 1 => codeShift_rightIter w m

theorem codeShift_leftPow (w : Code) : ∀ m : ℕ, codeShift (leftPow w m) = codeShift w
  | 0 => rfl
  | _ + 1 => rfl

theorem codeShift_compPow (w : Code) : ∀ r : ℕ, codeShift (compPow w r) = (r + 1) * codeShift w
  | 0 => by simp [compPow]
  | r + 1 => by
    simp only [compPow, codeShift, codeShift_compPow w r]
    ring

theorem codeThreshold_rightIter_gen : ∀ m : ℕ, codeThreshold (rightIter .gen m) = m
  | 0 => rfl
  | m + 1 => by
    simp only [rightIter, codeThreshold, codeShift, codeThreshold_rightIter_gen m]
    omega

theorem codeThreshold_leftPow_gen : ∀ m : ℕ, codeThreshold (leftPow .gen m) = m
  | 0 => rfl
  | m + 1 => by
    simp only [leftPow, codeThreshold, codeShift, codeThreshold_leftPow_gen m,
      codeShift_leftPow .gen m]
    omega

theorem codeThreshold_compPow (w : Code) : ∀ r : ℕ, codeThreshold (compPow w r) = codeThreshold w
  | 0 => rfl
  | r + 1 => by
    simp only [compPow, codeThreshold, codeThreshold_compPow w r, max_self]

/-! ## Section 2. Algebraic Evaluation, Kappa-Shift, and Critical-Point Laws -/

section AlgebraLaws

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E) (j : E.A)

theorem eval_substCode (w : Code) :
    ∀ c : Code, RealizeQiSource.eval C j (substCode w c) =
      RealizeQiSource.eval C (RealizeQiSource.eval C j w) c
  | .gen => rfl
  | .app a b => by
    simp only [substCode, RealizeQiSource.eval, eval_substCode w a, eval_substCode w b]
  | .comp a b => by
    simp only [substCode, RealizeQiSource.eval, eval_substCode w a, eval_substCode w b]

/-- **Asymptotic Kappa-Shift Law (Algebraic Form)**:
    for every `c : Code` and every `k ≥ codeThreshold c`,
    `E.act (eval C j c) (kappa E j k) = kappa E j (k + codeShift c)`. -/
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

theorem crit_eval_rightIter (w : Code) :
    ∀ m : ℕ, E.crit (RealizeQiSource.eval C j (rightIter w m)) =
      kappa E (RealizeQiSource.eval C j w) m
  | 0 => rfl
  | m + 1 => by
    simp only [rightIter, RealizeQiSource.eval, E.crit_app]
    rw [crit_eval_rightIter w m]
    rfl

theorem crit_eval_compPow (w : Code) :
    ∀ r : ℕ, E.crit (RealizeQiSource.eval C j (compPow w r)) =
      E.crit (RealizeQiSource.eval C j w)
  | 0 => rfl
  | r + 1 => by
    simp only [compPow, RealizeQiSource.eval, C.crit_comp, crit_eval_compPow w r, min_self]

end AlgebraLaws

/-! ## Section 3. Asymptotic Dominance, Automatic Separation, and Bounded Coincidence -/

section MoverDominance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Universal Asymptotic Dominance Law (Relative to Base Code `w`)**:
    if `codeShift c₁ < codeShift c₂`, then for every ordinal `x` at or above
    `kappa Alg (eval z w) (max (codeThreshold c₁) (codeThreshold c₂))`,
    `eval z (substCode w c₁)` is strictly below `eval z (substCode w c₂)` at `x`. -/
theorem act_lt_of_codeShift_lt_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂) {x : Set.Iio o}
    (hx : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂)) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x <
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x := by
  let j := RealizeQiSource.eval Cmp z w
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  have hex : ∃ n : ℕ, x < kappa Alg j n := orbit_cofinal j x
  let n₀ := Nat.find hex
  have hn₀_spec : x < kappa Alg j n₀ := Nat.find_spec hex
  have hT_lt_n₀ : T < n₀ :=
    (kappa_strictMono j).lt_iff_lt.mp (lt_of_le_of_lt hx hn₀_spec)
  let k := n₀ - 1
  have hk_succ : k + 1 = n₀ := by omega
  have hT_le_k : T ≤ k := by omega
  have hk_le_x : kappa Alg j k ≤ x :=
    not_lt.mp (Nat.find_min hex (show k < n₀ by omega))
  have hx_lt_k1 : x < kappa Alg j (k + 1) := by rwa [hk_succ]
  have h1_le : codeThreshold c₁ ≤ k + 1 :=
    le_trans (le_max_left _ _) (le_trans hT_le_k (Nat.le_succ k))
  have h2_le : codeThreshold c₂ ≤ k := le_trans (le_max_right _ _) hT_le_k
  rw [eval_substCode Cmp z w c₁, eval_substCode Cmp z w c₂]
  have hlt1 : (Alg).act (RealizeQiSource.eval Cmp j c₁) x <
      (Alg).act (RealizeQiSource.eval Cmp j c₁) (kappa Alg j (k + 1)) :=
    (Alg).act_strictMono _ hx_lt_k1
  rw [eval_kappa_eventually_algebra Cmp j c₁ (k + 1) h1_le] at hlt1
  have hle_mid : kappa Alg j (k + 1 + codeShift c₁) ≤ kappa Alg j (k + codeShift c₂) :=
    (kappa_strictMono j).monotone (by omega)
  have hle2 : (Alg).act (RealizeQiSource.eval Cmp j c₂) (kappa Alg j k) ≤
      (Alg).act (RealizeQiSource.eval Cmp j c₂) x :=
    ((Alg).act_strictMono _).monotone hk_le_x
  rw [eval_kappa_eventually_algebra Cmp j c₂ k h2_le] at hle2
  exact lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle_mid) hle2

/-- **Universal Asymptotic Dominance Law (for `.gen`)**. -/
theorem act_lt_of_codeShift_lt (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ < codeShift w₂) {x : Set.Iio o}
    (hx : kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z w₁) x <
      (Alg).act (RealizeQiSource.eval Cmp z w₂) x := by
  have h := act_lt_of_codeShift_lt_base z .gen hshift hx
  rwa [substCode_gen w₁, substCode_gen w₂] at h

/-- **Automatic Named Separation for Unequal-Shift Pairs**:
    any two codes with unequal `codeShift` disagree on the named critical point
    `kappa Alg (eval z w) (max (codeThreshold c₁) (codeThreshold c₂))`, which is a `γ`-point. -/
theorem pairSep_of_codeShift_ne_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂) :
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) (γ z k) := by
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  have H := levelled z
  have L := universeLaws ho
  have hcrit_T : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter w T)) =
      kappa Alg (RealizeQiSource.eval Cmp z w) T :=
    crit_eval_rightIter Cmp z w T
  have hgamma := RealizeQiUniversality.critical H z L (rightIter w T)
  refine ⟨RealizeQiComparison.index H (rightIter w T), ?_⟩
  rw [← hgamma, hcrit_T, eval_substCode Cmp z w c₁, eval_substCode Cmp z w c₂,
      eval_kappa_eventually_algebra Cmp (RealizeQiSource.eval Cmp z w) c₁ T (le_max_left _ _),
      eval_kappa_eventually_algebra Cmp (RealizeQiSource.eval Cmp z w) c₂ T (le_max_right _ _)]
  intro heq
  have hidx := (kappa_strictMono (RealizeQiSource.eval Cmp z w)).injective heq
  omega

/-- **Automatic Named Separation for Unequal-Shift Pairs (for `.gen`)**. -/
theorem pairSep_of_codeShift_ne (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ ≠ codeShift w₂) :
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) := by
  have h := pairSep_of_codeShift_ne_base z .gen hshift
  rwa [substCode_gen w₁, substCode_gen w₂] at h

/-- **Bounded Coincidence Characterization for Unequal-Shift Pairs**:
    any coincidence of `substCode w c₁` and `substCode w c₂` with `codeShift c₁ ≠ codeShift c₂`
    must occur strictly below `kappa Alg (eval z w) (max (codeThreshold c₁) (codeThreshold c₂))`. -/
theorem coinc_iff_bounded_of_codeShift_ne_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂) :
    (∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x =
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x) ↔
    (∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x ∧
      x < kappa Alg (RealizeQiSource.eval Cmp z w)
        (max (codeThreshold c₁) (codeThreshold c₂)) ∧
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x =
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x) := by
  constructor
  · rintro ⟨x, hx, heq⟩
    refine ⟨x, hx, ?_, heq⟩
    by_contra hge
    push Not at hge
    rcases lt_or_gt_of_ne hshift with hlt | hgt
    · exact (act_lt_of_codeShift_lt_base z w hlt hge).ne heq
    · have hge' : kappa Alg (RealizeQiSource.eval Cmp z w)
          (max (codeThreshold c₂) (codeThreshold c₁)) ≤ x := by
        rwa [max_comm]
      exact (act_lt_of_codeShift_lt_base z w hgt hge').ne' heq
  · rintro ⟨x, hx, _, heq⟩
    exact ⟨x, hx, heq⟩

/-- **Threshold-Dominated Non-Coincidence**:
    when `codeShift c₁ ≠ codeShift c₂` and `kappa Alg (eval z w) T ≤ max (crit₁) (crit₂)`,
    no coincidence occurs on `[max (crit₁) (crit₂), o)`. -/
theorem no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂)) ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)))) :
    ¬ ∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x =
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x := by
  rw [coinc_iff_bounded_of_codeShift_ne_base z w hshift]
  rintro ⟨x, hx, hlt, _⟩
  exact (lt_of_le_of_lt (le_trans hdom hx) hlt).false

/-- **Sharpness Witness**:
    `.gen` (`codeShift = 1, codeThreshold = 0`) and `.comp .gen (.app .gen .gen)`
    (`codeShift = 2, codeThreshold = 1`) coincide at `crit z < kappa Alg z 1` and strictly
    separate for all `x ≥ kappa Alg z 1` in every strong mover `z : Self ho`. -/
theorem coinc_at_crit_gen_comp_selfApp (z : Self ho) :
    let w₁ : Code := .gen
    let w₂ : Code := .comp .gen (.app .gen .gen)
    (Alg).crit z < kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ∧
    (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit z) =
      (Alg).act (RealizeQiSource.eval Cmp z w₂) ((Alg).crit z) ∧
    (∀ x : Set.Iio o, kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ≤ x →
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x <
        (Alg).act (RealizeQiSource.eval Cmp z w₂) x) := by
  refine ⟨?_, ?_, ?_⟩
  · change (Alg).crit z < kappa Alg z 1
    exact (Alg).crit_lt z
  · simp only [RealizeQiSource.eval, (Cmp).act_comp]
    have hfix : (Alg).act ((Alg).app z z) ((Alg).crit z) = (Alg).crit z := by
      apply (RoadRecover.fixed_iff ((Alg).app z z) ((Alg).crit z)).mpr
      rw [(Alg).crit_app]
      exact (Alg).crit_lt z
    rw [hfix]
  · intro x hx
    exact act_lt_of_codeShift_lt z (by decide) hx

end MoverDominance

/-! ## Section 4. Unconditional All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)
local notation "γ'" => RealizeAbstractTables.gamma (universeAlgebra ho')

/-- **Main Theorem 1 (Bounded Coincidence Equivalence for All Unequal-Shift Pairs)**:
    for any two limit ranks `o, o'`, any two strong movers `z : Self ho`, `z' : Self ho'`,
    any base code `w : Code`, and any `c₁, c₂ : Code` with `codeShift c₁ ≠ codeShift c₂`,
    full `Fin 2` pattern invariance on `{substCode w c₁, substCode w c₂}` holds (with zero
    `PairSep` hypothesis) if and only if `z` and `z'` agree on coincidence strictly below
    `kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂))`. -/
theorem two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base
    (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
      Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P) ↔
    ((∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
            ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x ∧
        x < kappa Alg (RealizeQiSource.eval Cmp z w)
          (max (codeThreshold c₁) (codeThreshold c₂)) ∧
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x =
          (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x) ↔
     (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₁)))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₂))) ≤ x' ∧
        x' < kappa Alg' (RealizeQiSource.eval Cmp' z' w)
          (max (codeThreshold c₁) (codeThreshold c₂)) ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' (substCode w c₁)) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' (substCode w c₂)) x')) := by
  rw [two_invariant_pair_iff_coinc z z' (substCode w c₁) (substCode w c₂)
        (Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w hshift))),
      coinc_iff_bounded_of_codeShift_ne_base z w hshift,
      coinc_iff_bounded_of_codeShift_ne_base z' w hshift]

/-- **Main Theorem 1 (for `.gen`)**. -/
theorem two_invariant_pair_iff_bounded_coinc_of_codeShift_ne
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code}
    (hshift : codeShift w₁ ≠ codeShift w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) ↔
    ((∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
        x < kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) x) ↔
     (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤ x' ∧
        x' < kappa Alg' z' (max (codeThreshold w₁) (codeThreshold w₂)) ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) x')) := by
  have h := two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base z z' .gen hshift
  rwa [substCode_gen w₁, substCode_gen w₂] at h

/-- **Main Theorem 2 (Unconditional All-`n` `Fin 2` Invariance for Threshold-Dominated Unequal-Shift Pairs)**:
    if `codeShift c₁ ≠ codeShift c₂` and `kappa (eval z w) (max (codeThreshold c₁) (codeThreshold c₂)) ≤ max (crit₁) (crit₂)`
    in `z`, then the same inequality transfers to `z'`, neither mover has a coincidence, and
    `z` and `z'` observe the exact same `Fin 2` patterns on `{substCode w c₁, substCode w c₂}`. -/
theorem two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base
    (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂)) ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P := by
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hdom' : kappa Alg' (RealizeQiSource.eval Cmp' z' w) T ≤
      max ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₁)))
          ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₂))) := by
    have hcrit_le : ∀ a b : Code,
        ((Alg).crit (RealizeQiSource.eval Cmp z a) ≤ (Alg).crit (RealizeQiSource.eval Cmp z b)) →
        ((Alg').crit (RealizeQiSource.eval Cmp' z' a) ≤ (Alg').crit (RealizeQiSource.eval Cmp' z' b)) := by
      intro a b hab
      rw [RealizeQiUniversality.critical H z L a, RealizeQiUniversality.critical H z L b,
          (RealizeAbstractTables.strict Alg z).le_iff_le] at hab
      rw [RealizeQiUniversality.critical H z' L' a, RealizeQiUniversality.critical H z' L' b,
          (RealizeAbstractTables.strict Alg' z').le_iff_le]
      exact hab
    rw [← crit_eval_rightIter Cmp z w T] at hdom
    rw [← crit_eval_rightIter Cmp' z' w T]
    rcases le_max_iff.mp hdom with h1 | h2
    · exact le_max_of_le_left (hcrit_le _ _ h1)
    · exact le_max_of_le_right (hcrit_le _ _ h2)
  have hiff := two_invariant_pair_iff_coinc z z' (substCode w c₁) (substCode w c₂)
    (Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w hshift)))
  exact (hiff.mpr (iff_of_false
    (no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base z w hshift hdom)
    (no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base z' w hshift hdom'))) P

/-- **Main Theorem 2 (for `.gen`)**. -/
theorem two_invariant_of_codeShift_ne_of_kappa_le_max_crit
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code}
    (hshift : codeShift w₁ ≠ codeShift w₂)
    (hdom : kappa Alg z (max (codeThreshold w₁) (codeThreshold w₂)) ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  have h := two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base z z' .gen hshift
    (by rwa [substCode_gen w₁, substCode_gen w₂]) P
  rwa [substCode_gen w₁, substCode_gen w₂] at h

/-- **Main Theorem 3 (Purely Syntactic Infinite Family — Arbitrary Code vs. Right-Tower Composition Power)**:
    for any base code `w : Code`, any `c : Code`, and any `k, r : ℕ` with `codeThreshold c ≤ k`
    and `codeShift c ≠ r + 1`, `z` and `z'` observe the exact same `Fin 2` patterns on
    `{substCode w c, compPow (rightIter w k) r}` with zero ordinal or `PairSep` hypotheses. -/
theorem two_invariant_of_threshold_le_rightIter_compPow
    (z : Self ho) (z' : Self ho') (w c : Code) (k r : ℕ)
    (hthr : codeThreshold c ≤ k) (hshift : codeShift c ≠ r + 1)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c, compPow (rightIter w k) r} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c, compPow (rightIter w k) r} : Set Code) P := by
  let c₂ : Code := compPow (rightIter .gen k) r
  have hsub₂ : substCode w c₂ = compPow (rightIter w k) r := by
    simp only [c₂, substCode_compPow, substCode_rightIter]
  have hshift₂ : codeShift c₂ = r + 1 := by
    simp only [c₂, codeShift_compPow, codeShift_rightIter, codeShift, mul_one]
  have hthr₂ : codeThreshold c₂ = k := by
    simp only [c₂, codeThreshold_compPow, codeThreshold_rightIter_gen]
  have hmax : max (codeThreshold c) (codeThreshold c₂) = k := by
    rw [hthr₂]
    exact max_eq_right hthr
  have hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c) (codeThreshold c₂)) ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) := by
    rw [hmax, hsub₂, crit_eval_compPow, crit_eval_rightIter]
    exact le_max_right _ _
  have h := two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base z z' w
    (by rw [hshift₂]; exact hshift) hdom P
  rwa [hsub₂] at h

/-- **Main Theorem 4 (Left Powers vs. Higher Right-Tower Composition Powers)**:
    for any base code `w : Code`, any `m ≤ k`, and any `1 ≤ r` (so `r + 1 ≥ 2`),
    `z` and `z'` observe the exact same `Fin 2` patterns on `{leftPow w m, compPow (rightIter w k) r}`
    unconditionally (covering e.g. `{w, (w · w) ∘ (w · w)}` and `{(w · w) · w, (w · (w · w)) ∘ (w · (w · w))}`). -/
theorem two_invariant_leftPow_vs_rightIter_compPow
    (z : Self ho) (z' : Self ho') (w : Code) (m k r : ℕ)
    (hmk : m ≤ k) (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow (rightIter w k) r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow (rightIter w k) r} : Set Code) P := by
  have h := two_invariant_of_threshold_le_rightIter_compPow z z' w (leftPow .gen m) k r
    (by rw [codeThreshold_leftPow_gen]; exact hmk)
    (by rw [codeShift_leftPow]; change 1 ≠ r + 1; omega) P
  rwa [substCode_leftPow] at h

/-- **Corollary (Base Code vs. Any Right-Tower Composition Power of Degree ≥ 2)**:
    for any `w : Code`, any `k : ℕ`, and any `1 ≤ r`, `{w, compPow (rightIter w k) r}` is
    unconditionally `Fin 2`-invariant across all limit ranks and unrelated strong movers. -/
theorem two_invariant_base_vs_rightIter_compPow
    (z : Self ho) (z' : Self ho') (w : Code) (k r : ℕ) (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, compPow (rightIter w k) r} : Set Code) P ↔
    Observes Cmp' z' ({w, compPow (rightIter w k) r} : Set Code) P :=
  two_invariant_leftPow_vs_rightIter_compPow z z' w 0 k r (Nat.zero_le k) hr P

end Fin2Invariance

#print axioms eval_kappa_eventually_algebra
#print axioms act_lt_of_codeShift_lt_base
#print axioms act_lt_of_codeShift_lt
#print axioms pairSep_of_codeShift_ne_base
#print axioms pairSep_of_codeShift_ne
#print axioms coinc_iff_bounded_of_codeShift_ne_base
#print axioms no_coinc_of_codeShift_ne_of_kappa_le_max_crit_base
#print axioms coinc_at_crit_gen_comp_selfApp
#print axioms two_invariant_pair_iff_bounded_coinc_of_codeShift_ne_base
#print axioms two_invariant_pair_iff_bounded_coinc_of_codeShift_ne
#print axioms two_invariant_of_codeShift_ne_of_kappa_le_max_crit_base
#print axioms two_invariant_of_codeShift_ne_of_kappa_le_max_crit
#print axioms two_invariant_of_threshold_le_rightIter_compPow
#print axioms two_invariant_leftPow_vs_rightIter_compPow
#print axioms two_invariant_base_vs_rightIter_compPow

end LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance
