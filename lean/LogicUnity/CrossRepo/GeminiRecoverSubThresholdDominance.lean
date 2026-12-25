import LogicUnity.CrossRepo.GeminiRecoverCompCoinc

/-!
# RECOVER: Sub-Threshold Dominance, Named-Grid Separation, and All-`r` `{leftPow w m, compPow w r}` `Fin 2` Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with general, stage-independent (`∀ n`) laws for **sub-threshold
unequal-shift** code pairs (`codeShift c₁ < codeShift c₂`, where `max (crit₁) (crit₂)` may
lie strictly below `kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂))`):

1. **Named-Grid Dominance (`act_lt_of_grid_dominance`, `two_invariant_of_grid_dominance`)**:
   If `codeShift c₁ < codeShift c₂` and a finite list `ks : List ℕ` of named `γ`-points
   bridges `[max (crit₁) (crit₂), kappa (eval w) T)` via `act a₁ (γ k_{i+1}) ≤ act a₂ (γ k_i)`,
   then `a₁ x < a₂ x` holds for every `x ≥ max (crit₁) (crit₂)` in every mover, ruling out
   coincidence and giving all-`n` `Fin 2` invariance. (The condition is on one of the two movers; headers of 1 and 2 corrected
   when filed, N:integrate-gemini-10: they said "unconditional".)
2. **One-Step Sub-Threshold Dominance (`act_lt_of_subthreshold_dominance_base`,
   `two_invariant_of_subthreshold_dominance_base`)**:
   Whenever `codeShift c₁ < codeShift c₂` and
   `kappa (eval w) (max (codeThreshold c₁) (codeThreshold c₂) + codeShift c₁) ≤ act a₂ (max (crit₁) (crit₂))`,
   `a₁ x < a₂ x` for all `x ≥ max (crit₁) (crit₂)` and full `Fin 2` invariance holds.
   This strictly generalizes the threshold-dominated criterion `kappa (eval w) T ≤ max (crit₁) (crit₂)`.
3. **Unconditional Named Coincidence for Unequal-Shift Pairs (`two_invariant_of_named_coinc_of_codeShift_ne_base`)**:
   When `codeShift c₁ ≠ codeShift c₂`, `PairSep` is automatic, so agreement at any named
   `γ z k ≥ max (crit₁) (crit₂)` yields unconditional `Fin 2` invariance with zero `hsep` hypothesis.
4. **Universal `{substCode w c, compPow w r}` Dominance (`two_invariant_of_threshold_add_shift_le_compPow`)**:
   For any `w, c : Code` and `r : ℕ` with `codeThreshold c + codeShift c ≤ r + 1` and
   `codeShift c < r + 1`, `(substCode w c) x < (compPow w r) x` for all `x ≥ max crit`,
   giving unconditional `Fin 2` invariance.
5. **Complete All-`r` Classification for Left Powers vs. Composition Powers**:
   - `two_invariant_leftPow_vs_compPow_of_le`: `{leftPow w m, compPow w r}` for all `m ≤ r`, `1 ≤ r`.
   - `two_invariant_leftPow_two_vs_compPow`: `{leftPow w 2, compPow w r}` (`{(w · w) · w, w^{r+1}}`)
     for **every** `r : ℕ` (coincides at `κ₂` for `r = 0`, at `κ₀` for `r = 1`, never for `r ≥ 2`).
   - `two_invariant_leftPow_three_vs_compPow`: `{leftPow w 3, compPow w r}` (`{((w · w) · w) · w, w^{r+1}}`)
     for **every** `r : ℕ` (coincides at `κ₃` for `r = 0`, never for `r ≥ 1` via sub-threshold dominance).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance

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

theorem codeShift_leftPow (w : Code) : ∀ m : ℕ, codeShift (leftPow w m) = codeShift w
  | 0 => rfl
  | _ + 1 => rfl

theorem codeShift_compPow (w : Code) : ∀ r : ℕ, codeShift (compPow w r) = (r + 1) * codeShift w
  | 0 => by simp [compPow]
  | r + 1 => by
    simp only [compPow, codeShift, codeShift_compPow w r]
    ring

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

/-! ## Section 2. Algebraic Kappa-Shift, Composition, and Left-Power Critical Point Laws -/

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

theorem act_eval_compPow_kappa (w : Code) (r k : ℕ) :
    E.act (RealizeQiSource.eval C j (compPow w r))
      (kappa E (RealizeQiSource.eval C j w) k) =
    kappa E (RealizeQiSource.eval C j w) (k + (r + 1)) := by
  have h := eval_kappa_eventually_algebra C (RealizeQiSource.eval C j w) (compPow .gen r) k
    (by simp [codeThreshold_compPow, codeThreshold])
  rw [← eval_substCode C j w (compPow .gen r), substCode_compPow,
      codeShift_compPow, codeShift, mul_one] at h
  exact h

/-- `((g · g) · g)` has critical point `crit g`. -/
theorem crit_eval_leftPow_two (w : Code) :
    E.crit (RealizeQiSource.eval C j (leftPow w 2)) =
      E.crit (RealizeQiSource.eval C j w) := by
  let g := RealizeQiSource.eval C j w
  have hlt : E.crit g < E.crit (E.app g g) := by
    rw [E.crit_app]; exact E.crit_lt g
  change E.crit (E.app (E.app g g) g) = E.crit g
  rw [E.crit_app, E.crit_fix _ _ hlt]

/-- `((g · g) · g)(crit g) = kappa g 2 = g (g (crit g))`. -/
theorem act_eval_leftPow_two_crit (w : Code) :
    E.act (RealizeQiSource.eval C j (leftPow w 2)) (E.crit (RealizeQiSource.eval C j w)) =
      kappa E (RealizeQiSource.eval C j w) 2 := by
  let g := RealizeQiSource.eval C j w
  have hlt : E.crit g < E.crit (E.app g g) := by
    rw [E.crit_app]; exact E.crit_lt g
  have hfix : E.act (E.app g g) (E.crit g) = E.crit g := E.crit_fix _ _ hlt
  change E.act (E.app (E.app g g) g) (E.crit g) = E.act g (E.act g (E.crit g))
  calc E.act (E.app (E.app g g) g) (E.crit g)
      = E.act (E.app (E.app g g) g) (E.act (E.app g g) (E.crit g)) := by rw [hfix]
    _ = E.act (E.app g g) (E.act g (E.crit g)) := E.act_app (E.app g g) g (E.crit g)
    _ = E.act g (E.act g (E.crit g)) := E.act_app g g (E.crit g)

/-- `(((g · g) · g) · g)` has critical point `kappa g 2`. -/
theorem crit_eval_leftPow_three (w : Code) :
    E.crit (RealizeQiSource.eval C j (leftPow w 3)) =
      kappa E (RealizeQiSource.eval C j w) 2 := by
  change E.crit (E.app (RealizeQiSource.eval C j (leftPow w 2)) (RealizeQiSource.eval C j w)) = _
  rw [E.crit_app]
  exact act_eval_leftPow_two_crit C j w

end AlgebraLaws

/-! ## Section 3. Asymptotic Dominance, Automatic Separation, and Named-Grid Dominance -/

section GridDominance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ'" => RealizeAbstractTables.gamma (universeAlgebra ho')

/-- **Universal Asymptotic Dominance Law (Relative to Base Code `w`)**. -/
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

/-- **Automatic Named Separation for Unequal-Shift Pairs**. -/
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

/-- A finite named grid `ks : List ℕ` certifies `a₁ x < a₂ x` across `[lo, hi)` whenever
    `a₁ (γ k) ≤ a₂ lo` and the remaining grid bridges `[γ k, hi)`. -/
def GridDominates (z : Self ho) (a₁ a₂ : Self ho) (lo hi : Set.Iio o) : List ℕ → Prop
  | [] => hi ≤ lo
  | k :: ks => (Alg).act a₁ (γ z k) ≤ (Alg).act a₂ lo ∧ GridDominates z a₁ a₂ (γ z k) hi ks

theorem act_lt_of_gridDominates (z : Self ho) (a₁ a₂ : Self ho)
    {lo hi : Set.Iio o} {ks : List ℕ} (hgrid : GridDominates z a₁ a₂ lo hi ks)
    {x : Set.Iio o} (hlo : lo ≤ x) (hhi : x < hi) :
    (Alg).act a₁ x < (Alg).act a₂ x := by
  induction ks generalizing lo with
  | nil =>
    exact absurd (lt_of_le_of_lt hlo hhi) (not_lt_of_ge hgrid)
  | cons k ks ih =>
    rcases hgrid with ⟨hstep, htail⟩
    by_cases hxk : x < γ z k
    · have h1 : (Alg).act a₁ x < (Alg).act a₁ (γ z k) := (Alg).act_strictMono a₁ hxk
      have h2 : (Alg).act a₂ lo ≤ (Alg).act a₂ x := ((Alg).act_strictMono a₂).monotone hlo
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 hstep) h2
    · exact ih htail (not_lt.mp hxk)

/-- Model-independent transfer of `GridDominates` between arbitrary strong movers `z, z'`
    when endpoints `lo, hi` are named `γ`-points. -/
theorem gridDominates_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    {k_lo k_hi : ℕ} {ks : List ℕ}
    (hgrid : GridDominates z (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)
      (γ z k_lo) (γ z k_hi) ks) :
    GridDominates z' (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂)
      (γ' z' k_lo) (γ' z' k_hi) ks := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  induction ks generalizing k_lo with
  | nil =>
    change γ z k_hi ≤ γ z k_lo at hgrid
    change γ' z' k_hi ≤ γ' z' k_lo
    rw [(RealizeAbstractTables.strict Alg z).le_iff_le] at hgrid
    exact (RealizeAbstractTables.strict Alg' z').le_iff_le.mpr hgrid
  | cons k ks ih =>
    rcases hgrid with ⟨hstep, htail⟩
    refine ⟨?_, ih htail⟩
    rw [RealizeQiUniversality.action (C := Cmp) H z L w₁ k,
        RealizeQiUniversality.action (C := Cmp) H z L w₂ k_lo,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hstep
    rw [RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k,
        RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k_lo,
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hstep

/-- **Global Strict Dominance from Named-Grid Dominance**:
    if `codeShift c₁ < codeShift c₂` and a finite `γ`-grid bridges
    `[max (crit₁) (crit₂), kappa (eval w) T)`, then `(substCode w c₁) x < (substCode w c₂) x`
    for **every** `x ≥ max (crit₁) (crit₂)`. -/
theorem act_lt_of_grid_dominance (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂) {ks : List ℕ}
    (hgrid : GridDominates z
      (RealizeQiSource.eval Cmp z (substCode w c₁))
      (RealizeQiSource.eval Cmp z (substCode w c₂))
      (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
           ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
      (kappa Alg (RealizeQiSource.eval Cmp z w) (max (codeThreshold c₁) (codeThreshold c₂)))
      ks)
    {x : Set.Iio o}
    (hx : max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
              ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x <
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x := by
  by_cases hlt : x < kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂))
  · exact act_lt_of_gridDominates z _ _ hgrid hx hlt
  · exact act_lt_of_codeShift_lt_base z w hshift (not_lt.mp hlt)

/-- **Unconditional All-`n` `Fin 2` Invariance via Named-Grid Dominance**:
    any unequal-shift pair with a finite `γ`-grid bridging `[max crit, kappa (eval w) T)`
    has zero coincidence in both `z` and `z'`, hence full `Fin 2` pattern invariance. -/
theorem two_invariant_of_grid_dominance (z : Self ho) (z' : Self ho') (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂) {ks : List ℕ}
    (hgrid : GridDominates z
      (RealizeQiSource.eval Cmp z (substCode w c₁))
      (RealizeQiSource.eval Cmp z (substCode w c₂))
      (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
           ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
      (kappa Alg (RealizeQiSource.eval Cmp z w) (max (codeThreshold c₁) (codeThreshold c₂)))
      ks)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  let k_lo := max (RealizeQiComparison.index H (substCode w c₁))
                  (RealizeQiComparison.index H (substCode w c₂))
  let k_hi := RealizeQiComparison.index H (rightIter w T)
  have hlo_eq : max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
      ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) = γ z k_lo := by
    rw [RealizeQiUniversality.critical H z L (substCode w c₁),
        RealizeQiUniversality.critical H z L (substCode w c₂)]
    exact ((RealizeAbstractTables.strict Alg z).monotone.map_max).symm
  have hlo_eq' : max ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₁)))
      ((Alg').crit (RealizeQiSource.eval Cmp' z' (substCode w c₂))) = γ' z' k_lo := by
    rw [RealizeQiUniversality.critical H z' L' (substCode w c₁),
        RealizeQiUniversality.critical H z' L' (substCode w c₂)]
    exact ((RealizeAbstractTables.strict Alg' z').monotone.map_max).symm
  have hhi_eq : kappa Alg (RealizeQiSource.eval Cmp z w) T = γ z k_hi := by
    rw [← crit_eval_rightIter Cmp z w T, RealizeQiUniversality.critical H z L (rightIter w T)]
  have hhi_eq' : kappa Alg' (RealizeQiSource.eval Cmp' z' w) T = γ' z' k_hi := by
    rw [← crit_eval_rightIter Cmp' z' w T, RealizeQiUniversality.critical H z' L' (rightIter w T)]
  rw [hlo_eq, hhi_eq] at hgrid
  have hgrid' := gridDominates_transfer z z' (substCode w c₁) (substCode w c₂) hgrid
  rw [← hlo_eq, ← hhi_eq] at hgrid
  rw [← hlo_eq', ← hhi_eq'] at hgrid'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)) ∨
      RealizeQiSource.eval Cmp z (substCode w c₁) = RealizeQiSource.eval Cmp z (substCode w c₂) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) (γ z k) :=
    Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w (ne_of_lt hshift)))
  refine (two_invariant_pair_iff_coinc z z' (substCode w c₁) (substCode w c₂) hsep).mpr ?_ P
  refine iff_of_false ?_ ?_
  · rintro ⟨x, hx, heq⟩
    exact (ne_of_lt (act_lt_of_grid_dominance z w hshift hgrid hx)) heq
  · rintro ⟨x', hx', heq'⟩
    exact (ne_of_lt (act_lt_of_grid_dominance z' w hshift hgrid' hx')) heq'

/-! ## Section 4. One-Step Sub-Threshold Dominance and Unconditional Named Coincidence -/

/-- **One-Step Sub-Threshold Strict Dominance**:
    if `codeShift c₁ < codeShift c₂` and
    `kappa (eval w) (T + codeShift c₁) ≤ act (eval (substCode w c₂)) (max crit₁ crit₂)`,
    then `(substCode w c₁) x < (substCode w c₂) x` for **every** `x ≥ max crit₁ crit₂`. -/
theorem act_lt_of_subthreshold_dominance_base (z : Self ho) (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂) + codeShift c₁) ≤
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂))
        (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
             ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)))))
    {x : Set.Iio o}
    (hx : max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
              ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ x) :
    (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x <
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x := by
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  by_cases hlt : x < kappa Alg (RealizeQiSource.eval Cmp z w) T
  · have h1 : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) x <
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁))
          (kappa Alg (RealizeQiSource.eval Cmp z w) T) :=
      (Alg).act_strictMono _ hlt
    have h1_eq : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁))
        (kappa Alg (RealizeQiSource.eval Cmp z w) T) =
        kappa Alg (RealizeQiSource.eval Cmp z w) (T + codeShift c₁) := by
      rw [eval_substCode Cmp z w c₁,
          eval_kappa_eventually_algebra Cmp (RealizeQiSource.eval Cmp z w) c₁ T (le_max_left _ _)]
    rw [h1_eq] at h1
    have h2 : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂))
        (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
             ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)))) ≤
        (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) x :=
      ((Alg).act_strictMono _).monotone hx
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 hdom) h2
  · exact act_lt_of_codeShift_lt_base z w hshift (not_lt.mp hlt)

/-- **Unconditional All-`n` `Fin 2` Invariance via One-Step Sub-Threshold Dominance**:
    strictly generalizes `kappa (eval w) T ≤ max (crit₁) (crit₂)` by requiring only
    `kappa (eval w) (T + codeShift c₁) ≤ act (eval (substCode w c₂)) (max crit₁ crit₂)`. -/
theorem two_invariant_of_subthreshold_dominance_base (z : Self ho) (z' : Self ho')
    (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ < codeShift c₂)
    (hdom : kappa Alg (RealizeQiSource.eval Cmp z w)
      (max (codeThreshold c₁) (codeThreshold c₂) + codeShift c₁) ≤
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂))
        (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
             ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂)))))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let T := max (codeThreshold c₁) (codeThreshold c₂)
  let kT := RealizeQiComparison.index H (rightIter w T)
  have hkT : γ z kT = kappa Alg (RealizeQiSource.eval Cmp z w) T := by
    rw [← RealizeQiUniversality.critical H z L (rightIter w T),
        crit_eval_rightIter Cmp z w T]
  refine two_invariant_of_grid_dominance z z' w hshift (ks := [kT]) ?_ P
  refine ⟨?_, le_of_eq hkT.symm⟩
  have h1_eq : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) (γ z kT) =
      kappa Alg (RealizeQiSource.eval Cmp z w) (T + codeShift c₁) := by
    rw [hkT, eval_substCode Cmp z w c₁,
        eval_kappa_eventually_algebra Cmp (RealizeQiSource.eval Cmp z w) c₁ T (le_max_left _ _)]
  rw [h1_eq]
  exact hdom

/-- **Unconditional Named Coincidence for Unequal-Shift Pairs (Zero `hsep`)**:
    when `codeShift c₁ ≠ codeShift c₂`, `PairSep` holds automatically, so agreement at any
    named point `γ z k ≥ max (crit₁) (crit₂)` yields unconditional `Fin 2` invariance. -/
theorem two_invariant_of_named_coinc_of_codeShift_ne_base (z : Self ho) (z' : Self ho')
    (w : Code) {c₁ c₂ : Code}
    (hshift : codeShift c₁ ≠ codeShift c₂) (k : ℕ)
    (hge : max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
               ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))) ≤ γ z k)
    (heq : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₁)) (γ z k) =
           (Alg).act (RealizeQiSource.eval Cmp z (substCode w c₂)) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c₁, substCode w c₂} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c₁, substCode w c₂} : Set Code) P :=
  two_invariant_of_named_coinc z z' (substCode w c₁) (substCode w c₂)
    (Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w hshift))) k hge heq P

/-! ## Section 5. Universal `{substCode w c, compPow w r}` and Complete All-`r` `{leftPow w 2/3, compPow w r}` Invariance -/

/-- **Universal Sub-Threshold Dominance for `{substCode w c, compPow w r}`**:
    whenever `codeThreshold c + codeShift c ≤ r + 1` and `codeShift c < r + 1`,
    `(substCode w c) x < (compPow w r) x` for all `x ≥ max crit`, yielding unconditional
    all-`n` `Fin 2` invariance. -/
theorem two_invariant_of_threshold_add_shift_le_compPow (z : Self ho) (z' : Self ho')
    (w c : Code) (r : ℕ)
    (hsum : codeThreshold c + codeShift c ≤ r + 1)
    (hshift : codeShift c < r + 1)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({substCode w c, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({substCode w c, compPow w r} : Set Code) P := by
  have hcomp : substCode w (compPow .gen r) = compPow w r := by
    rw [substCode_compPow]; rfl
  rw [← hcomp]
  have hshift' : codeShift c < codeShift (compPow .gen r) := by
    simpa [codeShift_compPow, codeShift] using hshift
  refine two_invariant_of_subthreshold_dominance_base z z' w hshift' ?_ P
  rw [hcomp]
  have hT : max (codeThreshold c) (codeThreshold (compPow .gen r)) = codeThreshold c := by
    simp [codeThreshold_compPow, codeThreshold]
  rw [hT]
  have hcrit_le : kappa Alg (RealizeQiSource.eval Cmp z w) 0 ≤
      max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)))
          ((Alg).crit (RealizeQiSource.eval Cmp z (compPow w r))) := by
    rw [crit_eval_compPow Cmp z w r]
    exact le_max_right _ _
  have hact_le : (Alg).act (RealizeQiSource.eval Cmp z (compPow w r))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 0) ≤
      (Alg).act (RealizeQiSource.eval Cmp z (compPow w r))
        (max ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)))
             ((Alg).crit (RealizeQiSource.eval Cmp z (compPow w r)))) :=
    ((Alg).act_strictMono _).monotone hcrit_le
  rw [act_eval_compPow_kappa Cmp z w r 0, zero_add] at hact_le
  exact le_trans ((kappa_strictMono (RealizeQiSource.eval Cmp z w)).monotone hsum) hact_le

/-- **General Left-Power vs. Composition-Power Invariance (`m ≤ r`, `1 ≤ r`)**:
    for all `w : Code` and all `m, r : ℕ` with `m ≤ r` and `1 ≤ r`,
    `{leftPow w m, compPow w r}` is unconditionally `Fin 2`-invariant across all movers. -/
theorem two_invariant_leftPow_vs_compPow_of_le (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hmr : m ≤ r) (hr : 1 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P := by
  have hlp : substCode w (leftPow .gen m) = leftPow w m := substCode_leftPow w m
  rw [← hlp]
  refine two_invariant_of_threshold_add_shift_le_compPow z z' w (leftPow .gen m) r ?_ ?_ P
  · rw [codeThreshold_leftPow_gen m, codeShift_leftPow .gen m, codeShift]
    omega
  · rw [codeShift_leftPow .gen m, codeShift]
    omega

private theorem coinc_leftPow_two_self {o₀ : Ordinal.{w_u}} {ho₀ : IsSuccPrelimit o₀}
    (z₀ : Self ho₀) (w : Code) :
    ∃ x : Set.Iio o₀,
      max ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ (leftPow w 2)))
          ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ w)) ≤ x ∧
      (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ (leftPow w 2)) x =
        (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ w) x := by
  let j₀ := RealizeQiSource.eval (universeComp ho₀) z₀ w
  refine ⟨kappa (universeAlgebra ho₀) j₀ 2, ?_, ?_⟩
  · rw [crit_eval_leftPow_two (universeComp ho₀) z₀ w, max_self]
    exact (kappa_strictMono j₀).monotone (by omega : 0 ≤ 2)
  · rw [← substCode_leftPow w 2, eval_substCode (universeComp ho₀) z₀ w (leftPow .gen 2),
        eval_kappa_eventually_algebra (universeComp ho₀) j₀ (leftPow .gen 2) 2
          (by rw [codeThreshold_leftPow_gen]),
        codeShift_leftPow .gen 2, codeShift]
    rfl

private theorem coinc_leftPow_three_self {o₀ : Ordinal.{w_u}} {ho₀ : IsSuccPrelimit o₀}
    (z₀ : Self ho₀) (w : Code) :
    ∃ x : Set.Iio o₀,
      max ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ (leftPow w 3)))
          ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ w)) ≤ x ∧
      (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ (leftPow w 3)) x =
        (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ w) x := by
  let j₀ := RealizeQiSource.eval (universeComp ho₀) z₀ w
  refine ⟨kappa (universeAlgebra ho₀) j₀ 3, ?_, ?_⟩
  · rw [crit_eval_leftPow_three (universeComp ho₀) z₀ w]
    have hle02 : (universeAlgebra ho₀).crit j₀ ≤ kappa (universeAlgebra ho₀) j₀ 2 :=
      (kappa_strictMono j₀).monotone (by omega : 0 ≤ 2)
    rw [max_eq_left hle02]
    exact (kappa_strictMono j₀).monotone (by omega : 2 ≤ 3)
  · rw [← substCode_leftPow w 3, eval_substCode (universeComp ho₀) z₀ w (leftPow .gen 3),
        eval_kappa_eventually_algebra (universeComp ho₀) j₀ (leftPow .gen 3) 3
          (by rw [codeThreshold_leftPow_gen]),
        codeShift_leftPow .gen 3, codeShift]
    rfl

/-- **Complete All-`r` `Fin 2` Invariance for `{(w · w) · w, w^{r+1}}`**:
    unconditional across all limit ranks `o, o'`, all strong movers `z, z'`, all codes `w`,
    and **every** `r : ℕ`:
    - `r = 0`: equal shift (`1 = 1`), coincides at `kappa (eval w) 2`.
    - `r = 1`: sub-threshold unequal shift (`1 < 2`), coincides at `crit (eval w)`.
    - `r ≥ 2`: sub-threshold unequal shift (`1 < r + 1`), strictly dominated (`leftPow w 2 < compPow w r`). -/
theorem two_invariant_leftPow_two_vs_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 2, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 2, compPow w r} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  match r with
  | 0 =>
    change Observes Cmp z ({leftPow w 2, w} : Set Code) P ↔
      Observes Cmp' z' ({leftPow w 2, w} : Set Code) P
    have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (leftPow w 2)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w) ∨
        RealizeQiSource.eval Cmp z (leftPow w 2) = RealizeQiSource.eval Cmp z w ∨
        ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (leftPow w 2)) (γ z k) ≠
          (Alg).act (RealizeQiSource.eval Cmp z w) (γ z k) := by
      right; right
      refine ⟨RealizeQiComparison.index H w, ?_⟩
      rw [← RealizeQiUniversality.critical H z L w, act_eval_leftPow_two_crit Cmp z w]
      have h1 : (Alg).act (RealizeQiSource.eval Cmp z w)
          ((Alg).crit (RealizeQiSource.eval Cmp z w)) =
          kappa Alg (RealizeQiSource.eval Cmp z w) 1 := rfl
      rw [h1]
      exact ne_of_gt ((kappa_strictMono (RealizeQiSource.eval Cmp z w)) (by omega : 1 < 2))
    exact (two_invariant_pair_iff_coinc z z' (leftPow w 2) w hsep).mpr
      (iff_of_true (coinc_leftPow_two_self z w) (coinc_leftPow_two_self z' w)) P
  | 1 =>
    have hlp : substCode w (leftPow .gen 2) = leftPow w 2 := substCode_leftPow w 2
    have hcp : substCode w (compPow .gen 1) = compPow w 1 := by
      rw [substCode_compPow]; rfl
    rw [← hlp, ← hcp]
    refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
      (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
      (RealizeQiComparison.index H w) ?_ ?_ P
    · rw [hlp, hcp, crit_eval_leftPow_two Cmp z w, crit_eval_compPow Cmp z w 1, max_self,
          RealizeQiUniversality.critical H z L w]
    · rw [hlp, hcp, ← RealizeQiUniversality.critical H z L w,
          act_eval_leftPow_two_crit Cmp z w]
      have h2 := act_eval_compPow_kappa Cmp z w 1 0
      simpa [kappa] using h2.symm
  | r + 2 =>
    exact two_invariant_leftPow_vs_compPow_of_le z z' w 2 (r + 2) (by omega) (by omega) P

/-- **Complete All-`r` `Fin 2` Invariance for `{(((w · w) · w) · w), w^{r+1}}`**:
    unconditional across all limit ranks `o, o'`, all strong movers `z, z'`, all codes `w`,
    and **every** `r : ℕ`:
    - `r = 0`: equal shift (`1 = 1`), distinct critical points (`κ₂ ≠ κ₀`), coincides at `κ₃`.
    - `r ≥ 1`: sub-threshold unequal shift (`1 < r + 1`), `max crit = κ₂` with
      `w^{r+1}(κ₂) ≥ κ₄ = kappa (eval w) (3 + 1)`, so strictly dominated (`leftPow w 3 < compPow w r`). -/
theorem two_invariant_leftPow_three_vs_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 3, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 3, compPow w r} : Set Code) P := by
  match r with
  | 0 =>
    change Observes Cmp z ({leftPow w 3, w} : Set Code) P ↔
      Observes Cmp' z' ({leftPow w 3, w} : Set Code) P
    have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (leftPow w 3)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w) ∨
        RealizeQiSource.eval Cmp z (leftPow w 3) = RealizeQiSource.eval Cmp z w ∨
        ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (leftPow w 3)) (γ z k) ≠
          (Alg).act (RealizeQiSource.eval Cmp z w) (γ z k) := by
      left
      rw [crit_eval_leftPow_three Cmp z w]
      exact ne_of_gt ((kappa_strictMono (RealizeQiSource.eval Cmp z w)) (by omega : 0 < 2))
    exact (two_invariant_pair_iff_coinc z z' (leftPow w 3) w hsep).mpr
      (iff_of_true (coinc_leftPow_three_self z w) (coinc_leftPow_three_self z' w)) P
  | r + 1 =>
    have hlp : substCode w (leftPow .gen 3) = leftPow w 3 := substCode_leftPow w 3
    have hcp : substCode w (compPow .gen (r + 1)) = compPow w (r + 1) := by
      rw [substCode_compPow]; rfl
    rw [← hlp, ← hcp]
    refine two_invariant_of_subthreshold_dominance_base z z' w
      (by simp [codeShift_leftPow, codeShift_compPow, codeShift]) ?_ P
    rw [hlp, hcp, crit_eval_leftPow_three Cmp z w, crit_eval_compPow Cmp z w (r + 1)]
    have hle02 : (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
        kappa Alg (RealizeQiSource.eval Cmp z w) 2 :=
      (kappa_strictMono (RealizeQiSource.eval Cmp z w)).monotone (by omega : 0 ≤ 2)
    rw [max_eq_left hle02, act_eval_compPow_kappa Cmp z w (r + 1) 2]
    have hT : max (codeThreshold (leftPow .gen 3)) (codeThreshold (compPow .gen (r + 1))) +
        codeShift (leftPow .gen 3) = 4 := by
      simp [codeThreshold_leftPow_gen, codeThreshold_compPow, codeThreshold,
            codeShift_leftPow, codeShift]
    rw [hT]
    exact (kappa_strictMono (RealizeQiSource.eval Cmp z w)).monotone (by omega : 4 ≤ 2 + (r + 1 + 1))

end GridDominance

/-! ## Section 6. Axiom Audit -/

#print axioms eval_kappa_eventually_algebra
#print axioms act_lt_of_codeShift_lt_base
#print axioms pairSep_of_codeShift_ne_base
#print axioms act_lt_of_grid_dominance
#print axioms two_invariant_of_grid_dominance
#print axioms act_lt_of_subthreshold_dominance_base
#print axioms two_invariant_of_subthreshold_dominance_base
#print axioms two_invariant_of_named_coinc_of_codeShift_ne_base
#print axioms two_invariant_of_threshold_add_shift_le_compPow
#print axioms two_invariant_leftPow_vs_compPow_of_le
#print axioms two_invariant_leftPow_two_vs_compPow
#print axioms two_invariant_leftPow_three_vs_compPow

end LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance
