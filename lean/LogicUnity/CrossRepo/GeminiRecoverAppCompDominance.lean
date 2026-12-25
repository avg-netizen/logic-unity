import LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Pointwise Application–Composition Dominance, Critical-Point Domination, and All-`n` `Fin 2` Invariance for `{.app g a, .comp h a}` Families

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with stage-independent (`∀ n`) algebraic laws for unequal-shift
right-application vs. right-composition pairs `{.app g a, .comp h a}` (and their
substitution-generated unconditional families):

1. **Universal Pointwise Application–Composition Dominance (`act_app_lt_act_comp_of_crit_le`,
   `act_app_lt_act_comp_on_moved`)**:
   For any strong movers `g, a : Self ho` and any `x : Set.Iio o`, whenever `crit g ≤ x`,
   `(g · a)(x) < g(a(x))` holds strictly (a one-line consequence of `x < g(x)` and strict
   monotonicity of `g · a`). In particular, whenever `crit g ≤ crit a`, every `x ≥ crit (g · a)`
   satisfies `(g · a)(x) < g(a(x))`.
2. **Non-Coincidence and `Fin 2` Invariance under Pointwise Domination
   (`two_invariant_app_of_dom`, `two_invariant_app_vs_comp_{left,mid,inner_left,inner_right}_of_crit_le`)**:
   Whenever `crit (eval g) ≤ crit (eval a)` in one mover `z` (which transfers unconditionally to
   every strong mover `z'` by `RealizeQiUniversality.critical`), and, in both movers,
   `eval (g ∘ a) ≤ eval w₂` pointwise (with `codeShift (.app g a) ≠ codeShift w₂`),
   `¬ Coinc (g · a) w₂` holds in both `z` and `z'`, yielding all-`n` `Fin 2` pattern invariance
   for:
   - `{.app g a, .comp (.comp u g) a}` (`g · a` vs `(u ∘ g) ∘ a`),
   - `{.app g a, .comp (.comp g u) a}` (`g · a` vs `(g ∘ u) ∘ a`),
   - `{.app g a, .comp g (.comp u a)}` (`g · a` vs `g ∘ (u ∘ a)`),
   - `{.app g a, .comp g (.comp a u)}` (`g · a` vs `g ∘ (a ∘ u)`),
   - `{.app g a, .comp (compPow g k) a}` (`g · a` vs `g^{k+1} ∘ a`, all `k : ℕ`).
3. **Universal Substitution Critical-Point Law (`crit_le_crit_substCode`) & Zero-Hypothesis
   Families**:
   For **every** `w, c : Code`, `crit (eval w) ≤ crit (eval (substCode w c))` holds universally.
   Hence all five families above hold with **zero hypotheses** on `z, z', o, o', w, c, u, k`
   when `g = w` and `a = substCode w c`.
4. **Complementary Shielded Regime (`two_invariant_app_vs_comp_of_shielded`,
   `two_invariant_app_vs_comp_rightIter`; names and point 2 corrected when filed, N:integrate-gemini-11)**:
   Whenever `kappa (eval a) 1 < crit (eval g)` and `kappa (eval a) 1 < crit (eval h)` in one
   mover `z`, `{.app g a, .comp h a}` coincides at the named point `crit (eval a)`, yielding
   all-`n` `Fin 2` invariance (unconditionally for `{.app (rightIter a r₁) a,
   .comp (rightIter a r₂) a}` for all `r₁, r₂ ≥ 2`).
5. **Iterated Left-Application Closure (`appPrefixList`)**:
   All families above lift immediately under arbitrary iterated left-application prefixes
   `appPrefixList l`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppCompDominance

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverAppPrefixCancel GeminiRecoverSubThresholdDominance
open scoped Classical

universe u v

/-! ## Section 1. Pointwise Mover Dominance Laws -/

section MoverDominance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Every strong mover is inflationary: `x ≤ a x` for all `x : Set.Iio o`. -/
theorem self_le_act (a : Self ho) (x : Set.Iio o) : x ≤ (Alg).act a x := by
  by_cases h : x < (Alg).crit a
  · rw [(Alg).crit_fix a x h]
  · exact le_of_lt (act_gt_self_of_crit_le a (not_lt.mp h))

/-- **Universal Strict Application–Composition Inequality**:
    whenever `crit g ≤ x`, `(g · a)(x) < g(a(x))` holds strictly. -/
theorem act_app_lt_act_comp_of_crit_le (g a : Self ho) {x : Set.Iio o}
    (hx : (Alg).crit g ≤ x) :
    (Alg).act ((Alg).app g a) x < (Alg).act ((Cmp).comp g a) x := by
  have hlt : x < (Alg).act g x := act_gt_self_of_crit_le g hx
  calc (Alg).act ((Alg).app g a) x
      < (Alg).act ((Alg).app g a) ((Alg).act g x) := (Alg).act_strictMono ((Alg).app g a) hlt
    _ = (Alg).act g ((Alg).act a x) := (Alg).act_app g a x
    _ = (Alg).act ((Cmp).comp g a) x := ((Cmp).act_comp g a x).symm

/-- Whenever `crit g ≤ crit a`, every `x ≥ crit (g · a)` satisfies `(g · a)(x) < g(a(x))`. -/
theorem act_app_lt_act_comp_on_moved (g a : Self ho)
    (hcrit : (Alg).crit g ≤ (Alg).crit a) {x : Set.Iio o}
    (hx : (Alg).crit ((Alg).app g a) ≤ x) :
    (Alg).act ((Alg).app g a) x < (Alg).act ((Cmp).comp g a) x := by
  have hga : (Alg).crit g ≤ (Alg).crit ((Alg).app g a) := by
    rw [(Alg).crit_app]
    exact le_trans hcrit (self_le_act g ((Alg).crit a))
  exact act_app_lt_act_comp_of_crit_le g a (le_trans hga hx)

/-- Pointwise monotonicity of `compPow`: `g x ≤ (compPow g k) x` for all `k : ℕ`. -/
theorem act_le_act_eval_compPow (z : Self ho) (g : Code) (k : ℕ) (x : Set.Iio o) :
    (Alg).act (RealizeQiSource.eval Cmp z g) x ≤
      (Alg).act (RealizeQiSource.eval Cmp z (compPow g k)) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change (Alg).act (RealizeQiSource.eval Cmp z g) x ≤
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
        (RealizeQiSource.eval Cmp z (compPow g k))) x
    rw [(Cmp).act_comp]
    exact le_trans ih (self_le_act (RealizeQiSource.eval Cmp z g) _)

/-- **Universal Substitution Critical-Point Law**:
    for every `w, c : Code`, `crit (eval w) ≤ crit (eval (substCode w c))`. -/
theorem crit_le_crit_substCode (z : Self ho) (w : Code) :
    ∀ c : Code,
      (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
        (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c))
  | .gen => le_rfl
  | .app c₁ c₂ => by
    change (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
      (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z (substCode w c₁))
                            (RealizeQiSource.eval Cmp z (substCode w c₂)))
    rw [(Alg).crit_app]
    exact le_trans (crit_le_crit_substCode z w c₂)
      (self_le_act (RealizeQiSource.eval Cmp z (substCode w c₁)) _)
  | .comp c₁ c₂ => by
    change (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
      (Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z (substCode w c₁))
                             (RealizeQiSource.eval Cmp z (substCode w c₂)))
    rw [(Cmp).crit_comp]
    exact le_min (crit_le_crit_substCode z w c₁) (crit_le_crit_substCode z w c₂)

end MoverDominance

/-! ## Section 2. Non-Coincidence and All-`n` `Fin 2` Invariance Under `crit g ≤ crit a` -/

section NonCoincidence

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

private theorem substCode_gen_id : ∀ c : Code, substCode .gen c = c
  | .gen => rfl
  | .app a b => by simp only [substCode, substCode_gen_id a, substCode_gen_id b]
  | .comp a b => by simp only [substCode, substCode_gen_id a, substCode_gen_id b]

private theorem pairSep_of_codeShift_ne_local (z : Self ho) {w₁ w₂ : Code}
    (hshift : codeShift w₁ ≠ codeShift w₂) :
    (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (RealizeAbstractTables.gamma Alg z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (RealizeAbstractTables.gamma Alg z k) := by
  right; right
  have h := pairSep_of_codeShift_ne_base z .gen hshift
  rw [substCode_gen_id w₁, substCode_gen_id w₂] at h
  exact h

/-- Transfer of `crit (eval z w₁) ≤ crit (eval z w₂)` between arbitrary strong movers `z, z'`. -/
theorem crit_le_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hle : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤
           (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤
    (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  rw [RealizeQiUniversality.critical H z L w₁,
      RealizeQiUniversality.critical H z L w₂,
      (RealizeAbstractTables.strict Alg z).le_iff_le] at hle
  rw [RealizeQiUniversality.critical H z' L' w₁,
      RealizeQiUniversality.critical H z' L' w₂,
      (RealizeAbstractTables.strict Alg' z').le_iff_le]
  exact hle

/-- **Master Non-Coincidence Transfer**:
    if `codeShift (.app g a) ≠ codeShift w₂`, and in both `z` and `z'` we have
    `crit g ≤ crit a` and `∀ x, (g ∘ a) x ≤ w₂ x`, then `{.app g a, w₂}` has no coincidence
    in either mover, hence full all-`n` `Fin 2` pattern invariance. -/
theorem two_invariant_app_of_dom (z : Self ho) (z' : Self ho')
    {g a w₂ : Code}
    (hshift : codeShift (.app g a) ≠ codeShift w₂)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hdom : ∀ x : Set.Iio o,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp g a)) x ≤
      (Alg).act (RealizeQiSource.eval Cmp z w₂) x)
    (hdom' : ∀ x' : Set.Iio o',
      (Alg').act (RealizeQiSource.eval Cmp' z' (.comp g a)) x' ≤
      (Alg').act (RealizeQiSource.eval Cmp' z' w₂) x')
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, w₂} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, w₂} : Set Code) P := by
  have hcrit' := crit_le_transfer z z' g a hcrit
  refine (two_invariant_pair_iff_coinc z z' (.app g a) w₂
    (pairSep_of_codeShift_ne_local z hshift)).mpr ?_ P
  refine iff_of_false ?_ ?_
  · rintro ⟨x, hx, heq⟩
    have hlt := act_app_lt_act_comp_on_moved
      (RealizeQiSource.eval Cmp z g) (RealizeQiSource.eval Cmp z a) hcrit
      (le_trans (le_max_left _ _) hx)
    exact (ne_of_lt (lt_of_lt_of_le hlt (hdom x))) heq
  · rintro ⟨x', hx', heq'⟩
    have hlt' := act_app_lt_act_comp_on_moved
      (RealizeQiSource.eval Cmp' z' g) (RealizeQiSource.eval Cmp' z' a) hcrit'
      (le_trans (le_max_left _ _) hx')
    exact (ne_of_lt (lt_of_lt_of_le hlt' (hdom' x'))) heq'

/-- **Main Theorem 1a**: `{.app g a, .comp (.comp u g) a}` (`g · a` vs `(u ∘ g) ∘ a`) is
    `Fin 2`-invariant whenever `crit (eval g) ≤ crit (eval a)` in `z`. -/
theorem two_invariant_app_vs_comp_left_of_crit_le (z : Self ho) (z' : Self ho')
    (u g a : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp (.comp u g) a} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp (.comp u g) a} : Set Code) P := by
  refine two_invariant_app_of_dom z z' ?_ hcrit ?_ ?_ P
  · simp only [codeShift]; have := codeShift_pos u; have := codeShift_pos g; omega
  · intro x
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
      (RealizeQiSource.eval Cmp z a)) x ≤
      (Alg).act ((Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z u)
        (RealizeQiSource.eval Cmp z g)) (RealizeQiSource.eval Cmp z a)) x
    rw [(Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp]
    exact self_le_act (RealizeQiSource.eval Cmp z u) _
  · intro x'
    change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
      (RealizeQiSource.eval Cmp' z' a)) x' ≤
      (Alg').act ((Cmp').comp ((Cmp').comp (RealizeQiSource.eval Cmp' z' u)
        (RealizeQiSource.eval Cmp' z' g)) (RealizeQiSource.eval Cmp' z' a)) x'
    rw [(Cmp').act_comp, (Cmp').act_comp, (Cmp').act_comp]
    exact self_le_act (RealizeQiSource.eval Cmp' z' u) _

/-- **Main Theorem 1b**: `{.app g a, .comp (.comp g u) a}` (`g · a` vs `(g ∘ u) ∘ a`) is
    `Fin 2`-invariant whenever `crit (eval g) ≤ crit (eval a)` in `z`. -/
theorem two_invariant_app_vs_comp_mid_of_crit_le (z : Self ho) (z' : Self ho')
    (u g a : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp (.comp g u) a} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp (.comp g u) a} : Set Code) P := by
  refine two_invariant_app_of_dom z z' ?_ hcrit ?_ ?_ P
  · simp only [codeShift]; have := codeShift_pos u; have := codeShift_pos g; omega
  · intro x
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
      (RealizeQiSource.eval Cmp z a)) x ≤
      (Alg).act ((Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z g)
        (RealizeQiSource.eval Cmp z u)) (RealizeQiSource.eval Cmp z a)) x
    rw [(Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp]
    exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z g)).monotone
      (self_le_act (RealizeQiSource.eval Cmp z u) _)
  · intro x'
    change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
      (RealizeQiSource.eval Cmp' z' a)) x' ≤
      (Alg').act ((Cmp').comp ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
        (RealizeQiSource.eval Cmp' z' u)) (RealizeQiSource.eval Cmp' z' a)) x'
    rw [(Cmp').act_comp, (Cmp').act_comp, (Cmp').act_comp]
    exact ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' g)).monotone
      (self_le_act (RealizeQiSource.eval Cmp' z' u) _)

/-- **Main Theorem 1c**: `{.app g a, .comp g (.comp u a)}` (`g · a` vs `g ∘ (u ∘ a)`) is
    `Fin 2`-invariant whenever `crit (eval g) ≤ crit (eval a)` in `z`. -/
theorem two_invariant_app_vs_comp_inner_left_of_crit_le (z : Self ho) (z' : Self ho')
    (u g a : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp g (.comp u a)} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp g (.comp u a)} : Set Code) P := by
  refine two_invariant_app_of_dom z z' ?_ hcrit ?_ ?_ P
  · simp only [codeShift]; have := codeShift_pos u; have := codeShift_pos g; omega
  · intro x
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
      (RealizeQiSource.eval Cmp z a)) x ≤
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
        ((Cmp).comp (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z a))) x
    rw [(Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp]
    exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z g)).monotone
      (self_le_act (RealizeQiSource.eval Cmp z u) _)
  · intro x'
    change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
      (RealizeQiSource.eval Cmp' z' a)) x' ≤
      (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' u) (RealizeQiSource.eval Cmp' z' a))) x'
    rw [(Cmp').act_comp, (Cmp').act_comp, (Cmp').act_comp]
    exact ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' g)).monotone
      (self_le_act (RealizeQiSource.eval Cmp' z' u) _)

/-- **Main Theorem 1d**: `{.app g a, .comp g (.comp a u)}` (`g · a` vs `g ∘ (a ∘ u)`) is
    `Fin 2`-invariant whenever `crit (eval g) ≤ crit (eval a)` in `z`. -/
theorem two_invariant_app_vs_comp_inner_right_of_crit_le (z : Self ho) (z' : Self ho')
    (u g a : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp g (.comp a u)} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp g (.comp a u)} : Set Code) P := by
  refine two_invariant_app_of_dom z z' ?_ hcrit ?_ ?_ P
  · simp only [codeShift]; have := codeShift_pos u; have := codeShift_pos g; omega
  · intro x
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
      (RealizeQiSource.eval Cmp z a)) x ≤
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
        ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z u))) x
    rw [(Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp]
    exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z g)).monotone
      (((Alg).act_strictMono (RealizeQiSource.eval Cmp z a)).monotone
        (self_le_act (RealizeQiSource.eval Cmp z u) x))
  · intro x'
    change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
      (RealizeQiSource.eval Cmp' z' a)) x' ≤
      (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' u))) x'
    rw [(Cmp').act_comp, (Cmp').act_comp, (Cmp').act_comp]
    exact ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' g)).monotone
      (((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' a)).monotone
        (self_le_act (RealizeQiSource.eval Cmp' z' u) x'))

/-- **Main Theorem 1e**: `{.app g a, .comp (compPow g k) a}` (`g · a` vs `g^{k+1} ∘ a`, all `k`)
    is `Fin 2`-invariant whenever `crit (eval g) ≤ crit (eval a)` in `z`. -/
theorem two_invariant_app_vs_compPow_of_crit_le (z : Self ho) (z' : Self ho')
    (g a : Code) (k : ℕ)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z g) ≤
             (Alg).crit (RealizeQiSource.eval Cmp z a))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp (compPow g k) a} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp (compPow g k) a} : Set Code) P := by
  refine two_invariant_app_of_dom z z' ?_ hcrit ?_ ?_ P
  · simp only [codeShift, codeShift_compPow]
    have hg := codeShift_pos g
    nlinarith
  · intro x
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z g)
      (RealizeQiSource.eval Cmp z a)) x ≤
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z (compPow g k))
        (RealizeQiSource.eval Cmp z a)) x
    rw [(Cmp).act_comp, (Cmp).act_comp]
    exact act_le_act_eval_compPow z g k _
  · intro x'
    change (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' g)
      (RealizeQiSource.eval Cmp' z' a)) x' ≤
      (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' (compPow g k))
        (RealizeQiSource.eval Cmp' z' a)) x'
    rw [(Cmp').act_comp, (Cmp').act_comp]
    exact act_le_act_eval_compPow z' g k _

/-! ### Zero-Hypothesis Substitution Corollaries (`a = substCode w c`) -/

theorem two_invariant_subst_app_vs_comp_left (z : Self ho) (z' : Self ho')
    (u w c : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w (substCode w c), .comp (.comp u w) (substCode w c)} : Set Code) P ↔
    Observes Cmp' z' ({.app w (substCode w c), .comp (.comp u w) (substCode w c)} : Set Code) P :=
  two_invariant_app_vs_comp_left_of_crit_le z z' u w (substCode w c)
    (crit_le_crit_substCode z w c) P

theorem two_invariant_subst_app_vs_comp_mid (z : Self ho) (z' : Self ho')
    (u w c : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w (substCode w c), .comp (.comp w u) (substCode w c)} : Set Code) P ↔
    Observes Cmp' z' ({.app w (substCode w c), .comp (.comp w u) (substCode w c)} : Set Code) P :=
  two_invariant_app_vs_comp_mid_of_crit_le z z' u w (substCode w c)
    (crit_le_crit_substCode z w c) P

theorem two_invariant_subst_app_vs_comp_inner_left (z : Self ho) (z' : Self ho')
    (u w c : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w (substCode w c), .comp w (.comp u (substCode w c))} : Set Code) P ↔
    Observes Cmp' z' ({.app w (substCode w c), .comp w (.comp u (substCode w c))} : Set Code) P :=
  two_invariant_app_vs_comp_inner_left_of_crit_le z z' u w (substCode w c)
    (crit_le_crit_substCode z w c) P

theorem two_invariant_subst_app_vs_comp_inner_right (z : Self ho) (z' : Self ho')
    (u w c : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w (substCode w c), .comp w (.comp (substCode w c) u)} : Set Code) P ↔
    Observes Cmp' z' ({.app w (substCode w c), .comp w (.comp (substCode w c) u)} : Set Code) P :=
  two_invariant_app_vs_comp_inner_right_of_crit_le z z' u w (substCode w c)
    (crit_le_crit_substCode z w c) P

theorem two_invariant_subst_app_vs_compPow (z : Self ho) (z' : Self ho')
    (w c : Code) (k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w (substCode w c), .comp (compPow w k) (substCode w c)} : Set Code) P ↔
    Observes Cmp' z' ({.app w (substCode w c), .comp (compPow w k) (substCode w c)} : Set Code) P :=
  two_invariant_app_vs_compPow_of_crit_le z z' w (substCode w c) k
    (crit_le_crit_substCode z w c) P

end NonCoincidence

/-! ## Section 3. Complementary Shielded Regime (`kappa a 1 < min (crit g) (crit h)`) -/

section ShieldedCoincidence

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- In any strong mover `z₀`, if `kappa a 1 < crit g` and `kappa a 1 < crit h`, then
    `.app g a` and `.comp h a` coincide at `crit a`. -/
private theorem coinc_app_comp_of_shielded {o₀ : Ordinal.{u}} {ho₀ : IsSuccPrelimit o₀}
    (z₀ : Self ho₀) {g h a : Code}
    (hg : kappa (universeAlgebra ho₀) (RealizeQiSource.eval (universeComp ho₀) z₀ a) 1 <
          (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ g))
    (hh : kappa (universeAlgebra ho₀) (RealizeQiSource.eval (universeComp ho₀) z₀ a) 1 <
          (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ h)) :
    ∃ x : Set.Iio o₀,
      max ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ (.app g a)))
          ((universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ (.comp h a))) ≤ x ∧
      (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ (.app g a)) x =
        (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ (.comp h a)) x := by
  let A := universeAlgebra ho₀
  let C := universeComp ho₀
  let ga := RealizeQiSource.eval C z₀ a
  let gg := RealizeQiSource.eval C z₀ g
  let gh := RealizeQiSource.eval C z₀ h
  have hca_lt_k1 : A.crit ga < kappa A ga 1 := A.crit_lt ga
  have hca_lt_g : A.crit ga < A.crit gg := lt_trans hca_lt_k1 hg
  have hca_lt_h : A.crit ga < A.crit gh := lt_trans hca_lt_k1 hh
  refine ⟨A.crit ga, ?_, ?_⟩
  · have h1 : A.crit (RealizeQiSource.eval C z₀ (.app g a)) = A.crit ga := by
      change A.crit (A.app gg ga) = A.crit ga
      rw [A.crit_app]
      exact A.crit_fix gg _ hca_lt_g
    have h2 : A.crit (RealizeQiSource.eval C z₀ (.comp h a)) = A.crit ga := by
      change A.crit (C.comp gh ga) = A.crit ga
      rw [C.crit_comp]
      exact min_eq_right (le_of_lt hca_lt_h)
    rw [h1, h2, max_self]
  · have hg_fix : A.act gg (A.crit ga) = A.crit ga := A.crit_fix gg _ hca_lt_g
    have h1 : A.act (RealizeQiSource.eval C z₀ (.app g a)) (A.crit ga) = kappa A ga 1 := by
      change A.act (A.app gg ga) (A.crit ga) = kappa A ga 1
      rw [← hg_fix, A.act_app gg ga (A.crit ga)]
      exact A.crit_fix gg (kappa A ga 1) hg
    have h2 : A.act (RealizeQiSource.eval C z₀ (.comp h a)) (A.crit ga) = kappa A ga 1 := by
      change A.act (C.comp gh ga) (A.crit ga) = kappa A ga 1
      rw [C.act_comp gh ga (A.crit ga)]
      exact A.crit_fix gh (kappa A ga 1) hh
    exact h1.trans h2.symm

/-- Transfer of `kappa (eval z a) 1 < crit (eval z w)` between arbitrary strong movers `z, z'`. -/
private theorem kappa_one_lt_crit_transfer (z : Self ho) (z' : Self ho') (a w : Code)
    (hlt : kappa Alg (RealizeQiSource.eval Cmp z a) 1 <
           (Alg).crit (RealizeQiSource.eval Cmp z w)) :
    kappa Alg' (RealizeQiSource.eval Cmp' z' a) 1 <
    (Alg').crit (RealizeQiSource.eval Cmp' z' w) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have h1 : kappa Alg (RealizeQiSource.eval Cmp z a) 1 =
      (Alg).crit (RealizeQiSource.eval Cmp z (rightIter a 1)) :=
    (crit_eval_rightIter Cmp z a 1).symm
  have h1' : kappa Alg' (RealizeQiSource.eval Cmp' z' a) 1 =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (rightIter a 1)) :=
    (crit_eval_rightIter Cmp' z' a 1).symm
  rw [h1, RealizeQiUniversality.critical H z L (rightIter a 1),
      RealizeQiUniversality.critical H z L w,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt] at hlt
  rw [h1', RealizeQiUniversality.critical H z' L' (rightIter a 1),
      RealizeQiUniversality.critical H z' L' w,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]
  exact hlt

/-- **Main Theorem 2 (Shielded `{.app g a, .comp h a}` All-`n` `Fin 2` Invariance)**:
    whenever `kappa (eval a) 1 < crit (eval g)` and `kappa (eval a) 1 < crit (eval h)` in one
    mover `z`, `{.app g a, .comp h a}` coincides at `crit a` in every strong mover, yielding
    all-`n` `Fin 2` pattern invariance. -/
theorem two_invariant_app_vs_comp_of_shielded (z : Self ho) (z' : Self ho')
    {g h a : Code}
    (hg : kappa Alg (RealizeQiSource.eval Cmp z a) 1 < (Alg).crit (RealizeQiSource.eval Cmp z g))
    (hh : kappa Alg (RealizeQiSource.eval Cmp z a) 1 < (Alg).crit (RealizeQiSource.eval Cmp z h))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app g a, .comp h a} : Set Code) P ↔
    Observes Cmp' z' ({.app g a, .comp h a} : Set Code) P := by
  have hshift : codeShift (.app g a) ≠ codeShift (.comp h a) := by
    simp only [codeShift]; have := codeShift_pos h; omega
  have hg' := kappa_one_lt_crit_transfer z z' a g hg
  have hh' := kappa_one_lt_crit_transfer z z' a h hh
  refine (two_invariant_pair_iff_coinc z z' (.app g a) (.comp h a)
    (pairSep_of_codeShift_ne_local z hshift)).mpr ?_ P
  exact iff_of_true (coinc_app_comp_of_shielded z hg hh) (coinc_app_comp_of_shielded z' hg' hh')

/-- **Corollary 2a (Unconditional `{.app (rightIter a r₁) a, .comp (rightIter a r₂) a}`
    for all `r₁, r₂ ≥ 2`)**. -/
theorem two_invariant_app_vs_comp_rightIter (z : Self ho) (z' : Self ho')
    (a : Code) {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app (rightIter a r₁) a, .comp (rightIter a r₂) a} : Set Code) P ↔
    Observes Cmp' z' ({.app (rightIter a r₁) a, .comp (rightIter a r₂) a} : Set Code) P := by
  refine two_invariant_app_vs_comp_of_shielded z z' ?_ ?_ P
  · rw [crit_eval_rightIter Cmp z a r₁]
    exact GeminiRecoverCompCoinc.kappa_strictMono (RealizeQiSource.eval Cmp z a) (by omega)
  · rw [crit_eval_rightIter Cmp z a r₂]
    exact GeminiRecoverCompCoinc.kappa_strictMono (RealizeQiSource.eval Cmp z a) (by omega)

end ShieldedCoincidence

/-! ## Section 4. Iterated Left-Application Prefix Closure (`appPrefixList`) -/

section PrefixClosure

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'

theorem two_invariant_appPrefixList_subst_app_vs_comp_left (z : Self ho) (z' : Self ho')
    (l : List Code) (u w c : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (.app w (substCode w c)),
                     appPrefixList l (.comp (.comp u w) (substCode w c))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (.app w (substCode w c)),
                       appPrefixList l (.comp (.comp u w) (substCode w c))} : Set Code) P :=
  (recover_appPrefixList_pair_iff z z' l
    (.app w (substCode w c)) (.comp (.comp u w) (substCode w c))).mpr
    (two_invariant_subst_app_vs_comp_left z z' u w c) P

theorem two_invariant_appPrefixList_app_vs_comp_rightIter (z : Self ho) (z' : Self ho')
    (l : List Code) (a : Code) {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (.app (rightIter a r₁) a),
                     appPrefixList l (.comp (rightIter a r₂) a)} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (.app (rightIter a r₁) a),
                       appPrefixList l (.comp (rightIter a r₂) a)} : Set Code) P :=
  (recover_appPrefixList_pair_iff z z' l
    (.app (rightIter a r₁) a) (.comp (rightIter a r₂) a)).mpr
    (two_invariant_app_vs_comp_rightIter z z' a hr₁ hr₂) P

end PrefixClosure

#print axioms self_le_act
#print axioms act_app_lt_act_comp_of_crit_le
#print axioms act_app_lt_act_comp_on_moved
#print axioms crit_le_crit_substCode
#print axioms two_invariant_app_of_dom
#print axioms two_invariant_app_vs_comp_left_of_crit_le
#print axioms two_invariant_app_vs_comp_mid_of_crit_le
#print axioms two_invariant_app_vs_comp_inner_left_of_crit_le
#print axioms two_invariant_app_vs_comp_inner_right_of_crit_le
#print axioms two_invariant_app_vs_compPow_of_crit_le
#print axioms two_invariant_subst_app_vs_comp_left
#print axioms two_invariant_subst_app_vs_comp_mid
#print axioms two_invariant_subst_app_vs_comp_inner_left
#print axioms two_invariant_subst_app_vs_comp_inner_right
#print axioms two_invariant_subst_app_vs_compPow
#print axioms two_invariant_app_vs_comp_of_shielded
#print axioms two_invariant_app_vs_comp_rightIter
#print axioms two_invariant_appPrefixList_subst_app_vs_comp_left
#print axioms two_invariant_appPrefixList_app_vs_comp_rightIter

end LogicUnity.CrossRepo.GeminiRecoverAppCompDominance
