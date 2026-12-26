import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Right-Composition `PairSep` Pullback, Commutator Collapse vs. Separation,
# and Unconditional All-`n` `Fin 2` Invariance for Equal-Shift Right-Composed Pairs

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`) with general, stage-independent (`∀ n`), `Leveled`-free algebraic laws
for strong movers at arbitrary limit ranks `o, o'`:

1. **Right-Composition Non-Cancellation & Exact Braid-Commutator Collapse**:
   - `comp_right_not_cancel`: for every strong mover `b : Self ho`, `b · b ≠ b` yet
     `(b · b) ∘ b = b ∘ b` (contrasting with left-composition injectivity).
   - `comp_right_comm_app_self_lhs` / `comp_right_comm_app_self_rhs`:
     `((u ∘ (u · w)) ∘ u) = u ∘ (u ∘ w)` and `(((u · w) ∘ u) ∘ u) = u ∘ (w ∘ u)` identically
     as `Self ho` for all `u, w : Self ho`.
   - `comp_right_comm_app_compPow_collapse`: for every `u : Self ho` and `k : ℕ`,
     `u ∘ (u · u^{k+1}) ≠ (u · u^{k+1}) ∘ u` (their critical points differ: `crit u < u(crit u)`),
     yet right-composing by `u` collapses the commutator to exact equality
     `((u ∘ (u · u^{k+1})) ∘ u) = (((u · u^{k+1}) ∘ u) ∘ u)`.
2. **Right-Composition `PairSep` Pullback Laws** (header corrected when filed, N:integrate-gemini-12: the theorems are named
   `exists_gamma_ne_comp_right_of_*`, `crit_comp_right_ne_of_min_crit_lt` and `exists_gamma_ne_compPrefixList`):
   - `exists_gamma_ne_comp_right_of_exists_kappa_ne`: orbit disagreement `w₁(κ_{r+1}(b)) ≠ w₂(κ_{r+1}(b))`
     discharges `PairSep z (.comp w₁ b) (.comp w₂ b)` at the named point `κ_r(b) = γ k`.
   - `exists_gamma_ne_comp_right_of_exists_lt_crit_ne`: sub-critical disagreement `γ k < crit b` with
     `w₁(γ k) ≠ w₂(γ k)` discharges `PairSep z (.comp w₁ b) (.comp w₂ b)`.
   - `exists_gamma_ne_comp_right_of_kappa_in_band`: if `min (crit w₁) (crit w₂) ≤ κ_{r+1}(b) < max (crit w₁) (crit w₂)`,
     then `PairSep z (.comp w₁ b) (.comp w₂ b)` holds.
   - `crit_comp_right_ne_of_min_crit_lt`: if `crit w₁ ≠ crit w₂` and `min (crit w₁) (crit w₂) < crit b`,
     then `crit (w₁ ∘ b) ≠ crit (w₂ ∘ b)`.
   - `exists_gamma_ne_compPrefixList`: outer `compPrefixList l` preserves named `γ`-separation and equality.
3. **Right-Context Commutator Separation & Unconditional All-`n` `Fin 2` Invariance**:
   - `two_invariant_comp_right_of_codeShift_eq_of_exists_kappa_ne` (plus `lt_crit`, `kappa_in_band`,
     `min_crit_lt`, and arbitrary outer `appPrefixList` / `compPrefixList` lifts).
   - `two_invariant_comp_right_comm_of_kappa_jump`: settles `{(u ∘ v) ∘ d, (v ∘ u) ∘ d}` whenever
     `∃ r, κ_{r+1}(d) < crit v ≤ u(κ_{r+1}(d))` (even when `crit d < min (crit u) (crit v)`).
   - `two_invariant_comp_right_comm_self_of_act_crit_lt`: settles `{(u ∘ v) ∘ u, (v ∘ u) ∘ u}`
     whenever `u(crit u) < crit v`.
   - `two_invariant_comp_right_comm_app_self_of_crit_ne`: settles `{(u ∘ (u · w)) ∘ u, ((u · w) ∘ u) ∘ u}`
     whenever `crit u ≠ crit w`.
   - Zero-hypothesis unconditional families:
     * `{(u ∘ (u · compPowCode u k)) ∘ u, ((u · compPowCode u k) ∘ u) ∘ u}` (exact collapse),
     * `{(u ∘ (u · (u · v))) ∘ u, ((u · (u · v)) ∘ u) ∘ u}` and
       `{(u ∘ (u · rightAppCode u v (r + 1))) ∘ u, ((u · rightAppCode u v (r + 1)) ∘ u) ∘ u}`
       (exact separation).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverRightCompSep

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverKappaShiftCoinc GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Prefix-List Composition Helpers & Shift Preservation -/

/-- Left-nested composition prefix `a₁ ∘ (a₂ ∘ … (aₘ ∘ w))`. -/
def compPrefixList (l : List Code) (w : Code) : Code :=
  l.foldr Code.comp w

theorem codeShift_compPrefixList (l : List Code) (w : Code) :
    codeShift (compPrefixList l w) =
      (l.map codeShift).sum + codeShift w := by
  induction l with
  | nil => simp [compPrefixList]
  | cons a rest ih =>
    change codeShift (.comp a (compPrefixList rest w)) = _
    simp only [codeShift, List.map_cons, List.sum_cons, ih]
    omega

theorem codeShift_compPrefixList_eq (l : List Code) {w₁ w₂ : Code}
    (h : codeShift w₁ = codeShift w₂) :
    codeShift (compPrefixList l w₁) = codeShift (compPrefixList l w₂) := by
  rw [codeShift_compPrefixList, codeShift_compPrefixList, h]

/-! ## Section 2. Non-Cancellation of Right-Composition & Braid-Commutator Collapse -/

section MoverAlgebra

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

private theorem act_gt_self_of_crit_le (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    x < (Alg).act g x :=
  (crit_le_iff_lt_act g x).mp hx

private theorem kappa_strictMono_local (g : Self ho) : StrictMono (kappa Alg g) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have hge : (Alg).crit g ≤ kappa Alg g n := by
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (act_gt_self_of_crit_le g ih).le
  exact act_gt_self_of_crit_le g hge

private theorem exists_kappa_lt_crit_le_act_local (a b : Self ho)
    (hlt : (Alg).crit a < (Alg).crit b) :
    ∃ r : ℕ, kappa Alg a r < (Alg).crit b ∧ (Alg).crit b ≤ kappa Alg a (r + 1) := by
  have hcof : ∃ n : ℕ, (Alg).crit b ≤ kappa Alg a n := by
    obtain ⟨n, hn⟩ := orbit_cofinal a ((Alg).crit b)
    exact ⟨n, hn.le⟩
  let n := Nat.find hcof
  have hn_ge : (Alg).crit b ≤ kappa Alg a n := Nat.find_spec hcof
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0'] at hn_ge
    exact not_lt_of_ge hn_ge hlt
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt_n : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
    exact lt_of_not_ge (Nat.find_min hcof hlt_n)
  · rwa [Nat.sub_add_cancel hn_pos]

/-- **Right-Composition Non-Cancellation**:
for every strong mover `b : Self ho`, `b · b ≠ b` yet `(b · b) ∘ b = b ∘ b`. -/
theorem comp_right_not_cancel (b : Self ho) :
    (Alg).app b b ≠ b ∧ (Cmp).comp ((Alg).app b b) b = (Cmp).comp b b := by
  refine ⟨?_, ((universeLaws ho).braid b b).symm⟩
  intro heq
  have hcrit := congrArg (Alg).crit heq
  rw [(Alg).crit_app] at hcrit
  exact (Alg).crit_lt b |>.ne' hcrit

/-- **Exact Braid-Commutator Left-Hand Side**:
`((u ∘ (u · w)) ∘ u) = u ∘ (u ∘ w)` as `Self ho`. -/
theorem comp_right_comm_app_self_lhs (u w : Self ho) :
    (Cmp).comp ((Cmp).comp u ((Alg).app u w)) u = (Cmp).comp u ((Cmp).comp u w) := by
  rw [(universeLaws ho).assoc, ← (universeLaws ho).braid]

/-- **Exact Braid-Commutator Right-Hand Side**:
`(((u · w) ∘ u) ∘ u) = u ∘ (w ∘ u)` as `Self ho`. -/
theorem comp_right_comm_app_self_rhs (u w : Self ho) :
    (Cmp).comp ((Cmp).comp ((Alg).app u w) u) u = (Cmp).comp u ((Cmp).comp w u) := by
  rw [← (universeLaws ho).braid, (universeLaws ho).assoc]

/-- `u` commutes with every composition power `compPowMover u k`. -/
theorem comp_comm_compPowMover (u : Self ho) :
    ∀ k : ℕ, (Cmp).comp u (compPowMover u k) = (Cmp).comp (compPowMover u k) u
  | 0 => rfl
  | k + 1 => by
    change (Cmp).comp u ((Cmp).comp u (compPowMover u k)) =
      (Cmp).comp ((Cmp).comp u (compPowMover u k)) u
    rw [(universeLaws ho).assoc, ← comp_comm_compPowMover u k]

/-- **Exact Commutator Collapse Witness**:
for every strong mover `u : Self ho` and every `k : ℕ`, `u` and `u · u^{k+1}` have distinct
critical points and do not commute (`u ∘ (u · u^{k+1}) ≠ (u · u^{k+1}) ∘ u`), yet
right-composing both sides by `u` collapses them to the exact same strong mover. -/
theorem comp_right_comm_app_compPow_collapse (u : Self ho) (k : ℕ) :
    let v := (Alg).app u (compPowMover u k)
    (Alg).crit u < (Alg).crit v ∧
    (Cmp).comp u v ≠ (Cmp).comp v u ∧
    (Cmp).comp ((Cmp).comp u v) u = (Cmp).comp ((Cmp).comp v u) u := by
  intro v
  have hcrit_pow : (Alg).crit (compPowMover u k) = (Alg).crit u := by
    induction k with
    | zero => rfl
    | succ m ih =>
      change (Alg).crit ((Cmp).comp u (compPowMover u m)) = (Alg).crit u
      rw [crit_comp_eq_min, ih, min_self]
  have hcrit_v : (Alg).crit v = (Alg).act u ((Alg).crit u) := by
    change (Alg).crit ((Alg).app u (compPowMover u k)) = _
    rw [(Alg).crit_app, hcrit_pow]
  have hlt_crit : (Alg).crit u < (Alg).crit v := by
    rw [hcrit_v]
    exact (Alg).crit_lt u
  have hne : (Cmp).comp u v ≠ (Cmp).comp v u := by
    intro heq
    have hact := congrArg (fun m : Self ho => (Alg).act m ((Alg).crit u)) heq
    rw [(Cmp).act_comp, (Cmp).act_comp] at hact
    have hv_fix : (Alg).act v ((Alg).crit u) = (Alg).crit u :=
      (RoadRecover.fixed_iff v _).mpr hlt_crit
    rw [hv_fix] at hact
    have hv_move : (Alg).act u ((Alg).crit u) < (Alg).act v ((Alg).act u ((Alg).crit u)) :=
      act_gt_self_of_crit_le v (le_of_eq hcrit_v)
    exact hv_move.ne hact
  have hcollapse : (Cmp).comp ((Cmp).comp u v) u = (Cmp).comp ((Cmp).comp v u) u := by
    rw [comp_right_comm_app_self_lhs, comp_right_comm_app_self_rhs, comp_comm_compPowMover]
  exact ⟨hlt_crit, hne, hcollapse⟩

/-- Distinct-critical-point movers `a, b` with `crit a < crit b` have strictly ordered
commutator images at a `kappa`-orbit point of `a`. -/
theorem comp_comm_lt_at_kappa (a b : Self ho) (hab : (Alg).crit a < (Alg).crit b) :
    ∃ r : ℕ, kappa Alg a r < (Alg).crit b ∧
      (Alg).act ((Cmp).comp a b) (kappa Alg a r) <
        (Alg).act ((Cmp).comp b a) (kappa Alg a r) := by
  obtain ⟨r, hr_lt, hr_ge⟩ := exists_kappa_lt_crit_le_act_local a b hab
  refine ⟨r, hr_lt, ?_⟩
  rw [(Cmp).act_comp, (Cmp).act_comp]
  have hb_fix : (Alg).act b (kappa Alg a r) = kappa Alg a r :=
    (RoadRecover.fixed_iff b _).mpr hr_lt
  rw [hb_fix]
  exact act_gt_self_of_crit_le b hr_ge

/-- Right-context commutator separation when `κ_{r+1}(d) < crit v ≤ u(κ_{r+1}(d))`. -/
theorem comp_right_comm_lt_of_kappa_jump (u v d : Self ho) (r : ℕ)
    (hlt : kappa Alg d (r + 1) < (Alg).crit v)
    (hge : (Alg).crit v ≤ (Alg).act u (kappa Alg d (r + 1))) :
    (Alg).act ((Cmp).comp ((Cmp).comp u v) d) (kappa Alg d r) <
      (Alg).act ((Cmp).comp ((Cmp).comp v u) d) (kappa Alg d r) := by
  rw [(Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp, (Cmp).act_comp]
  change (Alg).act u ((Alg).act v (kappa Alg d (r + 1))) <
    (Alg).act v ((Alg).act u (kappa Alg d (r + 1)))
  have hv_fix : (Alg).act v (kappa Alg d (r + 1)) = kappa Alg d (r + 1) :=
    (RoadRecover.fixed_iff v _).mpr hlt
  rw [hv_fix]
  exact act_gt_self_of_crit_le v hge

/-- Self-right-context commutator separation whenever `u(crit u) < crit v`:
there is `r : ℕ` with `((u ∘ v) ∘ u)(κ_r(u)) < ((v ∘ u) ∘ u)(κ_r(u))`. -/
theorem comp_right_comm_self_lt_of_act_crit_lt (u v : Self ho)
    (hlt : (Alg).act u ((Alg).crit u) < (Alg).crit v) :
    ∃ r : ℕ,
      (Alg).act ((Cmp).comp ((Cmp).comp u v) u) (kappa Alg u r) <
        (Alg).act ((Cmp).comp ((Cmp).comp v u) u) (kappa Alg u r) := by
  have hcu_lt : (Alg).crit u < (Alg).crit v := ((Alg).crit_lt u).trans hlt
  obtain ⟨m, hm_lt, hm_ge⟩ := exists_kappa_lt_crit_le_act_local u v hcu_lt
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0'] at hm_ge
    exact not_lt_of_ge hm_ge hlt
  refine ⟨m - 1, ?_⟩
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  exact comp_right_comm_lt_of_kappa_jump u v u (m - 1) (by rwa [hsub]) (by rwa [hsub])

end MoverAlgebra

/-! ## Section 3. Right-Composition `PairSep` Pullback Laws -/

section PairSepLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- Every `kappa`-orbit point `kappa Alg (eval Cmp z b) r` is a named critical point `γ z k`. -/
theorem exists_gamma_eq_kappa (z : Self ho) (b : Code) (r : ℕ) :
    ∃ k : ℕ, γ z k = kappa Alg (RealizeQiSource.eval Cmp z b) r := by
  have H := levelled z
  have L := universeLaws ho
  refine ⟨RealizeQiComparison.index H (rightIter b r), ?_⟩
  rw [← RealizeQiUniversality.critical H z L (rightIter b r)]
  exact crit_eval_rightIter Cmp z b r

/-- **Right-Composition `PairSep` Pullback from `κ(b)`-Orbit Disagreement**:
if `w₁` and `w₂` disagree at `kappa (eval z b) (r + 1)` for some `r : ℕ`, then
`w₁ ∘ b` and `w₂ ∘ b` disagree at a named critical point `γ z k`. -/
theorem exists_gamma_ne_comp_right_of_exists_kappa_ne (z : Self ho) (w₁ w₂ b : Code)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1))) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k) := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨k, hk⟩ := exists_gamma_eq_kappa z b r
  refine ⟨k, ?_⟩
  rw [hk]
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z b))
      (kappa Alg (RealizeQiSource.eval Cmp z b) r) ≠
    (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w₂) (RealizeQiSource.eval Cmp z b))
      (kappa Alg (RealizeQiSource.eval Cmp z b) r)
  rw [(Cmp).act_comp, (Cmp).act_comp]
  exact hr

/-- **Right-Composition `PairSep` Pullback from Sub-Critical Disagreement**:
if `w₁` and `w₂` disagree at some `γ z k < crit (eval z b)`, then `w₁ ∘ b` and `w₂ ∘ b`
disagree at that same `γ z k`. -/
theorem exists_gamma_ne_comp_right_of_exists_lt_crit_ne (z : Self ho) (w₁ w₂ b : Code)
    (hne : ∃ k : ℕ,
      γ z k < (Alg).crit (RealizeQiSource.eval Cmp z b) ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k) := by
  obtain ⟨k, hlt, hne_k⟩ := hne
  refine ⟨k, ?_⟩
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z b)) (γ z k) ≠
    (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w₂) (RealizeQiSource.eval Cmp z b)) (γ z k)
  rw [(Cmp).act_comp, (Cmp).act_comp,
      (RoadRecover.fixed_iff (RealizeQiSource.eval Cmp z b) (γ z k)).mpr hlt]
  exact hne_k

/-- **Right-Composition `PairSep` Pullback from `κ(b)`-Band Separation**:
if some `κ_{r+1}(b)` lies in `[min (crit w₁) (crit w₂), max (crit w₁) (crit w₂))`,
then `w₁ ∘ b` and `w₂ ∘ b` disagree at a named `γ z k`. -/
theorem exists_gamma_ne_comp_right_of_kappa_in_band (z : Self ho) (w₁ w₂ b : Code)
    (hband : ∃ r : ℕ,
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
        kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1) ∧
      kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1) <
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂))) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k) := by
  obtain ⟨r, hle, hlt⟩ := hband
  apply exists_gamma_ne_comp_right_of_exists_kappa_ne z w₁ w₂ b
  refine ⟨r, ?_⟩
  let g₁ := RealizeQiSource.eval Cmp z w₁
  let g₂ := RealizeQiSource.eval Cmp z w₂
  let y := kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)
  rcases le_total ((Alg).crit g₁) ((Alg).crit g₂) with h12 | h21
  · have hge1 : (Alg).crit g₁ ≤ y := by
      have := hle; rw [min_eq_left h12] at this; exact this
    have hlt2 : y < (Alg).crit g₂ := by
      have := hlt; rw [max_eq_right h12] at this; exact this
    have hm1 : y < (Alg).act g₁ y := act_gt_self_of_crit_le g₁ hge1
    have hf2 : (Alg).act g₂ y = y := (RoadRecover.fixed_iff g₂ y).mpr hlt2
    rw [hf2]
    exact hm1.ne'
  · have hge2 : (Alg).crit g₂ ≤ y := by
      have := hle; rw [min_eq_right h21] at this; exact this
    have hlt1 : y < (Alg).crit g₁ := by
      have := hlt; rw [max_eq_left h21] at this; exact this
    have hm2 : y < (Alg).act g₂ y := act_gt_self_of_crit_le g₂ hge2
    have hf1 : (Alg).act g₁ y = y := (RoadRecover.fixed_iff g₁ y).mpr hlt1
    rw [hf1]
    exact hm2.ne

/-- If `crit w₁ ≠ crit w₂` and `min (crit w₁) (crit w₂) < crit b`, then
`crit (w₁ ∘ b) ≠ crit (w₂ ∘ b)`. -/
theorem crit_comp_right_ne_of_min_crit_lt (z : Self ho) (w₁ w₂ b : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (hlt : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) <
           (Alg).crit (RealizeQiSource.eval Cmp z b)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₂ b)) := by
  change (Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z b)) ≠
    (Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z w₂) (RealizeQiSource.eval Cmp z b))
  rw [crit_comp_eq_min, crit_comp_eq_min]
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have h1b : (Alg).crit (RealizeQiSource.eval Cmp z w₁) <
        (Alg).crit (RealizeQiSource.eval Cmp z b) := by
      simpa [min_eq_left h12.le] using hlt
    rw [min_eq_left h1b.le]
    exact (lt_min h12 h1b).ne
  · have h2b : (Alg).crit (RealizeQiSource.eval Cmp z w₂) <
        (Alg).crit (RealizeQiSource.eval Cmp z b) := by
      simpa [min_eq_right h21.le] using hlt
    rw [min_eq_left h2b.le]
    exact (lt_min h21 h2b).ne'

/-- Left-composition prefix list preserves named `γ`-disagreement. -/
theorem exists_gamma_ne_compPrefixList (z : Self ho) (l : List Code) (w₁ w₂ : Code)
    (hne : ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (compPrefixList l w₁)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (compPrefixList l w₂)) (γ z k) := by
  induction l with
  | nil => exact hne
  | cons a rest ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k, ?_⟩
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z a)
        (RealizeQiSource.eval Cmp z (compPrefixList rest w₁))) (γ z k) ≠
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z a)
        (RealizeQiSource.eval Cmp z (compPrefixList rest w₂))) (γ z k)
    rw [(Cmp).act_comp, (Cmp).act_comp]
    intro heq
    exact hk (((Alg).act_strictMono (RealizeQiSource.eval Cmp z a)).injective heq)

/-- Left-composition prefix list preserves mover equality. -/
theorem eval_compPrefixList_eq (z : Self ho) (l : List Code) {w₁ w₂ : Code}
    (heq : RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂) :
    RealizeQiSource.eval Cmp z (compPrefixList l w₁) =
      RealizeQiSource.eval Cmp z (compPrefixList l w₂) := by
  induction l with
  | nil => exact heq
  | cons a rest ih =>
    change (Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z (compPrefixList rest w₁)) =
      (Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z (compPrefixList rest w₂))
    rw [ih]

/-- Named `γ`-separation for right-context commutators under `κ(d)`-jump. -/
theorem exists_gamma_ne_comp_right_comm_of_kappa_jump (z : Self ho) (u v d : Code) (r : ℕ)
    (hlt : kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hge : (Alg).crit (RealizeQiSource.eval Cmp z v) ≤
      (Alg).act (RealizeQiSource.eval Cmp z u)
        (kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1))) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp u v) d)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp v u) d)) (γ z k) := by
  obtain ⟨k, hk⟩ := exists_gamma_eq_kappa z d r
  refine ⟨k, ?_⟩
  rw [hk]
  exact (comp_right_comm_lt_of_kappa_jump
    (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v)
    (RealizeQiSource.eval Cmp z d) r hlt hge).ne

/-- Named `γ`-separation for self-right-context commutators when `u(crit u) < crit v`. -/
theorem exists_gamma_ne_comp_right_comm_self_of_act_crit_lt (z : Self ho) (u v : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z u)
      ((Alg).crit (RealizeQiSource.eval Cmp z u)) <
      (Alg).crit (RealizeQiSource.eval Cmp z v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp u v) u)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp v u) u)) (γ z k) := by
  obtain ⟨r, hr⟩ := comp_right_comm_self_lt_of_act_crit_lt
    (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) hlt
  obtain ⟨k, hk⟩ := exists_gamma_eq_kappa z u r
  exact ⟨k, by rw [hk]; exact hr.ne⟩

/-- Named `γ`-separation for braid-image self-right-context commutators
`{(u ∘ (u · w)) ∘ u, ((u · w) ∘ u) ∘ u}` whenever `crit u ≠ crit w`. -/
theorem exists_gamma_ne_comp_right_comm_app_self_of_crit_ne (z : Self ho) (u w : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp u (.app u w)) u)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp (.app u w) u) u)) (γ z k) := by
  let a := RealizeQiSource.eval Cmp z u
  let b := RealizeQiSource.eval Cmp z w
  have hlhs : RealizeQiSource.eval Cmp z (.comp (.comp u (.app u w)) u) =
      (Cmp).comp a ((Cmp).comp a b) :=
    comp_right_comm_app_self_lhs a b
  have hrhs : RealizeQiSource.eval Cmp z (.comp (.comp (.app u w) u) u) =
      (Cmp).comp a ((Cmp).comp b a) :=
    comp_right_comm_app_self_rhs a b
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨r, _, hlt⟩ := comp_comm_lt_at_kappa a b hab
    obtain ⟨k, hk⟩ := exists_gamma_eq_kappa z u r
    refine ⟨k, ?_⟩
    rw [hlhs, hrhs, hk, (Cmp).act_comp a ((Cmp).comp a b), (Cmp).act_comp a ((Cmp).comp b a)]
    exact (((Alg).act_strictMono a) hlt).ne
  · obtain ⟨r, _, hlt⟩ := comp_comm_lt_at_kappa b a hba
    obtain ⟨k, hk⟩ := exists_gamma_eq_kappa z w r
    refine ⟨k, ?_⟩
    rw [hlhs, hrhs, hk, (Cmp).act_comp a ((Cmp).comp a b), (Cmp).act_comp a ((Cmp).comp b a)]
    exact (((Alg).act_strictMono a) hlt).ne'

end PairSepLaws

/-! ## Section 4. Unconditional All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Main Theorem 1 (Equal-Shift Right-Composition `Fin 2` Invariance via `κ(b)`-Orbit)**:
if `codeShift w₁ = codeShift w₂` and `w₁, w₂` disagree at `kappa (eval z b) (r + 1)` for some `r`,
then `{w₁ ∘ b, w₂ ∘ b}` is unconditionally `Fin 2`-invariant across all limit ranks and movers. -/
theorem two_invariant_comp_right_of_codeShift_eq_of_exists_kappa_ne
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hsh : codeShift (.comp w₁ b) = codeShift (.comp w₂ b) := by
    simp [codeShift, hshift]
  exact two_invariant_of_codeShift_eq z z' hsh
    (Or.inr (Or.inr (exists_gamma_ne_comp_right_of_exists_kappa_ne z w₁ w₂ b hne))) P

/-- **Main Theorem 2 (Arbitrary Outer `appPrefixList` + `compPrefixList` Lift)**:
outer left-application and left-composition prefixes preserve unconditional `Fin 2` invariance
for equal-shift right-composed pairs separated on `κ(b)`. -/
theorem two_invariant_prefix_comp_right_of_codeShift_eq_of_exists_kappa_ne
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp w₁ b)),
                     appPrefixList l_app (compPrefixList l_comp (.comp w₂ b))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp w₁ b)),
                       appPrefixList l_app (compPrefixList l_comp (.comp w₂ b))} : Set Code) P := by
  revert P
  rw [recover_appPrefixList_pair_iff z z' l_app]
  intro Q
  have hsh : codeShift (compPrefixList l_comp (.comp w₁ b)) =
      codeShift (compPrefixList l_comp (.comp w₂ b)) :=
    codeShift_compPrefixList_eq l_comp (by simp [codeShift, hshift])
  have hsep := exists_gamma_ne_compPrefixList z l_comp (.comp w₁ b) (.comp w₂ b)
    (exists_gamma_ne_comp_right_of_exists_kappa_ne z w₁ w₂ b hne)
  exact two_invariant_of_codeShift_eq z z' hsh (Or.inr (Or.inr hsep)) Q

/-- **Main Theorem 3 (Equal-Shift Right-Composition via Sub-Critical `γ`-Disagreement)**. -/
theorem two_invariant_comp_right_of_codeShift_eq_of_exists_lt_crit_ne
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hne : ∃ k : ℕ,
      γ z k < (Alg).crit (RealizeQiSource.eval Cmp z b) ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hsh : codeShift (.comp w₁ b) = codeShift (.comp w₂ b) := by
    simp [codeShift, hshift]
  exact two_invariant_of_codeShift_eq z z' hsh
    (Or.inr (Or.inr (exists_gamma_ne_comp_right_of_exists_lt_crit_ne z w₁ w₂ b hne))) P

/-- **Main Theorem 4 (Equal-Shift Right-Composition via `κ(b)`-Band Separation)**. -/
theorem two_invariant_comp_right_of_codeShift_eq_of_kappa_in_band
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hband : ∃ r : ℕ,
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
        kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1) ∧
      kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1) <
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hsh : codeShift (.comp w₁ b) = codeShift (.comp w₂ b) := by
    simp [codeShift, hshift]
  exact two_invariant_of_codeShift_eq z z' hsh
    (Or.inr (Or.inr (exists_gamma_ne_comp_right_of_kappa_in_band z w₁ w₂ b hband))) P

/-- **Main Theorem 5 (Equal-Shift Right-Composition when `min (crit w₁) (crit w₂) < crit b`)**. -/
theorem two_invariant_comp_right_of_codeShift_eq_of_min_crit_lt
    (z : Self ho) (z' : Self ho') {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (hlt : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) <
           (Alg).crit (RealizeQiSource.eval Cmp z b))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hsh : codeShift (.comp w₁ b) = codeShift (.comp w₂ b) := by
    simp [codeShift, hshift]
  exact two_invariant_of_codeShift_eq z z' hsh
    (Or.inl (crit_comp_right_ne_of_min_crit_lt z w₁ w₂ b hne hlt)) P

/-- **Main Theorem 6 (Right-Context Commutators under `κ(d)`-Jump)**:
settles `{(u ∘ v) ∘ d, (v ∘ u) ∘ d}` (including the low-critical regime `crit d < min (crit u) (crit v)`)
whenever `κ_{r+1}(d) < crit v ≤ u(κ_{r+1}(d))` for some `r : ℕ`, with arbitrary outer prefixes. -/
theorem two_invariant_comp_right_comm_of_kappa_jump
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v d : Code) (r : ℕ)
    (hlt : kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hge : (Alg).crit (RealizeQiSource.eval Cmp z v) ≤
      (Alg).act (RealizeQiSource.eval Cmp z u)
        (kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) d)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) d))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) d)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) d))} : Set Code) P := by
  revert P
  rw [recover_appPrefixList_pair_iff z z' l_app]
  intro Q
  have hsh : codeShift (compPrefixList l_comp (.comp (.comp u v) d)) =
      codeShift (compPrefixList l_comp (.comp (.comp v u) d)) :=
    codeShift_compPrefixList_eq l_comp (by simp [codeShift]; omega)
  have hsep := exists_gamma_ne_compPrefixList z l_comp (.comp (.comp u v) d) (.comp (.comp v u) d)
    (exists_gamma_ne_comp_right_comm_of_kappa_jump z u v d r hlt hge)
  exact two_invariant_of_codeShift_eq z z' hsh (Or.inr (Or.inr hsep)) Q

/-- **Main Theorem 7 (Self-Right-Context Commutators `{(u ∘ v) ∘ u, (v ∘ u) ∘ u}` for `u(crit u) < crit v`)**:
settles `{(u ∘ v) ∘ u, (v ∘ u) ∘ u}` with arbitrary outer prefixes whenever `u(crit u) < crit v`. -/
theorem two_invariant_comp_right_comm_self_of_act_crit_lt
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z u)
      ((Alg).crit (RealizeQiSource.eval Cmp z u)) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) u))} : Set Code) P := by
  revert P
  rw [recover_appPrefixList_pair_iff z z' l_app]
  intro Q
  have hsh : codeShift (compPrefixList l_comp (.comp (.comp u v) u)) =
      codeShift (compPrefixList l_comp (.comp (.comp v u) u)) :=
    codeShift_compPrefixList_eq l_comp (by simp [codeShift]; omega)
  have hsep := exists_gamma_ne_compPrefixList z l_comp (.comp (.comp u v) u) (.comp (.comp v u) u)
    (exists_gamma_ne_comp_right_comm_self_of_act_crit_lt z u v hlt)
  exact two_invariant_of_codeShift_eq z z' hsh (Or.inr (Or.inr hsep)) Q

/-- **Main Theorem 8 (Braid-Image Self-Right-Context Commutators for `crit u ≠ crit w`)**:
settles `{(u ∘ (u · w)) ∘ u, ((u · w) ∘ u) ∘ u}` with arbitrary outer prefixes whenever `crit u ≠ crit w`. -/
theorem two_invariant_comp_right_comm_app_self_of_crit_ne
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u w : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u w)) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u w) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u w)) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u w) u) u))} : Set Code) P := by
  revert P
  rw [recover_appPrefixList_pair_iff z z' l_app]
  intro Q
  have hsh : codeShift (compPrefixList l_comp (.comp (.comp u (.app u w)) u)) =
      codeShift (compPrefixList l_comp (.comp (.comp (.app u w) u) u)) :=
    codeShift_compPrefixList_eq l_comp (by simp [codeShift]; omega)
  have hsep := exists_gamma_ne_compPrefixList z l_comp
    (.comp (.comp u (.app u w)) u) (.comp (.comp (.app u w) u) u)
    (exists_gamma_ne_comp_right_comm_app_self_of_crit_ne z u w hne)
  exact two_invariant_of_codeShift_eq z z' hsh (Or.inr (Or.inr hsep)) Q

/-- **Main Theorem 9 (Zero-Hypothesis Collapse Family)**:
for every `u : Code`, `k : ℕ`, and arbitrary outer prefixes,
`{(u ∘ (u · compPowCode u k)) ∘ u, ((u · compPowCode u k) ∘ u) ∘ u}` is unconditionally
`Fin 2`-invariant (via exact commutator collapse to equality). -/
theorem two_invariant_comp_right_comm_app_self_compPow
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u : Code) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (compPowCode u k))) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (compPowCode u k)) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (compPowCode u k))) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (compPowCode u k)) u) u))} : Set Code) P := by
  revert P
  rw [recover_appPrefixList_pair_iff z z' l_app]
  intro Q
  have hsh : codeShift (compPrefixList l_comp (.comp (.comp u (.app u (compPowCode u k))) u)) =
      codeShift (compPrefixList l_comp (.comp (.comp (.app u (compPowCode u k)) u) u)) :=
    codeShift_compPrefixList_eq l_comp (by simp [codeShift]; omega)
  have heq : RealizeQiSource.eval Cmp z (.comp (.comp u (.app u (compPowCode u k))) u) =
      RealizeQiSource.eval Cmp z (.comp (.comp (.app u (compPowCode u k)) u) u) := by
    change (Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z u)
        ((Alg).app (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z (compPowCode u k))))
        (RealizeQiSource.eval Cmp z u) =
      (Cmp).comp ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z u)
        (RealizeQiSource.eval Cmp z (compPowCode u k))) (RealizeQiSource.eval Cmp z u))
        (RealizeQiSource.eval Cmp z u)
    rw [eval_compPowCode]
    exact (comp_right_comm_app_compPow_collapse (RealizeQiSource.eval Cmp z u) k).2.2
  have heq_pre := eval_compPrefixList_eq z l_comp heq
  exact two_invariant_of_codeShift_eq z z' hsh (Or.inr (Or.inl heq_pre)) Q

/-- **Main Theorem 10 (Zero-Hypothesis Separation Family)**:
for every `u, v : Code`, `r : ℕ`, and arbitrary outer prefixes,
`{(u ∘ (u · rightAppCode u v (r + 1))) ∘ u, ((u · rightAppCode u v (r + 1)) ∘ u) ∘ u}`
is unconditionally `Fin 2`-invariant (zero hypotheses, via `crit_app_ne_left`). -/
theorem two_invariant_comp_right_comm_app_self_rightApp
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v : Code) (r : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (rightAppCode u v (r + 1)))) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (rightAppCode u v (r + 1))) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (rightAppCode u v (r + 1)))) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (rightAppCode u v (r + 1))) u) u))} : Set Code) P := by
  have hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (rightAppCode u v (r + 1))) := by
    change (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z u)
        (RealizeQiSource.eval Cmp z (rightAppCode u v r)))
    exact (crit_app_ne_left _ _).symm
  exact two_invariant_comp_right_comm_app_self_of_crit_ne z z' l_app l_comp u
    (rightAppCode u v (r + 1)) hne P

end Fin2Invariance

/-! ## Section 5. Axiom Audit -/

#print axioms comp_right_not_cancel
#print axioms comp_right_comm_app_self_lhs
#print axioms comp_right_comm_app_self_rhs
#print axioms comp_right_comm_app_compPow_collapse
#print axioms comp_comm_lt_at_kappa
#print axioms comp_right_comm_lt_of_kappa_jump
#print axioms comp_right_comm_self_lt_of_act_crit_lt
#print axioms exists_gamma_ne_comp_right_of_exists_kappa_ne
#print axioms exists_gamma_ne_comp_right_of_exists_lt_crit_ne
#print axioms exists_gamma_ne_comp_right_of_kappa_in_band
#print axioms crit_comp_right_ne_of_min_crit_lt
#print axioms exists_gamma_ne_compPrefixList
#print axioms exists_gamma_ne_comp_right_comm_of_kappa_jump
#print axioms exists_gamma_ne_comp_right_comm_self_of_act_crit_lt
#print axioms exists_gamma_ne_comp_right_comm_app_self_of_crit_ne
#print axioms two_invariant_comp_right_of_codeShift_eq_of_exists_kappa_ne
#print axioms two_invariant_prefix_comp_right_of_codeShift_eq_of_exists_kappa_ne
#print axioms two_invariant_comp_right_of_codeShift_eq_of_exists_lt_crit_ne
#print axioms two_invariant_comp_right_of_codeShift_eq_of_kappa_in_band
#print axioms two_invariant_comp_right_of_codeShift_eq_of_min_crit_lt
#print axioms two_invariant_comp_right_comm_of_kappa_jump
#print axioms two_invariant_comp_right_comm_self_of_act_crit_lt
#print axioms two_invariant_comp_right_comm_app_self_of_crit_ne
#print axioms two_invariant_comp_right_comm_app_self_compPow
#print axioms two_invariant_comp_right_comm_app_self_rightApp

end LogicUnity.CrossRepo.GeminiRecoverRightCompSep
