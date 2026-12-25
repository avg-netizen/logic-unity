import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction

/-!
# RECOVER: Composition-Commutator Non-Commutativity, Named-Orbit Separation,
# Application-Commutator Separation, and Unconditional All-`n` `Fin 2` Invariance

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`, `N:integrate-gemini-10` §2) with general, stage-independent (`∀ n`),
`Leveled`-free algebraic laws discharging `PairSep` for **same-critical-point, equal-shift**
commutator pairs `{u ∘ v, v ∘ u}` (and two-sided contexts) as well as equal-shift
application-commutator pairs `{u · v, v · u}` across arbitrary limit ranks `o, o'` and
arbitrary strong movers `z : Self ho`, `z' : Self ho'`:

1. **Universal Non-Commutativity & Named-Orbit Separation for Distinct-Critical-Point Movers**:
   - `comp_comm_same_crit`: `crit (a ∘ b) = crit (b ∘ a)` for all strong movers `a, b : Self ho`.
   - `comp_comm_lt_at_kappa`: if `crit a < crit b`, there exists `r : ℕ` with
     `kappa Alg a r < crit b` and `(a ∘ b)(kappa Alg a r) < (b ∘ a)(kappa Alg a r)`.
   - `comp_comm_ne_of_crit_ne` & `crit_eq_of_comp_comm`: distinct-critical-point strong movers
     never commute (`crit a ≠ crit b → a ∘ b ≠ b ∘ a`; equivalently, commuting strong movers
     share the same critical point).
   - `pairSep_comp_comm_of_crit_ne`: for any `u, v : Code` with `crit u ≠ crit v`, `u ∘ v` and
     `v ∘ u` disagree at a named critical point `γ z k`.
   - `pairSep_left_ctx_comp_comm_of_crit_ne` & `pairSep_two_sided_comp_comm`: the same named
     `γ`-separation persists under arbitrary left composition `c ∘ ·` and any right composition
     `· ∘ d` with `max (crit u) (crit v) ≤ crit d`.
2. **Unconditional All-`n` `Fin 2` Invariance for Same-Critical-Point Equal-Shift Commutators**:
   - `two_invariant_comp_comm_of_crit_ne`: `{u ∘ v, v ∘ u}` whenever `crit u ≠ crit v`.
   - `two_invariant_left_ctx_comp_comm_of_crit_ne`: `{c ∘ (u ∘ v), c ∘ (v ∘ u)}` whenever
     `crit u ≠ crit v`.
   - `two_invariant_two_sided_comp_comm`: `{c ∘ ((u ∘ v) ∘ d), c ∘ ((v ∘ u) ∘ d)}` whenever
     `crit u ≠ crit v` and `max (crit u) (crit v) ≤ crit d`.
   - `two_invariant_compPow_comm_of_crit_ne`: `{u^{m+1} ∘ v^{k+1}, v^{k+1} ∘ u^{m+1}}` for all
     `m, k : ℕ` whenever `crit u ≠ crit v`.
   - Zero-hypothesis families (no `crit u ≠ crit v` needed):
     * `two_invariant_comp_comm_rightApp` & `two_invariant_left_ctx_comp_comm_rightApp`:
       `{c ∘ (u^{m+1} ∘ (rightApp u v r)^{k+1}), c ∘ ((rightApp u v r)^{k+1} ∘ u^{m+1})}` for
       all `c, u, v : Code`, `1 ≤ r`, `m, k : ℕ`.
     * `two_invariant_comp_comm_app_left`: `{u ∘ (u · v), (u · v) ∘ u}` for all `u, v : Code`.
3. **Application-Commutator Critical Separation & Equal-Shift `Fin 2` Invariance**:
   - `crit_app_comm_ne_of_crit_ne`: `crit a ≠ crit b → crit (a · b) ≠ crit (b · a)`.
   - `two_invariant_app_comm_of_codeShift_eq`: `{u · v, v · u}` whenever `codeShift u = codeShift v`
     and `crit u ≠ crit v` (and unconditionally for `.app`-only `u, v` with `crit u ≠ crit v`,
     or `{u · (u · v), (u · v) · u}` whenever `codeShift u = codeShift v`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverCommutatorSep

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverCompCoinc GeminiRecoverKappaShiftCoinc
open GeminiRecoverAppPrefixCancel GeminiRecoverAppCompAdjunction
open scoped Classical

universe u v

/-! ## Section 1. Universal Non-Commutativity & Named-Orbit Separation Laws -/

section MoverCommutators

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- Any composition commutator `a ∘ b` and `b ∘ a` share the same critical point
    `min (crit a) (crit b)`. -/
theorem comp_comm_same_crit (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) = (Alg).crit ((Cmp).comp b a) := by
  rw [(Cmp).crit_comp, (Cmp).crit_comp, min_comm]

/-- **Named-Orbit Commutator Separation Law**:
    if `crit a < crit b`, there exists `r : ℕ` such that `kappa Alg a r < crit b` and
    `(a ∘ b)(kappa Alg a r) < (b ∘ a)(kappa Alg a r)`. -/
theorem comp_comm_lt_at_kappa (a b : Self ho) (hab : (Alg).crit a < (Alg).crit b) :
    ∃ r : ℕ, kappa Alg a r < (Alg).crit b ∧
      (Alg).act ((Cmp).comp a b) (kappa Alg a r) <
        (Alg).act ((Cmp).comp b a) (kappa Alg a r) := by
  obtain ⟨r, _, hr_lt, hr_ge⟩ := exists_kappa_lt_crit_le_act a b hab
  refine ⟨r, hr_lt, ?_⟩
  rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).crit_fix b (kappa Alg a r) hr_lt]
  exact act_gt_self_of_crit_le b hr_ge

/-- **Universal Non-Commutativity of Distinct-Critical-Point Strong Movers**:
    if `crit a ≠ crit b`, then `a ∘ b ≠ b ∘ a`. -/
theorem comp_comm_ne_of_crit_ne (a b : Self ho) (hne : (Alg).crit a ≠ (Alg).crit b) :
    (Cmp).comp a b ≠ (Cmp).comp b a := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, _, hact⟩ := comp_comm_lt_at_kappa a b hlt
    intro heq
    exact hact.ne (congrArg (fun f => (Alg).act f (kappa Alg a r)) heq)
  · obtain ⟨r, _, hact⟩ := comp_comm_lt_at_kappa b a hgt
    intro heq
    exact hact.ne' (congrArg (fun f => (Alg).act f (kappa Alg b r)) heq)

/-- **Commuting Strong Movers Share Their Critical Point**. -/
theorem crit_eq_of_comp_comm (a b : Self ho) (hcomm : (Cmp).comp a b = (Cmp).comp b a) :
    (Alg).crit a = (Alg).crit b :=
  by_contra fun hne => comp_comm_ne_of_crit_ne a b hne hcomm

/-- **Application-Commutator Critical Separation**:
    if `crit a ≠ crit b`, then `crit (a · b) ≠ crit (b · a)`. -/
theorem crit_app_comm_ne_of_crit_ne (a b : Self ho) (hne : (Alg).crit a ≠ (Alg).crit b) :
    (Alg).crit ((Alg).app a b) ≠ (Alg).crit ((Alg).app b a) := by
  rw [(Alg).crit_app, (Alg).crit_app]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [(Alg).crit_fix b ((Alg).crit a) hlt]
    have hle : (Alg).crit b ≤ (Alg).act a ((Alg).crit b) := ((Alg).act_strictMono a).le_apply
    exact (hlt.trans_le hle).ne'
  · rw [(Alg).crit_fix a ((Alg).crit b) hgt]
    have hle : (Alg).crit a ≤ (Alg).act b ((Alg).crit a) := ((Alg).act_strictMono b).le_apply
    exact (hgt.trans_le hle).ne

/-- **Named `γ`-Separation for Composition Commutators**:
    for any `u, v : Code` with `crit (eval z u) ≠ crit (eval z v)`, the same-critical-point
    equal-shift pair `u ∘ v` and `v ∘ u` disagree at a named critical point `γ z k`. -/
theorem pairSep_comp_comm_of_crit_ne (z : Self ho) (u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp u v)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp v u)) (γ z k) := by
  have H := levelled z
  have L := universeLaws ho
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, _, hact⟩ :=
      comp_comm_lt_at_kappa (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) hlt
    have hcrit_r : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter u r)) =
        kappa Alg (RealizeQiSource.eval Cmp z u) r :=
      crit_eval_rightIter Cmp z u r
    have hgamma := RealizeQiUniversality.critical H z L (rightIter u r)
    refine ⟨RealizeQiComparison.index H (rightIter u r), ?_⟩
    rw [← hgamma, hcrit_r]
    exact hact.ne
  · obtain ⟨r, _, hact⟩ :=
      comp_comm_lt_at_kappa (RealizeQiSource.eval Cmp z v) (RealizeQiSource.eval Cmp z u) hgt
    have hcrit_r : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter v r)) =
        kappa Alg (RealizeQiSource.eval Cmp z v) r :=
      crit_eval_rightIter Cmp z v r
    have hgamma := RealizeQiUniversality.critical H z L (rightIter v r)
    refine ⟨RealizeQiComparison.index H (rightIter v r), ?_⟩
    rw [← hgamma, hcrit_r]
    exact hact.ne'

/-- **Named `γ`-Separation for Left-Context Composition Commutators**:
    left-composing by any `c : Code` preserves named `γ`-separation. -/
theorem pairSep_left_ctx_comp_comm_of_crit_ne (z : Self ho) (c u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp c (.comp u v))) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp c (.comp v u))) (γ z k) := by
  obtain ⟨k, hk⟩ := pairSep_comp_comm_of_crit_ne z u v hne
  refine ⟨k, fun heq => hk ?_⟩
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z c)
      (RealizeQiSource.eval Cmp z (.comp u v))) (γ z k) =
    (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z c)
      (RealizeQiSource.eval Cmp z (.comp v u))) (γ z k) at heq
  rw [(Cmp).act_comp, (Cmp).act_comp] at heq
  exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z c)).injective heq

/-- **Named `γ`-Separation for Two-Sided Composition Commutators**:
    if `crit u ≠ crit v` and `max (crit u) (crit v) ≤ crit d`, then
    `c ∘ ((u ∘ v) ∘ d)` and `c ∘ ((v ∘ u) ∘ d)` disagree at a named critical point `γ z k`. -/
theorem pairSep_two_sided_comp_comm (z : Self ho) (c u v d : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hd : max ((Alg).crit (RealizeQiSource.eval Cmp z u))
        ((Alg).crit (RealizeQiSource.eval Cmp z v)) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z d)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp c (.comp (.comp u v) d))) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp c (.comp (.comp v u) d))) (γ z k) := by
  have H := levelled z
  have L := universeLaws ho
  let evC := RealizeQiSource.eval Cmp z c
  let evU := RealizeQiSource.eval Cmp z u
  let evV := RealizeQiSource.eval Cmp z v
  let evD := RealizeQiSource.eval Cmp z d
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, hr_lt, hact⟩ := comp_comm_lt_at_kappa evU evV hlt
    have hcrit_r : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter u r)) = kappa Alg evU r :=
      crit_eval_rightIter Cmp z u r
    have hgamma := RealizeQiUniversality.critical H z L (rightIter u r)
    have hr_lt_d : kappa Alg evU r < (Alg).crit evD :=
      hr_lt.trans_le ((le_max_right _ _).trans hd)
    refine ⟨RealizeQiComparison.index H (rightIter u r), ?_⟩
    rw [← hgamma, hcrit_r]
    change (Alg).act ((Cmp).comp evC ((Cmp).comp ((Cmp).comp evU evV) evD)) (kappa Alg evU r) ≠
      (Alg).act ((Cmp).comp evC ((Cmp).comp ((Cmp).comp evV evU) evD)) (kappa Alg evU r)
    rw [(Cmp).act_comp evC, (Cmp).act_comp evC,
        (Cmp).act_comp ((Cmp).comp evU evV), (Cmp).act_comp ((Cmp).comp evV evU),
        (Alg).crit_fix evD (kappa Alg evU r) hr_lt_d]
    exact fun heq => hact.ne (((Alg).act_strictMono evC).injective heq)
  · obtain ⟨r, hr_lt, hact⟩ := comp_comm_lt_at_kappa evV evU hgt
    have hcrit_r : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter v r)) = kappa Alg evV r :=
      crit_eval_rightIter Cmp z v r
    have hgamma := RealizeQiUniversality.critical H z L (rightIter v r)
    have hr_lt_d : kappa Alg evV r < (Alg).crit evD :=
      hr_lt.trans_le ((le_max_left _ _).trans hd)
    refine ⟨RealizeQiComparison.index H (rightIter v r), ?_⟩
    rw [← hgamma, hcrit_r]
    change (Alg).act ((Cmp).comp evC ((Cmp).comp ((Cmp).comp evU evV) evD)) (kappa Alg evV r) ≠
      (Alg).act ((Cmp).comp evC ((Cmp).comp ((Cmp).comp evV evU) evD)) (kappa Alg evV r)
    rw [(Cmp).act_comp evC, (Cmp).act_comp evC,
        (Cmp).act_comp ((Cmp).comp evU evV), (Cmp).act_comp ((Cmp).comp evV evU),
        (Alg).crit_fix evD (kappa Alg evV r) hr_lt_d]
    exact fun heq => hact.ne' (((Alg).act_strictMono evC).injective heq)

end MoverCommutators

/-! ## Section 2. Unconditional All-`n` `Fin 2` Invariance for Commutator Families -/

section Fin2CommutatorInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

private theorem eval_compPowCode_eq (z : Self ho) (w : Code) (m : ℕ) :
    RealizeQiSource.eval Cmp z (compPowCode w m) =
      compPowMover (RealizeQiSource.eval Cmp z w) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Cmp).comp (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z (compPowCode w m)) =
      (Cmp).comp (RealizeQiSource.eval Cmp z w) (compPowMover (RealizeQiSource.eval Cmp z w) m)
    rw [ih]

private theorem eval_rightAppCode_eq (z : Self ho) (u v : Code) (r : ℕ) :
    RealizeQiSource.eval Cmp z (rightAppCode u v r) =
      rightAppMover (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (Alg).app (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z (rightAppCode u v r)) =
      (Alg).app (RealizeQiSource.eval Cmp z u)
        (rightAppMover (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) r)
    rw [ih]

/-- **Main Theorem 1 (Same-Critical-Point Equal-Shift Composition-Commutator Invariance)**:
    for any two codes `u, v : Code` with `crit (eval z u) ≠ crit (eval z v)`, the
    same-critical-point equal-shift pair `{u ∘ v, v ∘ u}` is unconditionally `Fin 2`-invariant
    across arbitrary limit ranks and unrelated strong movers. -/
theorem two_invariant_comp_comm_of_crit_ne (z : Self ho) (z' : Self ho') (u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp u v, .comp v u} : Set Code) P ↔
    Observes Cmp' z' ({.comp u v, .comp v u} : Set Code) P := by
  have hshift : codeShift (.comp u v) = codeShift (.comp v u) := by
    simp [codeShift, Nat.add_comm]
  exact two_invariant_of_codeShift_eq z z' hshift
    (Or.inr (Or.inr (pairSep_comp_comm_of_crit_ne z u v hne))) P

/-- **Main Theorem 2 (Left-Context Composition-Commutator Invariance)**:
    for any `c, u, v : Code` with `crit (eval z u) ≠ crit (eval z v)`,
    `{c ∘ (u ∘ v), c ∘ (v ∘ u)}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_left_ctx_comp_comm_of_crit_ne (z : Self ho) (z' : Self ho')
    (c u v : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp c (.comp u v), .comp c (.comp v u)} : Set Code) P ↔
    Observes Cmp' z' ({.comp c (.comp u v), .comp c (.comp v u)} : Set Code) P := by
  have hshift : codeShift (.comp c (.comp u v)) = codeShift (.comp c (.comp v u)) := by
    simp [codeShift, Nat.add_comm]
  exact two_invariant_of_codeShift_eq z z' hshift
    (Or.inr (Or.inr (pairSep_left_ctx_comp_comm_of_crit_ne z c u v hne))) P

/-- **Main Theorem 3 (Two-Sided Context Composition-Commutator Invariance)**:
    for any `c, u, v, d : Code` with `crit u ≠ crit v` and `max (crit u) (crit v) ≤ crit d`,
    `{c ∘ ((u ∘ v) ∘ d), c ∘ ((v ∘ u) ∘ d)}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_two_sided_comp_comm (z : Self ho) (z' : Self ho')
    (c u v d : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hd : max ((Alg).crit (RealizeQiSource.eval Cmp z u))
        ((Alg).crit (RealizeQiSource.eval Cmp z v)) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z d))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp c (.comp (.comp u v) d), .comp c (.comp (.comp v u) d)} : Set Code) P ↔
    Observes Cmp' z' ({.comp c (.comp (.comp u v) d), .comp c (.comp (.comp v u) d)} : Set Code) P := by
  have hshift : codeShift (.comp c (.comp (.comp u v) d)) =
      codeShift (.comp c (.comp (.comp v u) d)) := by
    simp [codeShift, Nat.add_comm]
  exact two_invariant_of_codeShift_eq z z' hshift
    (Or.inr (Or.inr (pairSep_two_sided_comp_comm z c u v d hne hd))) P

/-- **Main Theorem 4 (Composition-Power Commutator Invariance)**:
    for any `u, v : Code` with `crit u ≠ crit v` and any `m, k : ℕ`,
    `{u^{m+1} ∘ v^{k+1}, v^{k+1} ∘ u^{m+1}}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_compPow_comm_of_crit_ne (z : Self ho) (z' : Self ho')
    (u v : Code) (m k : ℕ)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (compPowCode u m) (compPowCode v k),
        .comp (compPowCode v k) (compPowCode u m)} : Set Code) P ↔
    Observes Cmp' z' ({.comp (compPowCode u m) (compPowCode v k),
        .comp (compPowCode v k) (compPowCode u m)} : Set Code) P := by
  have hne' : (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode u m)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode v k)) := by
    rw [eval_compPowCode_eq, eval_compPowCode_eq, crit_compPowMover, crit_compPowMover]
    exact hne
  exact two_invariant_comp_comm_of_crit_ne z z' (compPowCode u m) (compPowCode v k) hne' P

/-- **Main Theorem 5 (Zero-Hypothesis Left-Context `rightApp` Commutator Family)**:
    for **all** `c, u, v : Code`, all `1 ≤ r`, and all `m, k : ℕ` (with zero critical-point
    or shift hypotheses),
    `{c ∘ (u^{m+1} ∘ (rightApp u v r)^{k+1}), c ∘ ((rightApp u v r)^{k+1} ∘ u^{m+1})}`
    is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_left_ctx_comp_comm_rightApp (z : Self ho) (z' : Self ho')
    (c u v : Code) {r : ℕ} (hr : 1 ≤ r) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp c (.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k)),
        .comp c (.comp (compPowCode (rightAppCode u v r) k) (compPowCode u m))} : Set Code) P ↔
    Observes Cmp' z' ({.comp c (.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k)),
        .comp c (.comp (compPowCode (rightAppCode u v r) k) (compPowCode u m))} : Set Code) P := by
  have hne : (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode u m)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode (rightAppCode u v r) k)) := by
    rw [eval_compPowCode_eq, eval_compPowCode_eq, eval_rightAppCode_eq,
        crit_compPowMover, crit_compPowMover]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr) with ⟨r', rfl⟩
    exact (crit_app_ne_left (RealizeQiSource.eval Cmp z u)
      (rightAppMover (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) r')).symm
  exact two_invariant_left_ctx_comp_comm_of_crit_ne z z' c
    (compPowCode u m) (compPowCode (rightAppCode u v r) k) hne P

/-- **Corollary 5a (Zero-Hypothesis `rightApp` Commutator Family)**:
    for **all** `u, v : Code`, all `1 ≤ r`, and all `m, k : ℕ`,
    `{u^{m+1} ∘ (rightApp u v r)^{k+1}, (rightApp u v r)^{k+1} ∘ u^{m+1}}`
    is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_comm_rightApp (z : Self ho) (z' : Self ho')
    (u v : Code) {r : ℕ} (hr : 1 ≤ r) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k),
        .comp (compPowCode (rightAppCode u v r) k) (compPowCode u m)} : Set Code) P ↔
    Observes Cmp' z' ({.comp (compPowCode u m) (compPowCode (rightAppCode u v r) k),
        .comp (compPowCode (rightAppCode u v r) k) (compPowCode u m)} : Set Code) P := by
  have hne : (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode u m)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (compPowCode (rightAppCode u v r) k)) := by
    rw [eval_compPowCode_eq, eval_compPowCode_eq, eval_rightAppCode_eq,
        crit_compPowMover, crit_compPowMover]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr) with ⟨r', rfl⟩
    exact (crit_app_ne_left (RealizeQiSource.eval Cmp z u)
      (rightAppMover (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) r')).symm
  exact two_invariant_comp_comm_of_crit_ne z z'
    (compPowCode u m) (compPowCode (rightAppCode u v r) k) hne P

/-- **Corollary 5b (Zero-Hypothesis `{u ∘ (u · v), (u · v) ∘ u}` Invariance)**:
    for **all** `u, v : Code`, `{u ∘ (u · v), (u · v) ∘ u}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_comm_app_left (z : Self ho) (z' : Self ho')
    (u v : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp u (.app u v), .comp (.app u v) u} : Set Code) P ↔
    Observes Cmp' z' ({.comp u (.app u v), .comp (.app u v) u} : Set Code) P :=
  two_invariant_comp_comm_rightApp z z' u v (r := 1) le_rfl 0 0 P

/-- **Main Theorem 6 (Equal-Shift Application-Commutator Invariance)**:
    for any `u, v : Code` with `codeShift u = codeShift v` and `crit u ≠ crit v`,
    `{u · v, v · u}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_comm_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {u v : Code} (hshift : codeShift u = codeShift v)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app u v, .app v u} : Set Code) P ↔
    Observes Cmp' z' ({.app u v, .app v u} : Set Code) P := by
  have hshift' : codeShift (.app u v) = codeShift (.app v u) := by
    simpa [codeShift] using hshift.symm
  have hne' : (Alg).crit (RealizeQiSource.eval Cmp z (.app u v)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app v u)) :=
    crit_app_comm_ne_of_crit_ne (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v) hne
  exact two_invariant_of_codeShift_eq_crit_ne z z' hshift' hne' P

/-- **Corollary 6a (`.app`-Only Application-Commutator Invariance)**:
    for any `.app`-only `u, v : Code` with `crit u ≠ crit v`,
    `{u · v, v · u}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_comm_appOnly_of_crit_ne (z : Self ho) (z' : Self ho')
    {u v : Code} (hu : IsAppOnly u) (hv : IsAppOnly v)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app u v, .app v u} : Set Code) P ↔
    Observes Cmp' z' ({.app u v, .app v u} : Set Code) P :=
  two_invariant_app_comm_of_codeShift_eq z z'
    ((codeShift_eq_one_of_isAppOnly hu).trans (codeShift_eq_one_of_isAppOnly hv).symm) hne P

/-- **Corollary 6b (Zero-Crit-Hypothesis Equal-Shift `{u · (u · v), (u · v) · u}` Invariance)**:
    for any `u, v : Code` with `codeShift u = codeShift v`,
    `{u · (u · v), (u · v) · u}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_app_comm_app_left_of_codeShift_eq (z : Self ho) (z' : Self ho')
    {u v : Code} (hshift : codeShift u = codeShift v) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app u (.app u v), .app (.app u v) u} : Set Code) P ↔
    Observes Cmp' z' ({.app u (.app u v), .app (.app u v) u} : Set Code) P := by
  have hshift' : codeShift u = codeShift (.app u v) := by
    simpa [codeShift] using hshift
  have hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.app u v)) :=
    (crit_app_ne_left (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z v)).symm
  exact two_invariant_app_comm_of_codeShift_eq z z' hshift' hne P

end Fin2CommutatorInvariance

#print axioms comp_comm_same_crit
#print axioms comp_comm_lt_at_kappa
#print axioms comp_comm_ne_of_crit_ne
#print axioms crit_eq_of_comp_comm
#print axioms crit_app_comm_ne_of_crit_ne
#print axioms pairSep_comp_comm_of_crit_ne
#print axioms pairSep_left_ctx_comp_comm_of_crit_ne
#print axioms pairSep_two_sided_comp_comm
#print axioms two_invariant_comp_comm_of_crit_ne
#print axioms two_invariant_left_ctx_comp_comm_of_crit_ne
#print axioms two_invariant_two_sided_comp_comm
#print axioms two_invariant_compPow_comm_of_crit_ne
#print axioms two_invariant_left_ctx_comp_comm_rightApp
#print axioms two_invariant_comp_comm_rightApp
#print axioms two_invariant_comp_comm_app_left
#print axioms two_invariant_app_comm_of_codeShift_eq
#print axioms two_invariant_app_comm_appOnly_of_crit_ne
#print axioms two_invariant_app_comm_app_left_of_codeShift_eq

end LogicUnity.CrossRepo.GeminiRecoverCommutatorSep
