import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel
import LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc

/-!
# RECOVER: Range-Pullback Law, Exact Application-vs-Composition `Coinc` Adjunction,
# and Unconditional All-`(r, m, k, n)` `Fin 2` Invariance Families

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`) with general, stage-independent (`∀ n`), `Leveled`-free algebraic laws
for strong movers at arbitrary limit ranks `o, o'`:

1. **Range-Pullback Law for Application**:
   - `act_app_eq_act_iff_exists`:
     `(a · b)(x) = a(y) ↔ ∃ v < o, a(v) = x ∧ b(v) = y`.
2. **Exact Application-vs-Composition `Coinc` Adjunction**:
   - `coinc_app_comp_adj`: `Coinc (a · b₁) (a ∘ b₂) ↔ Coinc b₁ (b₂ ∘ a)` for all strong
     movers `a, b₁, b₂ : Self ho` (generalizing the diagonal `b₁ = b₂` case in
     `GeminiRecoverAppCompTowerCoinc`).
   - `coinc_rightApp_compPow_iff`: `Coinc (rightAppMover a b r) (compPowMover a k) ↔
     Coinc b (compPowMover a k)` for all `a, b : Self ho` and all `r, k : ℕ`.
   - `coinc_rightApp_compPow_compPow_iff`:
     `Coinc (rightAppMover a (compPowMover a m) r) (compPowMover a k) ↔ m = k`.
   - `coinc_selfApp_comp_iff`: `Coinc (a · a) (a ∘ b) ↔ a(crit a) < crit b`.
   - `coinc_app_app_comp_iff`: `Coinc (a · (b · a)) (a ∘ b) ↔ crit a < crit b`.
3. **Exact All-`(r, k, n)` `Fin 2` Reductions & Five Unconditional Families (Zero Hypotheses)**:
   - `two_invariant_pair_app_comp_of_crit_ne_iff`: exact `Fin 2` reduction for
     `{.app u w₁, .comp u w₂}` whenever `crit (u · w₁) ≠ crit (u ∘ w₂)`.
   - `two_invariant_pair_rightApp_compPow_iff`: exact `Fin 2` reduction for
     `{rightAppCode u w r, compPowCode u k}` for all `u, w : Code`, `1 ≤ r`, `k : ℕ`
     (zero critical-point hypotheses).
   - Unconditional all-`n` `Fin 2` invariance (zero hypotheses) for:
     * `{rightAppCode u (compPowCode u m) r, compPowCode u k}` (`1 ≤ r`),
     * `{rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k}` (`1 ≤ r`),
     * `{rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k}` (`1 ≤ r`),
     * `{.app u u, .comp u v}`,
     * `{.app u (.app v u), .comp u v}`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers
open GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Range-Pullback & Application-vs-Composition `Coinc` Adjunction -/

section MoverAdjunction

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- **Range-Pullback Law for Application**:
for any strong movers `a, b : Self ho` and any `x, y < o`,
`(a · b)(x) = a(y)` holds if and only if there exists `v < o` with `a(v) = x` and `b(v) = y`. -/
theorem act_app_eq_act_iff_exists (a b : Self ho) (x y : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act a y ↔
      ∃ v : Set.Iio o, (Alg).act a v = x ∧ (Alg).act b v = y := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := (GeminiRecoverUnrelatedMovers.act_app_eq_act_iff a b x y).mp h
    exact ⟨adj b y, hx.symm, hy⟩
  · rintro ⟨v, rfl, rfl⟩
    rw [(Alg).act_app]

/-- **Exact Application-vs-Composition `Coinc` Adjunction**:
for all strong movers `a, b₁, b₂ : Self ho`,
`Coinc (a · b₁) (a ∘ b₂) ↔ Coinc b₁ (b₂ ∘ a)`. -/
theorem coinc_app_comp_adj (a b₁ b₂ : Self ho) :
    Coinc ((Alg).app a b₁) ((Cmp).comp a b₂) ↔ Coinc b₁ ((Cmp).comp b₂ a) := by
  constructor
  · rintro ⟨x, hge, heq⟩
    rw [(Cmp).act_comp] at heq
    obtain ⟨v, rfl, hbv⟩ := (act_app_eq_act_iff_exists a b₁ x ((Alg).act b₂ x)).mp heq
    have hge_b₁ : (Alg).crit b₁ ≤ v := by
      have h1 : (Alg).act a ((Alg).crit b₁) ≤ (Alg).act a v := by
        rw [← (Alg).crit_app a b₁]
        exact (le_max_left _ _).trans hge
      exact ((Alg).act_strictMono a).le_iff_le.mp h1
    have hlt_v : v < (Alg).act b₁ v := (crit_le_iff_lt_act b₁ v).mp hge_b₁
    have hge_b₂a : (Alg).crit ((Cmp).comp b₂ a) ≤ v := by
      rw [crit_le_iff_lt_act, (Cmp).act_comp, ← hbv]
      exact hlt_v
    exact ⟨v, max_le hge_b₁ hge_b₂a, by rw [(Cmp).act_comp, hbv]⟩
  · rintro ⟨v, hge, heq⟩
    rw [(Cmp).act_comp] at heq
    have hge_b₁ : (Alg).crit b₁ ≤ v := (le_max_left _ _).trans hge
    have hge_ab₁ : (Alg).crit ((Alg).app a b₁) ≤ (Alg).act a v := by
      rw [(Alg).crit_app]
      exact ((Alg).act_strictMono a).monotone hge_b₁
    have hact_eq : (Alg).act ((Alg).app a b₁) ((Alg).act a v) =
        (Alg).act ((Cmp).comp a b₂) ((Alg).act a v) := by
      rw [(Alg).act_app, (Cmp).act_comp, heq]
    have hlt_av : (Alg).act a v < (Alg).act ((Cmp).comp a b₂) ((Alg).act a v) := by
      rw [← hact_eq]
      exact (crit_le_iff_lt_act ((Alg).app a b₁) ((Alg).act a v)).mp hge_ab₁
    have hge_ab₂ : (Alg).crit ((Cmp).comp a b₂) ≤ (Alg).act a v :=
      (crit_le_iff_lt_act ((Cmp).comp a b₂) ((Alg).act a v)).mpr hlt_av
    exact ⟨(Alg).act a v, max_le hge_ab₁ hge_ab₂, hact_eq⟩

theorem crit_compPowMover (a : Self ho) (k : ℕ) :
    (Alg).crit (compPowMover a k) = (Alg).crit a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Alg).crit ((Cmp).comp a (compPowMover a k)) = (Alg).crit a
    rw [crit_comp_eq_min, ih, min_self]

theorem act_compPowMover_succ_right (a : Self ho) (k : ℕ) (x : Set.Iio o) :
    (Alg).act (compPowMover a (k + 1)) x = (Alg).act (compPowMover a k) ((Alg).act a x) := by
  induction k generalizing x with
  | zero =>
    change (Alg).act ((Cmp).comp a a) x = (Alg).act a ((Alg).act a x)
    rw [(Cmp).act_comp]
  | succ k ih =>
    change (Alg).act ((Cmp).comp a (compPowMover a (k + 1))) x =
      (Alg).act ((Cmp).comp a (compPowMover a k)) ((Alg).act a x)
    rw [(Cmp).act_comp, (Cmp).act_comp, ih]

theorem act_compPowMover_add (a : Self ho) (m d : ℕ) (x : Set.Iio o) :
    (Alg).act (compPowMover a (m + d + 1)) x =
      (Alg).act (compPowMover a m) ((Alg).act (compPowMover a d) x) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    change (Alg).act ((Cmp).comp a (compPowMover a d)) x = (Alg).act a ((Alg).act (compPowMover a d) x)
    rw [(Cmp).act_comp]
  | succ m ih =>
    have hidx : m + 1 + d + 1 = (m + d + 1) + 1 := by omega
    rw [hidx]
    change (Alg).act ((Cmp).comp a (compPowMover a (m + d + 1))) x =
      (Alg).act ((Cmp).comp a (compPowMover a m)) ((Alg).act (compPowMover a d) x)
    rw [(Cmp).act_comp, (Cmp).act_comp, ih]

theorem coinc_of_act_eq {g₁ g₂ h₁ h₂ : Self ho}
    (hcrit₁ : (Alg).crit g₁ = (Alg).crit g₂)
    (hcrit₂ : (Alg).crit h₁ = (Alg).crit h₂)
    (hact₁ : ∀ x : Set.Iio o, (Alg).act g₁ x = (Alg).act g₂ x)
    (hact₂ : ∀ x : Set.Iio o, (Alg).act h₁ x = (Alg).act h₂ x) :
    Coinc g₁ h₁ ↔ Coinc g₂ h₂ := by
  simp only [Coinc, hcrit₁, hcrit₂, hact₁, hact₂]

/-- **Exact Iterated-Application-vs-Composition-Power Adjunction**:
for all strong movers `a, b : Self ho` and all `r, k : ℕ`,
`Coinc (rightAppMover a b r) (compPowMover a k) ↔ Coinc b (compPowMover a k)`. -/
theorem coinc_rightApp_compPow_iff (a b : Self ho) (r k : ℕ) :
    Coinc (rightAppMover a b r) (compPowMover a k) ↔ Coinc b (compPowMover a k) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    cases k with
    | zero =>
      change Coinc ((Alg).app a (rightAppMover a b r)) a ↔ Coinc b a
      have hsym₁ : Coinc ((Alg).app a (rightAppMover a b r)) a ↔
          Coinc a ((Alg).app a (rightAppMover a b r)) := by
        simp only [Coinc, max_comm, eq_comm]
      have hsym₂ : Coinc a (rightAppMover a b r) ↔ Coinc (rightAppMover a b r) a := by
        simp only [Coinc, max_comm, eq_comm]
      rw [hsym₁, coinc_self_app_iff, hsym₂]
      exact ih
    | succ k =>
      change Coinc ((Alg).app a (rightAppMover a b r)) ((Cmp).comp a (compPowMover a k)) ↔
        Coinc b (compPowMover a (k + 1))
      rw [coinc_app_comp_adj]
      have hcrit : (Alg).crit ((Cmp).comp (compPowMover a k) a) =
          (Alg).crit (compPowMover a (k + 1)) := by
        rw [crit_comp_eq_min, crit_compPowMover, min_self, crit_compPowMover]
      have hact : ∀ x : Set.Iio o,
          (Alg).act ((Cmp).comp (compPowMover a k) a) x =
          (Alg).act (compPowMover a (k + 1)) x := by
        intro x
        rw [(Cmp).act_comp, act_compPowMover_succ_right]
      rw [coinc_of_act_eq rfl hcrit (fun _ => rfl) hact]
      exact ih

/-- Two composition powers of the same mover coincide iff they have the same exponent. -/
theorem coinc_compPowMover_compPowMover_iff (a : Self ho) (m k : ℕ) :
    Coinc (compPowMover a m) (compPowMover a k) ↔ m = k := by
  constructor
  · rintro ⟨x, hge, heq⟩
    have hx : (Alg).crit a ≤ x := by
      have h1 := (le_max_left _ _).trans hge
      rwa [crit_compPowMover] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [act_compPowMover_add] at heq
      have hlt_x : x < (Alg).act (compPowMover a d) x := lt_act_compPowMover a d hx
      exact (((Alg).act_strictMono (compPowMover a m)) hlt_x).ne heq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      rw [act_compPowMover_add] at heq
      have hlt_x : x < (Alg).act (compPowMover a d) x := lt_act_compPowMover a d hx
      exact (((Alg).act_strictMono (compPowMover a k)) hlt_x).ne' heq
  · rintro rfl
    exact ⟨(Alg).crit a, by rw [crit_compPowMover, max_self], rfl⟩

/-- **Exact Iterated-Application of a Composition Power vs Composition Power**:
`Coinc (rightAppMover a (compPowMover a m) r) (compPowMover a k) ↔ m = k`. -/
theorem coinc_rightApp_compPow_compPow_iff (a : Self ho) (r m k : ℕ) :
    Coinc (rightAppMover a (compPowMover a m) r) (compPowMover a k) ↔ m = k :=
  (coinc_rightApp_compPow_iff a (compPowMover a m) r k).trans
    (coinc_compPowMover_compPowMover_iff a m k)

/-- **Exact Self-Application vs Left-Composition Law**:
`Coinc (a · a) (a ∘ b) ↔ a(crit a) < crit b`. -/
theorem coinc_selfApp_comp_iff (a b : Self ho) :
    Coinc ((Alg).app a a) ((Cmp).comp a b) ↔ (Alg).act a ((Alg).crit a) < (Alg).crit b :=
  (coinc_app_comp_adj a a b).trans (coinc_comp_left_iff a b)

/-- **Exact Nested-Application vs Left-Composition Law**:
`Coinc (a · (b · a)) (a ∘ b) ↔ crit a < crit b`. -/
theorem coinc_app_app_comp_iff (a b : Self ho) :
    Coinc ((Alg).app a ((Alg).app b a)) ((Cmp).comp a b) ↔ (Alg).crit a < (Alg).crit b :=
  (coinc_app_comp_adj a ((Alg).app b a) b).trans
    (GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff b a)

/-- For every `r ≥ 1` and every `a, b : Self ho`, `crit (rightAppMover a b r) ≠ crit a`. -/
theorem crit_rightAppMover_ne_self (a b : Self ho) {r : ℕ} (hr : 1 ≤ r) :
    (Alg).crit (rightAppMover a b r) ≠ (Alg).crit a := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact crit_app_ne_self a (rightAppMover a b r')

/-- For every `r ≥ 1`, `k : ℕ`, and `a, b : Self ho`,
`crit (rightAppMover a b r) ≠ crit (compPowMover a k)`. -/
theorem crit_rightAppMover_ne_compPow (a b : Self ho) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (Alg).crit (rightAppMover a b r) ≠ (Alg).crit (compPowMover a k) := by
  rw [crit_compPowMover]
  exact crit_rightAppMover_ne_self a b hr

/-- `crit (a ∘ b) < crit (a · a)` holds unconditionally for all strong movers `a, b`. -/
theorem crit_comp_lt_selfApp (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) < (Alg).crit ((Alg).app a a) := by
  rw [crit_comp_eq_min, (Alg).crit_app]
  exact (min_le_left _ _).trans_lt ((Alg).crit_lt a)

/-- `crit (a ∘ b) < crit (a · (b · a))` holds unconditionally for all strong movers `a, b`. -/
theorem crit_comp_lt_app_app (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) < (Alg).crit ((Alg).app a ((Alg).app b a)) := by
  rw [crit_comp_eq_min, (Alg).crit_app, (Alg).crit_app]
  rcases lt_or_ge ((Alg).crit a) ((Alg).crit b) with hlt | hge
  · rw [(Alg).crit_fix b _ hlt]
    exact (min_le_left _ _).trans_lt ((Alg).crit_lt a)
  · have hba_gt : (Alg).crit b < (Alg).act b ((Alg).crit a) :=
      ((Alg).crit_lt b).trans_le (((Alg).act_strictMono b).monotone hge)
    have hle_a : (Alg).act b ((Alg).crit a) ≤ (Alg).act a ((Alg).act b ((Alg).crit a)) :=
      ((Alg).act_strictMono a).le_apply
    exact (min_le_right _ _).trans_lt (hba_gt.trans_le hle_a)

end MoverAdjunction

/-! ## Section 2. Exact All-`(r, k, n)` `Fin 2` Reductions & Unconditional Families -/

section Fin2Families

private theorem crit_lt_iff_observes' {o₀ : Ordinal.{u}} {ho₀ : IsSuccPrelimit o₀}
    (z₀ : Self ho₀) {a b : Code} (hab : a ≠ b) :
    Observes (universeComp ho₀) z₀ ({a, b} : Set Code)
        ({ lt := fun _ _ => False, move := fun w _ _ => w = b } : Pattern Unit) ↔
      (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a) <
        (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ b) := by
  constructor
  · rintro ⟨x, _, hmv⟩
    have ha : (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ a) (x ()) ≠ x () := by
      intro heq
      exact hab ((hmv a (by simp) () ()).mp heq)
    have hb : (universeAlgebra ho₀).act (RealizeQiSource.eval (universeComp ho₀) z₀ b) (x ()) = x () :=
      (hmv b (by simp) () ()).mpr rfl
    have hge_a : (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a) ≤ x () :=
      not_lt.mp fun hlt => ha ((RoadRecover.fixed_iff _ _).mpr hlt)
    have hlt_b : x () < (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ b) :=
      (RoadRecover.fixed_iff _ _).mp hb
    exact hge_a.trans_lt hlt_b
  · intro hlt
    refine ⟨fun _ => (universeAlgebra ho₀).crit (RealizeQiSource.eval (universeComp ho₀) z₀ a),
      fun _ _ => by simp, fun w hw _ _ => ?_⟩
    rcases hw with rfl | rfl
    · simp [hab, ((universeAlgebra ho₀).crit_lt _).ne']
    · simp [(RoadRecover.fixed_iff _ _).mpr hlt]

private theorem crit_lt_iff_movers' {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (a b : Code) :
    (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z b) ↔
    (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' b) := by
  by_cases hab : a = b
  · subst hab; simp
  · let P : Pattern Unit := { lt := fun _ _ => False, move := fun w _ _ => w = b }
    have hinv := RoadRecover.one_invariant (z := z) (z' := z') (W := {a, b}) (P := P)
    exact (crit_lt_iff_observes' z hab).symm.trans (hinv.trans (crit_lt_iff_observes' z' hab))

private theorem act_crit_lt_iff_movers' {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (a b : Code) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z b) ↔
    (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' b) := by
  have h1 : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app a a)) =
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) :=
    (universeAlgebra ho).crit_app _ _
  have h2 : (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' (.app a a)) =
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) :=
    (universeAlgebra ho').crit_app _ _
  rw [← h1, ← h2]
  exact crit_lt_iff_movers' z z' (.app a a) b

/-- **Exact `Fin 2` Adjunction Reduction for `{.app u w₁, .comp u w₂}`**:
whenever `crit (eval z (.app u w₁)) ≠ crit (eval z (.comp u w₂))`, full `Fin 2` pattern
invariance on `{.app u w₁, .comp u w₂}` holds iff `z` and `z'` agree on
`Coinc (eval w₁) (eval (.comp w₂ u))`. -/
theorem two_invariant_pair_app_comp_of_crit_ne_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w₁ w₂ : Code)
    (hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app u w₁)) ≠
           (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.comp u w₂))) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({.app u w₁, .comp u w₂} : Set Code) P ↔
      Observes (universeComp ho') z' ({.app u w₁, .comp u w₂} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
           (RealizeQiSource.eval (universeComp ho) z (.comp w₂ u)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
           (RealizeQiSource.eval (universeComp ho') z' (.comp w₂ u))) := by
  rw [two_invariant_pair_of_crit_ne_iff_coinc z z' (.app u w₁) (.comp u w₂) hne]
  simp only [RealizeQiSource.eval, coinc_app_comp_adj]

/-- **Exact All-`(r, k, n)` `Fin 2` Reduction for `{rightAppCode u w r, compPowCode u k}`**:
for all codes `u, w : Code`, all `1 ≤ r`, and all `k : ℕ` (zero critical-point hypotheses),
full `Fin 2` invariance on `{rightAppCode u w r, compPowCode u k}` holds iff `z` and `z'`
agree on `Coinc (eval w) (eval (compPowCode u k))`. -/
theorem two_invariant_pair_rightApp_compPow_iff
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u w : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∀ P : Pattern (Fin 2),
      Observes (universeComp ho) z ({rightAppCode u w r, compPowCode u k} : Set Code) P ↔
      Observes (universeComp ho') z' ({rightAppCode u w r, compPowCode u k} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval (universeComp ho) z w)
           (RealizeQiSource.eval (universeComp ho) z (compPowCode u k)) ↔
     Coinc (RealizeQiSource.eval (universeComp ho') z' w)
           (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k))) := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (rightAppCode u w r)) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (compPowCode u k)) := by
    rw [eval_rightAppCode, eval_compPowCode]
    exact crit_rightAppMover_ne_compPow _ _ hr k
  rw [two_invariant_pair_of_crit_ne_iff_coinc z z' (rightAppCode u w r) (compPowCode u k) hne,
      eval_rightAppCode, eval_rightAppCode, eval_compPowCode, eval_compPowCode,
      coinc_rightApp_compPow_iff, coinc_rightApp_compPow_iff]

/-- **Unconditional All-`(r, m, k, n)` `Fin 2` Invariance for
`{rightAppCode u (compPowCode u m) r, compPowCode u k}`** (all `u : Code`, `1 ≤ r`, `m, k : ℕ`). -/
theorem two_invariant_pair_rightApp_compPow_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u : Code) {r : ℕ} (hr : 1 ≤ r) (m k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (compPowCode u m) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (compPowCode u m) r, compPowCode u k} : Set Code) P := by
  refine (two_invariant_pair_rightApp_compPow_iff z z' u (compPowCode u m) hr k).mpr ?_ P
  rw [eval_compPowCode, eval_compPowCode, eval_compPowCode, eval_compPowCode,
      coinc_compPowMover_compPowMover_iff, coinc_compPowMover_compPowMover_iff]

/-- **Unconditional All-`(r, k, n)` `Fin 2` Invariance for
`{rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k}`** (all `u, v : Code`, `1 ≤ r`, `k : ℕ`). -/
theorem two_invariant_pair_rightApp_compPow_comp_right
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (.comp (compPowCode u k) v) r, compPowCode u k} : Set Code) P := by
  refine (two_invariant_pair_rightApp_compPow_iff z z' u (.comp (compPowCode u k) v) hr k).mpr ?_ P
  have hsym₁ : Coinc (RealizeQiSource.eval (universeComp ho) z (.comp (compPowCode u k) v))
      (RealizeQiSource.eval (universeComp ho) z (compPowCode u k)) ↔
      Coinc (RealizeQiSource.eval (universeComp ho) z (compPowCode u k))
        ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z (compPowCode u k))
          (RealizeQiSource.eval (universeComp ho) z v)) := by
    simp only [Coinc, RealizeQiSource.eval, max_comm, eq_comm]
  have hsym₂ : Coinc (RealizeQiSource.eval (universeComp ho') z' (.comp (compPowCode u k) v))
      (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k)) ↔
      Coinc (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k))
        ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k))
          (RealizeQiSource.eval (universeComp ho') z' v)) := by
    simp only [Coinc, RealizeQiSource.eval, max_comm, eq_comm]
  rw [hsym₁, hsym₂, coinc_comp_right_iff, coinc_comp_right_iff]
  exact crit_lt_iff_movers' z z' (compPowCode u k) v

/-- **Unconditional All-`(r, k, n)` `Fin 2` Invariance for
`{rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k}`** (all `u, v : Code`, `1 ≤ r`, `k : ℕ`). -/
theorem two_invariant_pair_rightApp_compPow_comp_left
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({rightAppCode u (.comp v (compPowCode u k)) r, compPowCode u k} : Set Code) P := by
  refine (two_invariant_pair_rightApp_compPow_iff z z' u (.comp v (compPowCode u k)) hr k).mpr ?_ P
  have hsym₁ : Coinc (RealizeQiSource.eval (universeComp ho) z (.comp v (compPowCode u k)))
      (RealizeQiSource.eval (universeComp ho) z (compPowCode u k)) ↔
      Coinc (RealizeQiSource.eval (universeComp ho) z (compPowCode u k))
        ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z v)
          (RealizeQiSource.eval (universeComp ho) z (compPowCode u k))) := by
    simp only [Coinc, RealizeQiSource.eval, max_comm, eq_comm]
  have hsym₂ : Coinc (RealizeQiSource.eval (universeComp ho') z' (.comp v (compPowCode u k)))
      (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k)) ↔
      Coinc (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k))
        ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' v)
          (RealizeQiSource.eval (universeComp ho') z' (compPowCode u k))) := by
    simp only [Coinc, RealizeQiSource.eval, max_comm, eq_comm]
  rw [hsym₁, hsym₂, coinc_comp_left_iff, coinc_comp_left_iff]
  exact act_crit_lt_iff_movers' z z' (compPowCode u k) v

/-- **Unconditional All-`n` `Fin 2` Invariance for `{.app u u, .comp u v}`**
(all `u, v : Code`, zero critical-point hypotheses). -/
theorem two_invariant_pair_selfApp_comp
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app u u, .comp u v} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app u u, .comp u v} : Set Code) P := by
  have hne : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app u u)) ≠
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.comp u v)) :=
    (crit_comp_lt_selfApp _ _).ne'
  refine (two_invariant_pair_app_comp_of_crit_ne_iff z z' u u v hne).mpr ?_ P
  change Coinc (RealizeQiSource.eval (universeComp ho) z u)
      ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z v)
        (RealizeQiSource.eval (universeComp ho) z u)) ↔
    Coinc (RealizeQiSource.eval (universeComp ho') z' u)
      ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' v)
        (RealizeQiSource.eval (universeComp ho') z' u))
  rw [coinc_comp_left_iff, coinc_comp_left_iff]
  exact act_crit_lt_iff_movers' z z' u v

/-- **Unconditional All-`n` `Fin 2` Invariance for `{.app u (.app v u), .comp u v}`**
(all `u, v : Code`, zero critical-point hypotheses). -/
theorem two_invariant_pair_app_app_comp
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (u v : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app u (.app v u), .comp u v} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app u (.app v u), .comp u v} : Set Code) P := by
  have hne : (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (.app u (.app v u))) ≠
      (universeAlgebra ho).crit
        (RealizeQiSource.eval (universeComp ho) z (.comp u v)) :=
    (crit_comp_lt_app_app _ _).ne'
  refine (two_invariant_pair_app_comp_of_crit_ne_iff z z' u (.app v u) v hne).mpr ?_ P
  have h1 : Coinc (RealizeQiSource.eval (universeComp ho) z (.app v u))
        (RealizeQiSource.eval (universeComp ho) z (.comp v u)) ↔
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) <
        (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z v) :=
    GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff _ _
  have h2 : Coinc (RealizeQiSource.eval (universeComp ho') z' (.app v u))
        (RealizeQiSource.eval (universeComp ho') z' (.comp v u)) ↔
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u) <
        (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' v) :=
    GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff _ _
  rw [h1, h2]
  exact crit_lt_iff_movers' z z' u v

end Fin2Families

#print axioms act_app_eq_act_iff_exists
#print axioms coinc_app_comp_adj
#print axioms coinc_rightApp_compPow_iff
#print axioms coinc_compPowMover_compPowMover_iff
#print axioms coinc_rightApp_compPow_compPow_iff
#print axioms coinc_selfApp_comp_iff
#print axioms coinc_app_app_comp_iff
#print axioms crit_rightAppMover_ne_compPow
#print axioms crit_comp_lt_selfApp
#print axioms crit_comp_lt_app_app
#print axioms two_invariant_pair_app_comp_of_crit_ne_iff
#print axioms two_invariant_pair_rightApp_compPow_iff
#print axioms two_invariant_pair_rightApp_compPow_compPow
#print axioms two_invariant_pair_rightApp_compPow_comp_right
#print axioms two_invariant_pair_rightApp_compPow_comp_left
#print axioms two_invariant_pair_selfApp_comp
#print axioms two_invariant_pair_app_app_comp

end LogicUnity.CrossRepo.GeminiRecoverAppCompAdjunction
