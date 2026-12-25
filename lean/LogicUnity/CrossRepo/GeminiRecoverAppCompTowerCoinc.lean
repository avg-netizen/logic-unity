import LogicUnity.CrossRepo.GeminiRecoverMultiPoints
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2

/-!
# RECOVER: Universal Application-vs-Composition & Right-Self-Iteration Coincidence Laws and Unconditional All-`n` `Fin 2` Invariance

Advances Row 12 / Row 24 (`RECOVER`, `BLOCKED-OPUS56.md`, `ROW-12-RECOVER.md`) with general,
stage-independent (`∀ n`), `Leveled`-free algebraic laws for strong movers at arbitrary limit
ranks `o, o'`, together with unconditional all-`n` `Fin 2` pattern invariance for five infinite
two-code families and general left-composition cancellation:

1. **Application-vs-Composition Dichotomy**:
   - `act_app_eq_act_comp_iff`: `(a · b)(x) = (a ∘ b)(x) ↔ x < crit a`.
   - `act_app_lt_act_comp_iff`: `(a · b)(x) < (a ∘ b)(x) ↔ crit a ≤ x`.
   - `coinc_app_comp_iff`: `Coinc (a · b) (a ∘ b) ↔ crit b < crit a`.
   - `two_invariant_pair_app_comp`: unconditional `Fin 2` invariance for `{.app w₁ w₂, .comp w₁ w₂}`.
2. **Unconditional Left-Composition Cancellation**:
   - `coinc_comp_left_iff`:
     `Coinc (a ∘ b₁) (a ∘ b₂) ↔ (crit a < crit b₁ ∧ crit a < crit b₂) ∨ Coinc b₁ b₂`.
   - `two_invariant_comp_left_of_lt_crit` & `two_invariant_comp_left_cancel_iff_general`:
     unconditional `Fin 2` invariance when `crit a < crit w₁ ∧ crit a < crit w₂`, and exact
     reduction to `{w₁, w₂}` otherwise (weakening `crit w₁, crit w₂ ≤ crit a` to
     `¬ (crit a < crit w₁ ∧ crit a < crit w₂)`).
3. **Unconditional Self-Application-Composition Invariance** (removing all `crit u` hypotheses):
   - `coinc_self_app_comp_right_iff`: `Coinc a (a · (a ∘ u)) ↔ crit a < crit u`.
   - `coinc_self_app_comp_left_iff`: `Coinc a (a · (u ∘ a)) ↔ a(crit a) < crit u`.
   - `two_invariant_pair_app_comp_right_uncond`: `{w₁, .app w₁ (.comp w₁ u)}`.
   - `two_invariant_pair_app_comp_left_uncond`: `{w₁, .app w₁ (.comp u w₁)}`.
4. **Simplicial & Antitone Right-Self-Iteration Tower Laws**:
   - `rightSelfMover_app_eq`: `g_m · g_k = g_{k+1}` for all `m ≤ k`.
   - `rightSelfMover_simplicial`: `g_{k+1}(g_m(x)) = g_m(g_k(x))` for all `m ≤ k`.
   - `rightSelfMover_antitone`: `g_k(x) ≤ g_m(x)` for all `m ≤ k`.
   - `coinc_rightSelfMover`: `Coinc g_{r₁} g_{r₂}` holds for all `r₁, r₂ : ℕ`.
   - `coinc_compPow_rightSelfMover_iff`: `Coinc g^[m+1] g_r ↔ m = 0`.
   - `two_invariant_rightSelfIter_pair` & `two_invariant_compPow_rightSelfIter`:
     unconditional all-`n` `Fin 2` invariance for `{rightSelfIter w r₁, rightSelfIter w r₂}`
     and `{compPow w m, rightSelfIter w r}`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open scoped Classical

universe u v

/-! ## Section 1. Code Constructors & Universal Mover Coincidence Laws -/

/-- Right-nested `(r + 1)`-fold self-application `w · (w · ... · w)`. -/
def rightSelfIter (w : Code) : ℕ → Code
  | 0 => w
  | r + 1 => .app w (rightSelfIter w r)

/-- Right-nested `(m + 1)`-fold self-composition `w ∘ (w ∘ ... ∘ w)`. -/
def compPow (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .comp w (compPow w m)

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Coincidence of two strong movers on their common moved domain `[max (crit a) (crit b), o)`. -/
def Coinc (a b : Self ho) : Prop :=
  ∃ x : Set.Iio o, max ((Alg).crit a) ((Alg).crit b) ≤ x ∧ (Alg).act a x = (Alg).act b x

theorem act_gt_self_of_crit_le (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    x < (Alg).act g x :=
  lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
    (fun heq => hx.not_gt ((RoadRecover.fixed_iff g x).mp heq.symm))

theorem act_isCrit (h g : Self ho) :
    ∃ u : Self ho, (Alg).crit u = (Alg).act h ((Alg).crit g) :=
  ⟨(Alg).app h g, (Alg).crit_app h g⟩

theorem add_lt_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val + β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact GeminiRecoverUnrelatedMovers2.add_lt_crit u hα hβ

theorem kappa_strictMono (g : Self ho) : StrictMono (kappa Alg g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (Alg).crit_lt g
  | succ k ih => exact (Alg).act_strictMono g ih

theorem kappa_ge_crit (g : Self ho) (r : ℕ) : (Alg).crit g ≤ kappa Alg g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

theorem crit_comp_eq_min (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) = min ((Alg).crit a) ((Alg).crit b) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · by_contra! hlt
      have hfix : (Alg).act ((Cmp).comp a b) ((Alg).crit a) = (Alg).crit a :=
        (Alg).crit_fix _ _ hlt
      rw [(Cmp).act_comp] at hfix
      have hge : (Alg).crit a ≤ (Alg).act b ((Alg).crit a) :=
        ((Alg).act_strictMono b).le_apply
      have hgt : (Alg).crit a < (Alg).act a ((Alg).act b ((Alg).crit a)) :=
        ((Alg).crit_lt a).trans_le (((Alg).act_strictMono a).monotone hge)
      exact hgt.ne' hfix
    · by_contra! hlt
      have hfix : (Alg).act ((Cmp).comp a b) ((Alg).crit b) = (Alg).crit b :=
        (Alg).crit_fix _ _ hlt
      rw [(Cmp).act_comp] at hfix
      have hgt : (Alg).crit b < (Alg).act a ((Alg).act b ((Alg).crit b)) :=
        ((Alg).crit_lt b).trans_le ((Alg).act_strictMono a).le_apply
      exact hgt.ne' hfix
  · by_contra! hlt
    have hlt_a : (Alg).crit ((Cmp).comp a b) < (Alg).crit a := hlt.trans_le (min_le_left _ _)
    have hlt_b : (Alg).crit ((Cmp).comp a b) < (Alg).crit b := hlt.trans_le (min_le_right _ _)
    have hfix : (Alg).act ((Cmp).comp a b) ((Alg).crit ((Cmp).comp a b)) =
        (Alg).crit ((Cmp).comp a b) := by
      rw [(Cmp).act_comp, (Alg).crit_fix b _ hlt_b, (Alg).crit_fix a _ hlt_a]
    exact ((Alg).crit_lt ((Cmp).comp a b)).ne' hfix

/-! ### 1.1 Application-vs-Composition Dichotomy -/

/-- **Universal Application-vs-Composition Equality Law**:
    `(a · b)(x) = (a ∘ b)(x)` holds if and only if `x < crit a`. -/
theorem act_app_eq_act_comp_iff (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act ((Cmp).comp a b) x ↔ x < (Alg).crit a := by
  rw [(Cmp).act_comp, ← (Alg).act_app a b x, ((Alg).act_strictMono ((Alg).app a b)).injective.eq_iff,
      eq_comm, RoadRecover.fixed_iff]

/-- **Universal Application-vs-Composition Strict Inequality**:
    `(a · b)(x) < (a ∘ b)(x)` holds if and only if `crit a ≤ x`. -/
theorem act_app_lt_act_comp_iff (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x < (Alg).act ((Cmp).comp a b) x ↔ (Alg).crit a ≤ x := by
  rw [(Cmp).act_comp, ← (Alg).act_app a b x, ((Alg).act_strictMono ((Alg).app a b)).lt_iff_lt]
  constructor
  · intro hlt
    by_contra! hx
    exact hlt.ne ((Alg).crit_fix a x hx).symm
  · exact act_gt_self_of_crit_le a

theorem act_app_le_act_comp (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x ≤ (Alg).act ((Cmp).comp a b) x := by
  rcases lt_or_ge x ((Alg).crit a) with h | h
  · exact ((act_app_eq_act_comp_iff a b x).mpr h).le
  · exact ((act_app_lt_act_comp_iff a b x).mpr h).le

/-- **Universal Application-vs-Composition Coincidence Dichotomy**:
    `a · b` and `a ∘ b` coincide on their common moved domain iff `crit b < crit a`. -/
theorem coinc_app_comp_iff (a b : Self ho) :
    Coinc ((Alg).app a b) ((Cmp).comp a b) ↔ (Alg).crit b < (Alg).crit a := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxlt : x < (Alg).crit a := (act_app_eq_act_comp_iff a b x).mp heq
    have hcx : (Alg).crit ((Cmp).comp a b) ≤ x := (le_max_right _ _).trans hx
    rw [crit_comp_eq_min] at hcx
    have hmin_lt : min ((Alg).crit a) ((Alg).crit b) < (Alg).crit a := hcx.trans_lt hxlt
    by_contra! hge
    rw [min_eq_left hge] at hmin_lt
    exact lt_irrefl _ hmin_lt
  · intro hba
    refine ⟨(Alg).crit b, ?_, (act_app_eq_act_comp_iff a b ((Alg).crit b)).mpr hba⟩
    rw [(Alg).crit_app, (Alg).crit_fix a _ hba, crit_comp_eq_min, min_eq_right hba.le, max_self]

theorem app_comp_ne_at_crit_left (a b : Self ho) :
    (Alg).act ((Alg).app a b) ((Alg).crit a) ≠ (Alg).act ((Cmp).comp a b) ((Alg).crit a) :=
  ((act_app_lt_act_comp_iff a b ((Alg).crit a)).mpr le_rfl).ne

/-! ### 1.2 Unconditional Left-Composition Cancellation -/

/-- **Universal Left-Composition Coincidence Law (zero critical-point hypotheses)**:
    `a ∘ b₁` and `a ∘ b₂` coincide on their common moved domain iff either `crit a` lies
    strictly below both `crit b₁` and `crit b₂` (in which case `x = crit a` witnesses
    coincidence) or `b₁` and `b₂` already coincide on their own common moved domain. -/
theorem coinc_comp_left_iff (a b₁ b₂ : Self ho) :
    Coinc ((Cmp).comp a b₁) ((Cmp).comp a b₂) ↔
      ((Alg).crit a < (Alg).crit b₁ ∧ (Alg).crit a < (Alg).crit b₂) ∨ Coinc b₁ b₂ := by
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [(Cmp).act_comp, (Cmp).act_comp] at heq
    have hbeq : (Alg).act b₁ x = (Alg).act b₂ x := ((Alg).act_strictMono a).injective heq
    rw [crit_comp_eq_min, crit_comp_eq_min] at hx
    by_cases hboth : (Alg).crit a < (Alg).crit b₁ ∧ (Alg).crit a < (Alg).crit b₂
    · exact Or.inl hboth
    · right
      refine ⟨x, ?_, hbeq⟩
      rw [max_le_iff]
      have hx1 : min ((Alg).crit a) ((Alg).crit b₁) ≤ x := (le_max_left _ _).trans hx
      have hx2 : min ((Alg).crit a) ((Alg).crit b₂) ≤ x := (le_max_right _ _).trans hx
      by_cases hb1 : (Alg).crit b₁ ≤ (Alg).crit a
      · have hle1 : (Alg).crit b₁ ≤ x := by rwa [min_eq_right hb1] at hx1
        have hgt1 : x < (Alg).act b₁ x := act_gt_self_of_crit_le b₁ hle1
        have hle2 : (Alg).crit b₂ ≤ x := by
          by_contra! hlt2
          exact hgt1.ne' (hbeq.trans ((Alg).crit_fix b₂ x hlt2))
        exact ⟨hle1, hle2⟩
      · push Not at hb1
        have hb2 : (Alg).crit b₂ ≤ (Alg).crit a := by
          by_contra! hlt2
          exact hboth ⟨hb1, hlt2⟩
        have hle2 : (Alg).crit b₂ ≤ x := by rwa [min_eq_right hb2] at hx2
        have hgt2 : x < (Alg).act b₂ x := act_gt_self_of_crit_le b₂ hle2
        have hle1 : (Alg).crit b₁ ≤ x := by
          by_contra! hlt1
          exact hgt2.ne' (hbeq.symm.trans ((Alg).crit_fix b₁ x hlt1))
        exact ⟨hle1, hle2⟩
  · rintro (⟨h1, h2⟩ | ⟨x, hx, heq⟩)
    · refine ⟨(Alg).crit a, ?_, ?_⟩
      · rw [crit_comp_eq_min, crit_comp_eq_min, min_eq_left h1.le, min_eq_left h2.le, max_self]
      · rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).crit_fix b₁ _ h1, (Alg).crit_fix b₂ _ h2]
    · refine ⟨x, ?_, ?_⟩
      · rw [crit_comp_eq_min, crit_comp_eq_min]
        exact max_le ((min_le_right _ _).trans ((le_max_left _ _).trans hx))
                     ((min_le_right _ _).trans ((le_max_right _ _).trans hx))
      · rw [(Cmp).act_comp, (Cmp).act_comp, heq]

/-! ### 1.3 Unconditional Self-Application-Composition Coincidence Laws -/

/-- Exact coincidence pullback for `(a, a · b)` with zero critical-point hypotheses. -/
theorem coinc_self_app_iff (a b : Self ho) :
    Coinc a ((Alg).app a b) ↔
      ∃ y : Set.Iio o, (Alg).crit a ≤ y ∧ (Alg).act a y = (Alg).act b y := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxa : (Alg).crit a ≤ x := (le_max_left _ _).trans hx
    obtain ⟨hx_eq, hbx⟩ := (GeminiRecoverUnrelatedMovers2.act_app_eq_act_iff a b x x).mp heq.symm
    let y := GeminiRecoverUnrelatedMovers2.adj b x
    have hay : (Alg).act a y = x := hx_eq.symm
    have hby : (Alg).act b y = x := hbx
    have hya : (Alg).crit a ≤ y := by
      by_contra! hlt
      have hfix : (Alg).act a y = y := (Alg).crit_fix a y hlt
      exact hxa.not_gt (by rw [← hay, hfix]; exact hlt)
    exact ⟨y, hya, hay.trans hby.symm⟩
  · rintro ⟨y, hya, heq⟩
    let x := (Alg).act a y
    have hxa : (Alg).crit a ≤ x := hya.trans ((Alg).act_strictMono a).le_apply
    have hxb : (Alg).crit ((Alg).app a b) ≤ x := by
      rw [(Alg).crit_app]
      have hby_gt : y < (Alg).act b y := heq ▸ act_gt_self_of_crit_le a hya
      have hby_ge : (Alg).crit b ≤ y := by
        by_contra! hlt
        exact hby_gt.ne' ((Alg).crit_fix b y hlt)
      exact ((Alg).act_strictMono a).monotone hby_ge
    refine ⟨x, max_le hxa hxb, ?_⟩
    change (Alg).act a ((Alg).act a y) = (Alg).act ((Alg).app a b) ((Alg).act a y)
    rw [(Alg).act_app, heq]

/-- **Unconditional Right-Composition Self-Application Coincidence**:
    `a` and `a · (a ∘ u)` coincide on their common moved domain iff `crit a < crit u`. -/
theorem coinc_self_app_comp_right_iff (a u : Self ho) :
    Coinc a ((Alg).app a ((Cmp).comp a u)) ↔ (Alg).crit a < (Alg).crit u := by
  rw [coinc_self_app_iff]
  constructor
  · rintro ⟨y, hya, heq⟩
    rw [(Cmp).act_comp] at heq
    have huy : (Alg).act u y = y := ((Alg).act_strictMono a).injective heq.symm
    exact hya.trans_lt ((RoadRecover.fixed_iff u y).mp huy)
  · intro hau
    refine ⟨(Alg).crit a, le_rfl, ?_⟩
    rw [(Cmp).act_comp, (Alg).crit_fix u _ hau]

/-- **Unconditional Left-Composition Self-Application Coincidence**:
    `a` and `a · (u ∘ a)` coincide on their common moved domain iff `a(crit a) < crit u`. -/
theorem coinc_self_app_comp_left_iff (a u : Self ho) :
    Coinc a ((Alg).app a ((Cmp).comp u a)) ↔ (Alg).act a ((Alg).crit a) < (Alg).crit u := by
  rw [coinc_self_app_iff]
  constructor
  · rintro ⟨y, hya, heq⟩
    rw [(Cmp).act_comp] at heq
    have hlt : (Alg).act a y < (Alg).crit u := (RoadRecover.fixed_iff u _).mp heq.symm
    exact (((Alg).act_strictMono a).monotone hya).trans_lt hlt
  · intro hlt
    refine ⟨(Alg).crit a, le_rfl, ?_⟩
    rw [(Cmp).act_comp, (Alg).crit_fix u _ hlt]

/-! ### 1.4 Simplicial & Antitone Right-Self-Iteration Tower Laws -/

/-- Right-nested `(r + 1)`-fold self-application of a strong mover `g`. -/
noncomputable def rightSelfMover (g : Self ho) : ℕ → Self ho
  | 0 => g
  | r + 1 => (Alg).app g (rightSelfMover g r)

/-- Right-nested `(m + 1)`-fold self-composition of a strong mover `g`. -/
noncomputable def compPowMover (g : Self ho) : ℕ → Self ho
  | 0 => g
  | m + 1 => (Cmp).comp g (compPowMover g m)

theorem eval_rightSelfIter (z : Self ho) (w : Code) (r : ℕ) :
    RealizeQiSource.eval Cmp z (rightSelfIter w r) =
      rightSelfMover (RealizeQiSource.eval Cmp z w) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (Alg).app (RealizeQiSource.eval Cmp z w)
        (RealizeQiSource.eval Cmp z (rightSelfIter w r)) =
      (Alg).app (RealizeQiSource.eval Cmp z w) (rightSelfMover (RealizeQiSource.eval Cmp z w) r)
    rw [ih]

theorem eval_compPow (z : Self ho) (w : Code) (m : ℕ) :
    RealizeQiSource.eval Cmp z (compPow w m) =
      compPowMover (RealizeQiSource.eval Cmp z w) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Cmp).comp (RealizeQiSource.eval Cmp z w)
        (RealizeQiSource.eval Cmp z (compPow w m)) =
      (Cmp).comp (RealizeQiSource.eval Cmp z w) (compPowMover (RealizeQiSource.eval Cmp z w) m)
    rw [ih]

theorem act_compPowMover (g : Self ho) (m : ℕ) (x : Set.Iio o) :
    (Alg).act (compPowMover g m) x = ((Alg).act g)^[m + 1] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Alg).act ((Cmp).comp g (compPowMover g m)) x = _
    rw [(Cmp).act_comp, ih, ← Function.iterate_succ_apply' ((Alg).act g) (m + 1) x]

theorem crit_compPowMover (g : Self ho) (m : ℕ) :
    (Alg).crit (compPowMover g m) = (Alg).crit g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Alg).crit ((Cmp).comp g (compPowMover g m)) = (Alg).crit g
    rw [crit_comp_eq_min, ih, min_self]

theorem crit_rightSelfMover (g : Self ho) (r : ℕ) :
    (Alg).crit (rightSelfMover g r) = kappa Alg g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (Alg).crit ((Alg).app g (rightSelfMover g r)) = (Alg).act g (kappa Alg g r)
    rw [(Alg).crit_app, ih]

/-- **Universal Left-Distributive Tower Identity**:
    for all `m ≤ k`, `g_m · g_k = g_{k+1}`. -/
theorem rightSelfMover_app_eq (g : Self ho) :
    ∀ {m k : ℕ}, m ≤ k →
      (Alg).app (rightSelfMover g m) (rightSelfMover g k) = rightSelfMover g (k + 1)
  | 0, _, _ => rfl
  | m + 1, k + 1, hmk => by
    have hle : m ≤ k := Nat.le_of_succ_le_succ hmk
    change (Alg).app ((Alg).app g (rightSelfMover g m)) ((Alg).app g (rightSelfMover g k)) =
      (Alg).app g (rightSelfMover g (k + 1))
    rw [← (Alg).ld g (rightSelfMover g m) (rightSelfMover g k), rightSelfMover_app_eq g hle]

/-- **Universal Simplicial / Thompson Face-Map Identity**:
    for all `m ≤ k` and every `x < o`, `g_{k+1}(g_m(x)) = g_m(g_k(x))`. -/
theorem rightSelfMover_simplicial (g : Self ho) {m k : ℕ} (hmk : m ≤ k) (x : Set.Iio o) :
    (Alg).act (rightSelfMover g (k + 1)) ((Alg).act (rightSelfMover g m) x) =
      (Alg).act (rightSelfMover g m) ((Alg).act (rightSelfMover g k) x) := by
  rw [← rightSelfMover_app_eq g hmk, (Alg).act_app]

/-- **Universal Antitone Law for Right-Self-Iteration**:
    for all `m ≤ k` and every `x < o`, `g_k(x) ≤ g_m(x)`. -/
theorem rightSelfMover_antitone (g : Self ho) {m k : ℕ} (hmk : m ≤ k) (x : Set.Iio o) :
    (Alg).act (rightSelfMover g k) x ≤ (Alg).act (rightSelfMover g m) x := by
  induction hmk with
  | refl => exact le_rfl
  | @step r hmr ih =>
    have hstep : (Alg).act (rightSelfMover g (r + 1)) x ≤ (Alg).act (rightSelfMover g r) x := by
      rw [← rightSelfMover_app_eq g (le_refl r)]
      exact GeminiRecoverUnrelatedMovers2.self_app_le (rightSelfMover g r) x
    exact hstep.trans ih

/-- Every `g_m` (`m ≤ k`) shifts `κ_k` to `κ_{k+1}`. -/
theorem rightSelfMover_act_kappa (g : Self ho) :
    ∀ {m k : ℕ}, m ≤ k →
      (Alg).act (rightSelfMover g m) (kappa Alg g k) = kappa Alg g (k + 1)
  | 0, _, _ => rfl
  | m + 1, k + 1, hmk => by
    have hle : m ≤ k := Nat.le_of_succ_le_succ hmk
    change (Alg).act ((Alg).app g (rightSelfMover g m)) ((Alg).act g (kappa Alg g k)) =
      (Alg).act g (kappa Alg g (k + 1))
    rw [(Alg).act_app, rightSelfMover_act_kappa g hle]

/-- **Every pair in the right-self-iteration tower coincides** (at `κ_{max r₁ r₂}`). -/
theorem coinc_rightSelfMover (g : Self ho) (r₁ r₂ : ℕ) :
    Coinc (rightSelfMover g r₁) (rightSelfMover g r₂) := by
  refine ⟨kappa Alg g (max r₁ r₂), ?_, ?_⟩
  · rw [crit_rightSelfMover, crit_rightSelfMover]
    exact max_le ((kappa_strictMono g).monotone (le_max_left r₁ r₂))
                 ((kappa_strictMono g).monotone (le_max_right r₁ r₂))
  · rw [rightSelfMover_act_kappa g (le_max_left r₁ r₂),
        rightSelfMover_act_kappa g (le_max_right r₁ r₂)]

/-- **Exact Coincidence Dichotomy between Composition Powers and Right-Self-Iteration**:
    `g^[m+1]` and `g_r` coincide on their common moved domain iff `m = 0`. -/
theorem coinc_compPow_rightSelfMover_iff (g : Self ho) (m r : ℕ) :
    Coinc (compPowMover g m) (rightSelfMover g r) ↔ m = 0 := by
  constructor
  · rintro ⟨x, hx, heq⟩
    by_contra hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hxg : (Alg).crit g ≤ x := by
      have h1 : (Alg).crit (compPowMover g m) ≤ x := (le_max_left _ _).trans hx
      rwa [crit_compPowMover] at h1
    have hle : (Alg).act (rightSelfMover g r) x ≤ (Alg).act g x :=
      rightSelfMover_antitone g (Nat.zero_le r) x
    have hgt : (Alg).act g x < (Alg).act (compPowMover g m) x := by
      rw [act_compPowMover]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hgx_ge : (Alg).crit g ≤ (Alg).act g x :=
        hxg.trans ((Alg).act_strictMono g).le_apply
      have hstep : (Alg).act g x < ((Alg).act g)^[2] x :=
        act_gt_self_of_crit_le g hgx_ge
      have hmono : ∀ t : ℕ, ((Alg).act g)^[2] x ≤ ((Alg).act g)^[t + 2] x := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          rw [show t + 1 + 2 = (t + 2) + 1 by omega,
              Function.iterate_succ_apply' ((Alg).act g) (t + 2) x]
          exact ih.trans ((Alg).act_strictMono g).le_apply
      exact hstep.trans_le (hmono k)
    exact (hle.trans_lt hgt).ne heq.symm
  · rintro rfl
    exact coinc_rightSelfMover g 0 r

/-! ### 1.5 Separation and Critical-Orbit Witness Helpers -/

theorem exists_kappa_lt_crit_le_act (g h : Self ho) (hgh : (Alg).crit g < (Alg).crit h) :
    ∃ r : ℕ, (Alg).crit g ≤ kappa Alg g r ∧
      kappa Alg g r < (Alg).crit h ∧
      (Alg).crit h ≤ (Alg).act g (kappa Alg g r) := by
  have hex : ∃ n : ℕ, (Alg).crit h < kappa Alg g n := by
    obtain ⟨n, hn⟩ := orbit_cofinal g ((Alg).crit h)
    exact ⟨n, hn⟩
  let k := Nat.find hex
  have hk_spec : (Alg).crit h < kappa Alg g k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_spec
    exact hgh.asymm hk_spec
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hm_le : kappa Alg g m ≤ (Alg).crit h :=
    not_lt.mp (Nat.find_min hex (show m < k by omega))
  rcases hm_le.eq_or_lt with hmeq | hmlt
  · have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hmeq
      exact hgh.ne hmeq
    let r := m - 1
    have hr_succ : r + 1 = m := by omega
    refine ⟨r, kappa_ge_crit g r, ?_, ?_⟩
    · rw [← hmeq, ← hr_succ]
      exact kappa_strictMono g (Nat.lt_succ_self r)
    · change (Alg).crit h ≤ kappa Alg g (r + 1)
      rw [hr_succ, hmeq]
  · refine ⟨m, kappa_ge_crit g m, hmlt, ?_⟩
    change (Alg).crit h ≤ kappa Alg g (m + 1)
    rw [hm_succ]
    exact hk_spec.le

theorem exists_ge_max_crit_act_ne (g h : Self ho) (hne : (Alg).crit g ≠ (Alg).crit h) :
    ∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧
      (Alg).act g x ≠ (Alg).act h x := by
  have aux : ∀ a b : Self ho, (Alg).crit a < (Alg).crit b →
      ∃ x : Set.Iio o, (Alg).crit b ≤ x ∧ (Alg).act a x ≠ (Alg).act b x := by
    intro a b hab
    by_cases h0 : (Alg).act a ((Alg).crit b) ≠ (Alg).act b ((Alg).crit b)
    · exact ⟨(Alg).crit b, le_rfl, h0⟩
    · push Not at h0
      have hsum_lt_b1 : ((Alg).crit b).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val :=
        add_lt_of_isCrit (act_isCrit b b) ((Alg).crit_lt b) (hab.trans ((Alg).crit_lt b))
      have hsum_lt_o : ((Alg).crit b).val + ((Alg).crit a).val < o :=
        hsum_lt_b1.trans ((Alg).act b ((Alg).crit b)).prop
      let x : Set.Iio o := ⟨((Alg).crit b).val + ((Alg).crit a).val, hsum_lt_o⟩
      refine ⟨x, Subtype.coe_le_coe.mp le_self_add, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      rw [GeminiRecoverUnrelatedMovers2.act_add a ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          GeminiRecoverUnrelatedMovers2.act_add b ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          h0, (Alg).crit_fix b ((Alg).crit a) hab] at hval
      have hlt : ((Alg).act b ((Alg).crit b)).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val + ((Alg).act a ((Alg).crit a)).val :=
        (add_lt_add_iff_left _).mpr (Subtype.coe_lt_coe.mpr ((Alg).crit_lt a))
      exact hlt.ne' hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx, hact⟩ := aux g h hlt
    exact ⟨x, max_le (hlt.le.trans hx) hx, hact⟩
  · obtain ⟨x, hx, hact⟩ := aux h g hgt
    exact ⟨x, max_le hx (hgt.le.trans hx), hact.symm⟩

end MoverLaws

/-! ## Section 2. Cross-Rank Critical Transfer & `Fin 2` Coincidence Criterion -/

section Fin2Criterion

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)
local notation "γ'" => RealizeAbstractTables.gamma (universeAlgebra ho')

theorem crit_lt_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z w₁) < (Alg).crit (RealizeQiSource.eval Cmp z w₂) ↔
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) := by
  have h1 := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₁
  have h2 := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₂
  have h1' := RealizeQiUniversality.critical (levelled z) z' (universeLaws ho') w₁
  have h2' := RealizeQiUniversality.critical (levelled z) z' (universeLaws ho') w₂
  rw [h1, h2, h1', h2',
      (RealizeAbstractTables.strict Alg z).lt_iff_lt,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]

theorem crit_eq_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z w₁) = (Alg).crit (RealizeQiSource.eval Cmp z w₂) ↔
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) := by
  have h1 := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₁
  have h2 := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₂
  have h1' := RealizeQiUniversality.critical (levelled z) z' (universeLaws ho') w₁
  have h2' := RealizeQiUniversality.critical (levelled z) z' (universeLaws ho') w₂
  rw [h1, h2, h1', h2',
      (RealizeAbstractTables.strict Alg z).injective.eq_iff,
      (RealizeAbstractTables.strict Alg' z').injective.eq_iff]

theorem act_gamma_eq_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) (k : ℕ) :
    (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) =
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) ↔
      (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) =
        (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) := by
  have h1 := RealizeQiUniversality.action (levelled z) z (universeLaws ho) w₁ k
  have h2 := RealizeQiUniversality.action (levelled z) z (universeLaws ho) w₂ k
  have h1' := RealizeQiUniversality.action (levelled z) z' (universeLaws ho') w₁ k
  have h2' := RealizeQiUniversality.action (levelled z) z' (universeLaws ho') w₂ k
  rw [h1, h2, h1', h2',
      (RealizeAbstractTables.strict Alg z).injective.eq_iff,
      (RealizeAbstractTables.strict Alg' z').injective.eq_iff]

/-- Separation predicate for a pair of codes `(w₁, w₂)` at mover `z`. -/
def PairSep (z : Self ho) (w₁ w₂ : Code) : Prop :=
  (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
    RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)

private theorem exists_ge_max_crit_act_ne_of_sep (z : Self ho) (w₁ w₂ : Code)
    (hsep : PairSep z w₁ w₂)
    (hne : RealizeQiSource.eval Cmp z w₁ ≠ RealizeQiSource.eval Cmp z w₂) :
    ∃ x : Set.Iio o,
      max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) x := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  rcases hsep with hcrit | heq | ⟨k, hk⟩
  · exact exists_ge_max_crit_act_ne g h hcrit
  · exact absurd heq hne
  · by_cases hcrit : (Alg).crit g ≠ (Alg).crit h
    · exact exists_ge_max_crit_act_ne g h hcrit
    · push Not at hcrit
      have hge : (Alg).crit g ≤ γ z k := by
        by_contra! hlt
        have h1 : (Alg).act g (γ z k) = γ z k := (Alg).crit_fix g _ hlt
        have h2 : (Alg).act h (γ z k) = γ z k := (Alg).crit_fix h _ (hcrit ▸ hlt)
        exact hk (h1.trans h2.symm)
      exact ⟨γ z k, max_le hge (hcrit ▸ hge), hk⟩

private theorem two_pair_single_edge_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (hsep : PairSep z w₁ w₂) (P : Pattern (Fin 2))
    (h01 : P.lt 0 1) (he1 : P.move w₁ 0 1) (hne2 : ¬ P.move w₂ 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
      ¬ P.move w₂ 1 0 ∧
      ((P.move w₂ 0 0 ∧ P.move w₂ 1 1 ∧
          (Alg).act (RealizeQiSource.eval Cmp z w₁)
            ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          (Alg).crit (RealizeQiSource.eval Cmp z w₁) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          RealizeQiSource.eval Cmp z w₁ ≠ RealizeQiSource.eval Cmp z w₂)) := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  have hw1 : w₁ ∈ ({w₁, w₂} : Set Code) := by simp
  have hw2 : w₂ ∈ ({w₁, w₂} : Set Code) := by simp
  constructor
  · rintro ⟨x, hx⟩
    have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hx.2 w₁ hw1 0 1).mpr he1
    have hgx0_ge : (Alg).crit g ≤ x 0 := by
      by_contra! hlt
      exact hx01.ne (((Alg).crit_fix g (x 0) hlt).symm.trans hgx0)
    have hnot_w1_00 : ¬ P.move w₁ 0 0 := fun hm =>
      hx01.ne (((hx.2 w₁ hw1 0 0).mpr hm).symm.trans hgx0)
    have hnot_w1_10 : ¬ P.move w₁ 1 0 := fun hm =>
      hx01.not_ge (((hx.2 w₁ hw1 1 0).mpr hm) ▸ ((Alg).act_strictMono g).le_apply)
    have hnot_w1_11 : ¬ P.move w₁ 1 1 := fun hm =>
      (hgx0_ge.trans_lt hx01).not_gt ((RoadRecover.fixed_iff g (x 1)).mp ((hx.2 w₁ hw1 1 1).mpr hm))
    have hnot_w2_10 : ¬ P.move w₂ 1 0 := fun hm =>
      hx01.not_ge (((hx.2 w₂ hw2 1 0).mpr hm) ▸ ((Alg).act_strictMono h).le_apply)
    refine ⟨fun c => lt_irrefl _ ((hx.1 0 0).mpr c),
            fun c => lt_irrefl _ ((hx.1 1 1).mpr c),
            fun c => hx01.asymm ((hx.1 1 0).mpr c),
            hnot_w1_00, hnot_w1_10, hnot_w1_11, hnot_w2_10, ?_⟩
    by_cases hm00 : P.move w₂ 0 0
    · have hx0_lt : x 0 < (Alg).crit h := (RoadRecover.fixed_iff h (x 0)).mp ((hx.2 w₂ hw2 0 0).mpr hm00)
      by_cases hm11 : P.move w₂ 1 1
      · have hx1_lt : x 1 < (Alg).crit h := (RoadRecover.fixed_iff h (x 1)).mp ((hx.2 w₂ hw2 1 1).mpr hm11)
        left
        refine ⟨hm00, hm11, ?_⟩
        exact (((Alg).act_strictMono g).monotone hgx0_ge).trans_lt (hgx0.symm ▸ hx1_lt)
      · right; left
        exact ⟨hm00, hm11, hgx0_ge.trans_lt hx0_lt⟩
    · right; right
      have hx0_ge : (Alg).crit h ≤ x 0 := by
        by_contra! hlt
        exact hm00 ((hx.2 w₂ hw2 0 0).mp ((Alg).crit_fix h (x 0) hlt))
      have hm11 : ¬ P.move w₂ 1 1 := fun c => by
        have hlt1 : x 1 < (Alg).crit h := (RoadRecover.fixed_iff h (x 1)).mp ((hx.2 w₂ hw2 1 1).mpr c)
        exact (hx0_ge.trans_lt hx01).not_gt hlt1
      have hne_gh : g ≠ h := fun heq => by
        have : (Alg).act h (x 0) = x 1 := heq ▸ hgx0
        exact hne2 ((hx.2 w₂ hw2 0 1).mp this)
      exact ⟨hm00, hm11, hne_gh⟩
  · rintro ⟨h00, h11, h10, hw1_00, hw1_10, hw1_11, hw2_10, hbranch⟩
    have build : ∀ x₀ : Set.Iio o,
        (Alg).crit g ≤ x₀ →
        (x₀ < (Alg).crit h ↔ P.move w₂ 0 0) →
        ((Alg).act g x₀ < (Alg).crit h ↔ P.move w₂ 1 1) →
        (Alg).act h x₀ ≠ (Alg).act g x₀ →
        Observes Cmp z ({w₁, w₂} : Set Code) P := by
      intro x₀ hxg hfix0 hfix1 hne_act
      let x₁ := (Alg).act g x₀
      have hx01 : x₀ < x₁ := act_gt_self_of_crit_le g hxg
      refine ⟨![x₀, x₁], fun i j => ?_, ?_⟩
      · fin_cases i <;> fin_cases j
        · exact iff_of_false (lt_irrefl _) h00
        · exact iff_of_true hx01 h01
        · exact iff_of_false hx01.asymm h10
        · exact iff_of_false (lt_irrefl _) h11
      · intro w hw i j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · fin_cases i <;> fin_cases j <;> dsimp
          · exact iff_of_false hx01.ne' hw1_00
          · exact iff_of_true rfl he1
          · exact iff_of_false (fun c => hx01.not_ge (c ▸ ((Alg).act_strictMono g).le_apply)) hw1_10
          · exact iff_of_false (fun c => (act_gt_self_of_crit_le g (hxg.trans hx01.le)).ne' c) hw1_11
        · fin_cases i <;> fin_cases j <;> dsimp
          · rw [RoadRecover.fixed_iff]; exact hfix0
          · exact iff_of_false hne_act hne2
          · exact iff_of_false (fun c => hx01.not_ge (c ▸ ((Alg).act_strictMono h).le_apply)) hw2_10
          · rw [RoadRecover.fixed_iff]; exact hfix1
    rcases hbranch with ⟨hm00, hm11, hlt⟩ | ⟨hm00, hm11, hlt⟩ | ⟨hm00, hm11, hne_gh⟩
    · have h0lt : (Alg).crit g < (Alg).crit h := ((Alg).crit_lt g).trans hlt
      exact build ((Alg).crit g) le_rfl (iff_of_true h0lt hm00) (iff_of_true hlt hm11)
        (by rw [(Alg).crit_fix h _ h0lt]; exact ((Alg).crit_lt g).ne)
    · obtain ⟨r, hr_ge, hr_lt, hact_ge⟩ := exists_kappa_lt_crit_le_act g h hlt
      exact build (kappa Alg g r) hr_ge (iff_of_true hr_lt hm00)
        (iff_of_false hact_ge.not_gt hm11)
        (by rw [(Alg).crit_fix h _ hr_lt]; exact (act_gt_self_of_crit_le g hr_ge).ne)
    · obtain ⟨x₀, hx₀, hne_act⟩ := exists_ge_max_crit_act_ne_of_sep z w₁ w₂ hsep hne_gh
      have hxg : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀
      have hxh : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀
      exact build x₀ hxg (iff_of_false hxh.not_gt hm00)
        (iff_of_false (hxh.trans ((Alg).act_strictMono g).le_apply).not_gt hm11)
        hne_act.symm

private theorem two_pair_coinc_edge_iff_ordered (z : Self ho) (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (h01 : P.lt 0 1) (he1 : P.move w₁ 0 1) (he2 : P.move w₂ 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
      ¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 0 ∧ ¬ P.move w₂ 1 1 ∧
      Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  have hw1 : w₁ ∈ ({w₁, w₂} : Set Code) := by simp
  have hw2 : w₂ ∈ ({w₁, w₂} : Set Code) := by simp
  constructor
  · rintro ⟨x, hx⟩
    have hx01 : x 0 < x 1 := (hx.1 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hx.2 w₁ hw1 0 1).mpr he1
    have hhx0 : (Alg).act h (x 0) = x 1 := (hx.2 w₂ hw2 0 1).mpr he2
    have hxg : (Alg).crit g ≤ x 0 := by
      by_contra! hlt; exact hx01.ne (((Alg).crit_fix g _ hlt).symm.trans hgx0)
    have hxh : (Alg).crit h ≤ x 0 := by
      by_contra! hlt; exact hx01.ne (((Alg).crit_fix h _ hlt).symm.trans hhx0)
    refine ⟨fun c => lt_irrefl _ ((hx.1 0 0).mpr c),
            fun c => lt_irrefl _ ((hx.1 1 1).mpr c),
            fun c => hx01.asymm ((hx.1 1 0).mpr c),
            fun c => hx01.ne (((hx.2 w₁ hw1 0 0).mpr c).symm.trans hgx0),
            fun c => hx01.not_ge (((hx.2 w₁ hw1 1 0).mpr c) ▸ ((Alg).act_strictMono g).le_apply),
            fun c => (hxg.trans_lt hx01).not_gt ((RoadRecover.fixed_iff g _).mp ((hx.2 w₁ hw1 1 1).mpr c)),
            fun c => hx01.ne (((hx.2 w₂ hw2 0 0).mpr c).symm.trans hhx0),
            fun c => hx01.not_ge (((hx.2 w₂ hw2 1 0).mpr c) ▸ ((Alg).act_strictMono h).le_apply),
            fun c => (hxh.trans_lt hx01).not_gt ((RoadRecover.fixed_iff h _).mp ((hx.2 w₂ hw2 1 1).mpr c)),
            ⟨x 0, max_le hxg hxh, hgx0.trans hhx0.symm⟩⟩
  · rintro ⟨h00, h11, h10, hw1_00, hw1_10, hw1_11, hw2_00, hw2_10, hw2_11, x₀, hx₀, heq⟩
    have hxg : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀
    have hxh : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀
    let x₁ := (Alg).act g x₀
    have hx01 : x₀ < x₁ := act_gt_self_of_crit_le g hxg
    refine ⟨![x₀, x₁], fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact iff_of_false (lt_irrefl _) h00
      · exact iff_of_true hx01 h01
      · exact iff_of_false hx01.asymm h10
      · exact iff_of_false (lt_irrefl _) h11
    · intro w hw i j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · fin_cases i <;> fin_cases j <;> dsimp
        · exact iff_of_false hx01.ne' hw1_00
        · exact iff_of_true rfl he1
        · exact iff_of_false (fun c => hx01.not_ge (c ▸ ((Alg).act_strictMono g).le_apply)) hw1_10
        · exact iff_of_false (fun c => (act_gt_self_of_crit_le g (hxg.trans hx01.le)).ne' c) hw1_11
      · fin_cases i <;> fin_cases j <;> dsimp
        · exact iff_of_false (by rw [← heq]; exact hx01.ne') hw2_00
        · exact iff_of_true heq.symm he2
        · exact iff_of_false (fun c => hx01.not_ge (c ▸ ((Alg).act_strictMono h).le_apply)) hw2_10
        · exact iff_of_false (fun c => (act_gt_self_of_crit_le h (hxh.trans hx01.le)).ne' c) hw2_11

private theorem pairSep_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : PairSep z w₁ w₂) :
    (RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ↔
      RealizeQiSource.eval Cmp' z' w₁ = RealizeQiSource.eval Cmp' z' w₂) ∧
    PairSep z' w₁ w₂ := by
  have hpi := (RoadRecover.programs_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') w₁ w₂).1
  refine ⟨hpi, ?_⟩
  rcases hsep with hcrit | heq | ⟨k, hk⟩
  · exact Or.inl (fun c => hcrit ((crit_eq_transfer z z' w₁ w₂).mpr c))
  · exact Or.inr (Or.inl (hpi.mp heq))
  · exact Or.inr (Or.inr ⟨k, fun c => hk ((act_gamma_eq_transfer z z' w₁ w₂ k).mpr c)⟩)

private theorem act_crit_lt_crit_transfer (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ↔
      (Alg').act (RealizeQiSource.eval Cmp' z' w₁) ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁)) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) := by
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ w₁)) := by
    change _ = (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₁))
    rw [(Alg).crit_app]
  have h2 : (Alg').act (RealizeQiSource.eval Cmp' z' w₁)
        ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (.app w₁ w₁)) := by
    change _ = (Alg').crit ((Alg').app (RealizeQiSource.eval Cmp' z' w₁)
      (RealizeQiSource.eval Cmp' z' w₁))
    rw [(Alg').crit_app]
  rw [h1, h2]
  exact crit_lt_transfer z z' (.app w₁ w₁) w₂

private theorem pairSep_symm (z : Self ho) (w₁ w₂ : Code) (h : PairSep z w₁ w₂) :
    PairSep z w₂ w₁ := by
  rcases h with h1 | h2 | ⟨k, hk⟩
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr ⟨k, hk.symm⟩)

private theorem two_pair_ordered_of_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : PairSep z w₁ w₂)
    (hcoinc : Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) ↔
      Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  obtain ⟨hpi, hsep'⟩ := pairSep_transfer z z' w₁ w₂ hsep
  by_cases he1 : P.move w₁ 0 1
  · by_cases he2 : P.move w₂ 0 1
    · rw [two_pair_coinc_edge_iff_ordered z w₁ w₂ P h01 he1 he2,
          two_pair_coinc_edge_iff_ordered z' w₁ w₂ P h01 he1 he2, hcoinc]
    · rw [two_pair_single_edge_iff_ordered z w₁ w₂ hsep P h01 he1 he2,
          two_pair_single_edge_iff_ordered z' w₁ w₂ hsep' P h01 he1 he2,
          act_crit_lt_crit_transfer z z' w₁ w₂,
          crit_lt_transfer z z' w₁ w₂,
          show (RealizeQiSource.eval Cmp z w₁ ≠ RealizeQiSource.eval Cmp z w₂ ↔
            RealizeQiSource.eval Cmp' z' w₁ ≠ RealizeQiSource.eval Cmp' z' w₂) by
            simp only [ne_eq, hpi]]
  · by_cases he2 : P.move w₂ 0 1
    · have hset : ({w₁, w₂} : Set Code) = {w₂, w₁} := Set.pair_comm w₁ w₂
      rw [hset,
          two_pair_single_edge_iff_ordered z w₂ w₁ (pairSep_symm z w₁ w₂ hsep) P h01 he2 he1,
          two_pair_single_edge_iff_ordered z' w₂ w₁ (pairSep_symm z' w₁ w₂ hsep') P h01 he2 he1,
          act_crit_lt_crit_transfer z z' w₂ w₁,
          crit_lt_transfer z z' w₂ w₁,
          show (RealizeQiSource.eval Cmp z w₂ ≠ RealizeQiSource.eval Cmp z w₁ ↔
            RealizeQiSource.eval Cmp' z' w₂ ≠ RealizeQiSource.eval Cmp' z' w₁) by
            simp only [ne_eq, eq_comm, hpi]]
    · by_cases hb : P.move w₁ 1 0 ∨ P.move w₂ 1 0
      · have himp : ∀ {o₁ : Ordinal.{u}} {ho₁ : IsSuccPrelimit o₁} (a : Self ho₁),
            ¬ Observes (universeComp ho₁) a ({w₁, w₂} : Set Code) P := by
          rintro o₁ ho₁ a ⟨x, hx⟩
          have hx01 := (hx.1 0 1).mpr h01
          rcases hb with h10 | h10
          · exact hx01.not_ge (((hx.2 w₁ (by simp) 1 0).mpr h10) ▸
              ((universeAlgebra ho₁).act_strictMono _).le_apply)
          · exact hx01.not_ge (((hx.2 w₂ (by simp) 1 0).mpr h10) ▸
              ((universeAlgebra ho₁).act_strictMono _).le_apply)
        have himp' : ¬ Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
          rintro ⟨x, hx⟩
          have hx01 := (hx.1 0 1).mpr h01
          rcases hb with h10 | h10
          · exact hx01.not_ge (((hx.2 w₁ (by simp) 1 0).mpr h10) ▸
              ((Alg').act_strictMono _).le_apply)
          · exact hx01.not_ge (((hx.2 w₂ (by simp) 1 0).mpr h10) ▸
              ((Alg').act_strictMono _).le_apply)
        exact iff_of_false (himp z) himp'
      · push Not at hb
        exact two_invariant_of_no_edge z z' (Set.toFinite _) P
          (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> assumption)
          (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl; exact hb.1; exact hb.2)

/-- **Exact All-`n` Two-Code `Fin 2` Coincidence Criterion** (under `PairSep`). -/
theorem two_invariant_pair_iff_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P) ↔
    (Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) ↔
      Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂)) := by
  constructor
  · intro hinv
    let Pcoinc : Pattern (Fin 2) :=
      { lt := fun i j => i = 0 ∧ j = 1
        move := fun w i j => (w = w₁ ∨ w = w₂) ∧ i = 0 ∧ j = 1 }
    have hspec := hinv Pcoinc
    rw [two_pair_coinc_edge_iff_ordered z w₁ w₂ Pcoinc ⟨rfl, rfl⟩ ⟨Or.inl rfl, rfl, rfl⟩ ⟨Or.inr rfl, rfl, rfl⟩,
        two_pair_coinc_edge_iff_ordered z' w₁ w₂ Pcoinc ⟨rfl, rfl⟩ ⟨Or.inl rfl, rfl, rfl⟩ ⟨Or.inr rfl, rfl, rfl⟩] at hspec
    simpa [Pcoinc] using hspec
  · intro hcoinc P
    by_cases h01 : P.lt 0 1
    · exact two_pair_ordered_of_coinc z z' w₁ w₂ hsep hcoinc P h01
    · by_cases h10 : P.lt 1 0
      · rw [← observes_swap (P := P) (z := z), ← observes_swap (P := P) (z := z')]
        exact two_pair_ordered_of_coinc z z' w₁ w₂ hsep hcoinc (swapPattern P) h10
      · exact two_invariant_of_eq z z' ({w₁, w₂} : Set Code) P h01 h10

end Fin2Criterion

/-! ## Section 3. Main Unconditional All-`n` `Fin 2` Invariance Theorems -/

section MainTheorems

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

private theorem pairSep_app_self (z : Self ho) (w₁ w₂ : Code) :
    PairSep z w₁ (.app w₁ w₂) := by
  left
  let a := RealizeQiSource.eval Cmp z w₁
  let b := RealizeQiSource.eval Cmp z w₂
  change (Alg).crit a ≠ (Alg).crit ((Alg).app a b)
  rw [(Alg).crit_app]
  rcases lt_or_ge ((Alg).crit b) ((Alg).crit a) with h | h
  · rw [(Alg).crit_fix a _ h]; exact h.ne'
  · exact (h.trans_lt (act_gt_self_of_crit_le a h)).ne

/-- **Theorem 1 (Unconditional Application-vs-Composition `Fin 2` Invariance)**:
    for all limit ordinals `o, o'`, all strong movers `z, z'`, and all codes `w₁, w₂`
    (zero critical-point hypotheses), `{.app w₁ w₂, .comp w₁ w₂}` is `Fin 2`-invariant. -/
theorem two_invariant_pair_app_comp (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.app w₁ w₂, .comp w₁ w₂} : Set Code) P ↔
      Observes Cmp' z' ({.app w₁ w₂, .comp w₁ w₂} : Set Code) P := by
  have hsep : PairSep z (.app w₁ w₂) (.comp w₁ w₂) := by
    right; right
    refine ⟨RealizeQiComparison.index (levelled z) w₁, ?_⟩
    have hcrit := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₁
    rw [← hcrit]
    exact app_comp_ne_at_crit_left (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)
  refine (two_invariant_pair_iff_coinc z z' (.app w₁ w₂) (.comp w₁ w₂) hsep).mpr ?_ P
  change Coinc ((Alg).app (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂))
      ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂)) ↔
    Coinc ((Alg').app (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
      ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
  rw [coinc_app_comp_iff, coinc_app_comp_iff]
  exact crit_lt_transfer z z' w₂ w₁

/-- **Theorem 2 (Unconditional `{w₁, w₁ · (w₁ ∘ u)}` `Fin 2` Invariance, zero `hcrit`)**. -/
theorem two_invariant_pair_app_comp_right_uncond (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P := by
  refine (two_invariant_pair_iff_coinc z z' w₁ (.app w₁ (.comp w₁ u))
    (pairSep_app_self z w₁ (.comp w₁ u))).mpr ?_ P
  change Coinc (RealizeQiSource.eval Cmp z w₁)
      ((Alg).app (RealizeQiSource.eval Cmp z w₁)
        ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z u))) ↔
    Coinc (RealizeQiSource.eval Cmp' z' w₁)
      ((Alg').app (RealizeQiSource.eval Cmp' z' w₁)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' u)))
  rw [coinc_self_app_comp_right_iff, coinc_self_app_comp_right_iff]
  exact crit_lt_transfer z z' w₁ u

/-- **Theorem 3 (Unconditional `{w₁, w₁ · (u ∘ w₁)}` `Fin 2` Invariance, zero `hcrit`)**. -/
theorem two_invariant_pair_app_comp_left_uncond (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp u w₁)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp u w₁)} : Set Code) P := by
  refine (two_invariant_pair_iff_coinc z z' w₁ (.app w₁ (.comp u w₁))
    (pairSep_app_self z w₁ (.comp u w₁))).mpr ?_ P
  change Coinc (RealizeQiSource.eval Cmp z w₁)
      ((Alg).app (RealizeQiSource.eval Cmp z w₁)
        ((Cmp).comp (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z w₁))) ↔
    Coinc (RealizeQiSource.eval Cmp' z' w₁)
      ((Alg').app (RealizeQiSource.eval Cmp' z' w₁)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' u) (RealizeQiSource.eval Cmp' z' w₁)))
  rw [coinc_self_app_comp_left_iff, coinc_self_app_comp_left_iff]
  exact act_crit_lt_crit_transfer z z' w₁ u

/-- **Theorem 4 (Unconditional Right-Self-Iteration Pair `Fin 2` Invariance)**:
    for all `w : Code` and all `r₁, r₂ : ℕ`, `{rightSelfIter w r₁, rightSelfIter w r₂}` is
    `Fin 2`-invariant. -/
theorem two_invariant_rightSelfIter_pair (z : Self ho) (z' : Self ho')
    (w : Code) (r₁ r₂ : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({rightSelfIter w r₁, rightSelfIter w r₂} : Set Code) P ↔
      Observes Cmp' z' ({rightSelfIter w r₁, rightSelfIter w r₂} : Set Code) P := by
  have hsep : PairSep z (rightSelfIter w r₁) (rightSelfIter w r₂) := by
    by_cases h : r₁ = r₂
    · subst h; exact Or.inr (Or.inl rfl)
    · left
      rw [eval_rightSelfIter, eval_rightSelfIter, crit_rightSelfMover, crit_rightSelfMover]
      exact fun heq => h ((kappa_strictMono _).injective heq)
  refine (two_invariant_pair_iff_coinc z z' (rightSelfIter w r₁) (rightSelfIter w r₂) hsep).mpr ?_ P
  rw [eval_rightSelfIter, eval_rightSelfIter, eval_rightSelfIter, eval_rightSelfIter]
  exact iff_of_true (coinc_rightSelfMover _ r₁ r₂) (coinc_rightSelfMover _ r₁ r₂)

/-- **Theorem 5 (Unconditional Composition-Power vs Right-Self-Iteration `Fin 2` Invariance)**:
    for all `w : Code` and all `m, r : ℕ`, `{compPow w m, rightSelfIter w r}` is
    `Fin 2`-invariant. -/
theorem two_invariant_compPow_rightSelfIter (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({compPow w m, rightSelfIter w r} : Set Code) P ↔
      Observes Cmp' z' ({compPow w m, rightSelfIter w r} : Set Code) P := by
  have hsep : PairSep z (compPow w m) (rightSelfIter w r) := by
    by_cases hr : r = 0
    · subst hr
      by_cases hm : m = 0
      · subst hm; exact Or.inr (Or.inl rfl)
      · right; right
        refine ⟨RealizeQiComparison.index (levelled z) w, ?_⟩
        have hcrit := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w
        rw [← hcrit, eval_compPow, eval_rightSelfIter]
        change (Alg).act (compPowMover (RealizeQiSource.eval Cmp z w) m) _ ≠
          (Alg).act (RealizeQiSource.eval Cmp z w) _
        rw [act_compPowMover]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        let g := RealizeQiSource.eval Cmp z w
        have hstep : (Alg).act g ((Alg).crit g) < ((Alg).act g)^[2] ((Alg).crit g) :=
          act_gt_self_of_crit_le g ((Alg).crit_lt g).le
        have hmono : ∀ t : ℕ, ((Alg).act g)^[2] ((Alg).crit g) ≤ ((Alg).act g)^[t + 2] ((Alg).crit g) := by
          intro t
          induction t with
          | zero => exact le_rfl
          | succ t ih =>
            rw [show t + 1 + 2 = (t + 2) + 1 by omega,
                Function.iterate_succ_apply' ((Alg).act g) (t + 2) ((Alg).crit g)]
            exact ih.trans ((Alg).act_strictMono g).le_apply
        exact (hstep.trans_le (hmono k)).ne'
    · left
      rw [eval_compPow, eval_rightSelfIter, crit_compPowMover, crit_rightSelfMover]
      have hpos : 0 < r := Nat.pos_of_ne_zero hr
      exact (kappa_strictMono (RealizeQiSource.eval Cmp z w) hpos).ne
  refine (two_invariant_pair_iff_coinc z z' (compPow w m) (rightSelfIter w r) hsep).mpr ?_ P
  rw [eval_compPow, eval_rightSelfIter, eval_compPow, eval_rightSelfIter,
      coinc_compPow_rightSelfMover_iff, coinc_compPow_rightSelfMover_iff]

/-- `PairSep` propagates automatically under left composition `.comp a`. -/
theorem pairSep_comp_left (z : Self ho) (a w₁ w₂ : Code) (hsep : PairSep z w₁ w₂) :
    PairSep z (.comp a w₁) (.comp a w₂) := by
  let fa := RealizeQiSource.eval Cmp z a
  let g₁ := RealizeQiSource.eval Cmp z w₁
  let g₂ := RealizeQiSource.eval Cmp z w₂
  rcases hsep with hcrit | heq | ⟨k, hk⟩
  · right; right
    rcases lt_or_gt_of_ne hcrit with hlt | hgt
    · refine ⟨RealizeQiComparison.index (levelled z) w₁, ?_⟩
      have hc := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₁
      rw [← hc]
      change (Alg).act ((Cmp).comp fa g₁) ((Alg).crit g₁) ≠
        (Alg).act ((Cmp).comp fa g₂) ((Alg).crit g₁)
      rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).crit_fix g₂ _ hlt]
      exact fun heq => ((Alg).crit_lt g₁).ne' (((Alg).act_strictMono fa).injective heq)
    · refine ⟨RealizeQiComparison.index (levelled z) w₂, ?_⟩
      have hc := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) w₂
      rw [← hc]
      change (Alg).act ((Cmp).comp fa g₁) ((Alg).crit g₂) ≠
        (Alg).act ((Cmp).comp fa g₂) ((Alg).crit g₂)
      rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).crit_fix g₁ _ hgt]
      exact fun heq => ((Alg).crit_lt g₂).ne (((Alg).act_strictMono fa).injective heq)
  · right; left
    exact congrArg ((Cmp).comp fa) heq
  · right; right
    refine ⟨k, ?_⟩
    change (Alg).act ((Cmp).comp fa g₁) (γ z k) ≠ (Alg).act ((Cmp).comp fa g₂) (γ z k)
    rw [(Cmp).act_comp, (Cmp).act_comp]
    exact fun heq => hk (((Alg).act_strictMono fa).injective heq)

/-- **Theorem 6 (Unconditional Left-Composition `Fin 2` Invariance when `crit a < crit w₁, crit w₂`)**. -/
theorem two_invariant_comp_left_of_lt_crit (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hlt1 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (hlt2 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (hsep : PairSep z w₁ w₂) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P := by
  have hlt1' := (crit_lt_transfer z z' a w₁).mp hlt1
  have hlt2' := (crit_lt_transfer z z' a w₂).mp hlt2
  refine (two_invariant_pair_iff_coinc z z' (.comp a w₁) (.comp a w₂)
    (pairSep_comp_left z a w₁ w₂ hsep)).mpr ?_ P
  change Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z w₁))
      ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z w₂)) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' w₁))
      ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' w₂))
  rw [coinc_comp_left_iff, coinc_comp_left_iff]
  exact iff_of_true (Or.inl ⟨hlt1, hlt2⟩) (Or.inl ⟨hlt1', hlt2'⟩)

/-- **Theorem 7 (General Left-Composition Cancellation for `Fin 2` Invariance)**:
    whenever `¬ (crit a < crit w₁ ∧ crit a < crit w₂)` (strictly weaker than `crit w₁, crit w₂ ≤ crit a`),
    full `Fin 2` invariance for `{.comp a w₁, .comp a w₂}` is equivalent to full `Fin 2`
    invariance for `{w₁, w₂}`. -/
theorem two_invariant_comp_left_cancel_iff_general (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hnot : ¬ ((Alg).crit (RealizeQiSource.eval Cmp z a) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₁) ∧
      (Alg).crit (RealizeQiSource.eval Cmp z a) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) := by
  have hnot' : ¬ ((Alg').crit (RealizeQiSource.eval Cmp' z' a) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ∧
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := fun ⟨h1', h2'⟩ =>
    hnot ⟨(crit_lt_transfer z z' a w₁).mpr h1', (crit_lt_transfer z z' a w₂).mpr h2'⟩
  rw [two_invariant_pair_iff_coinc z z' (.comp a w₁) (.comp a w₂)
        (pairSep_comp_left z a w₁ w₂ hsep),
      two_invariant_pair_iff_coinc z z' w₁ w₂ hsep]
  change (Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z w₁))
      ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z w₂)) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' w₁))
      ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' w₂))) ↔ _
  rw [coinc_comp_left_iff, coinc_comp_left_iff]
  simp only [hnot, hnot', false_or]

end MainTheorems

end LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc

#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.act_app_eq_act_comp_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_app_comp_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_comp_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_self_app_comp_right_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_self_app_comp_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.rightSelfMover_simplicial
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.rightSelfMover_antitone
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_rightSelfMover
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.coinc_compPow_rightSelfMover_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp_right_uncond
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_pair_app_comp_left_uncond
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_rightSelfIter_pair
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_compPow_rightSelfIter
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_comp_left_of_lt_crit
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc.two_invariant_comp_left_cancel_iff_general
