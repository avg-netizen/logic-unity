import LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Exact All-Regime Coincidence Dichotomy for `{.app g a, .comp h a}` and
# Zero-Hypothesis All-`n` `Fin 2` Invariance

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`, Open Item #1 of `2026-12-25-1710-gemini-recover-app-comp-dominance.md`)
by resolving the **dominated** (`crit g ≤ crit a`), **intermediate** (`crit a < crit g ≤ a(crit a)`),
and **shielded** (`a(crit a) < crit g`) regimes simultaneously with zero critical-point or
`Leveled` hypotheses:

1. **Master All-Regime Coincidence Equivalence** (`coinc_app_vs_comp_iff_of_le`):
   For all strong movers `g, h, a : Self ho` with `∀ y, g(y) ≤ h(y)`,
   `Coinc (g · a) (h ∘ a) ↔ crit a < crit g ∧ ∃ x, crit a ≤ x ∧ x < crit g ∧ g(a(x)) = h(a(x))`.
2. **Exact Named-Critical-Point Dichotomies (Zero Side Conditions)**:
   - `coinc_app_vs_compPrefix_left_iff`:
     `Coinc (g · a) (compPrefixMover L g ∘ a) ↔ crit a < crit g ∧ ∀ u ∈ L, g(a(crit a)) < crit u`.
   - `coinc_app_vs_compPrefix_inner_iff`:
     `Coinc (g · a) (g ∘ compPrefixMover L a) ↔ crit a < crit g ∧ ∀ u ∈ L, a(crit a) < crit u`.
   - `coinc_app_vs_compSuffix_inner_iff`:
     `Coinc (g · a) (g ∘ compSuffixMover a L) ↔ crit a < crit g ∧ ∀ u ∈ L, crit a < crit u`.
   - `coinc_app_vs_compPow_iff`:
     `Coinc (g · a) (compPowMover g k ∘ a) ↔ (k = 0 ∧ crit a < crit g) ∨ (0 < k ∧ a(crit a) < crit g)`.
   - `intermediate_regime_separation`: for every strong mover `z : Self ho`, the triple
     `a = z`, `g = z · z`, `u = (z · z) · (z · z)` lies in the intermediate regime
     `crit a < crit g ≤ a(crit a)` and strictly separates all three thresholds
     (`crit a < crit u`, `a(crit a) < crit u`, `g(a(crit a)) < crit u`).
3. **Zero-Hypothesis All-`n` `Fin 2` Invariance (All Regimes & Arbitrary Outer Contexts)**:
   Unconditional all-`n` `Fin 2` pattern invariance across arbitrary limit ranks `o, o'` and
   strong movers `z, z'` for `{.app g a, .comp (compPrefixCode L g) a}`,
   `{.app g a, .comp g (compPrefixCode L a)}`, `{.app g a, .comp g (compSuffixCode a L)}`,
   and `{.app g a, .comp (compPowCode g k) a}` (including `{.app g a, .comp (.comp u g) a}`,
   `{.app g a, .comp (.comp g u) a}`, `{.app g a, .comp g (.comp u a)}`, and
   `{.app g a, .comp g (.comp a u)}`), lifted under arbitrary outer `appPrefixList M` and
   `compPrefixCode C` contexts.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverUnequalShiftDominance GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Master All-Regime Coincidence Dichotomies -/

section MoverDichotomies

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Iterated left-composition of a list of strong movers onto a base mover. -/
noncomputable def compPrefixMover (L : List (Self ho)) (g : Self ho) : Self ho :=
  L.foldr (Cmp).comp g

/-- Iterated right-composition of a list of strong movers onto a base mover. -/
noncomputable def compSuffixMover (g : Self ho) (L : List (Self ho)) : Self ho :=
  L.foldl (Cmp).comp g

@[simp] theorem compPrefixMover_nil (g : Self ho) : compPrefixMover ([] : List (Self ho)) g = g := rfl
@[simp] theorem compPrefixMover_cons (u : Self ho) (L : List (Self ho)) (g : Self ho) :
    compPrefixMover (u :: L) g = (Cmp).comp u (compPrefixMover L g) := rfl
@[simp] theorem compSuffixMover_nil (g : Self ho) : compSuffixMover g ([] : List (Self ho)) = g := rfl
@[simp] theorem compSuffixMover_cons (g u : Self ho) (L : List (Self ho)) :
    compSuffixMover g (u :: L) = compSuffixMover ((Cmp).comp g u) L := rfl

theorem self_le_act (a : Self ho) (x : Set.Iio o) : x ≤ (Alg).act a x :=
  ((Alg).act_strictMono a).le_apply

/-- **Pointwise Dominance Above `crit g`**: for every `x ≥ crit g`, `(g · a)(x) < (g ∘ a)(x)`. -/
theorem act_app_lt_act_comp_of_crit_le (g a : Self ho) {x : Set.Iio o}
    (hx : (Alg).crit g ≤ x) :
    (Alg).act ((Alg).app g a) x < (Alg).act ((Cmp).comp g a) x := by
  have hgx : x < (Alg).act g x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hx
  calc
    (Alg).act ((Alg).app g a) x
        < (Alg).act ((Alg).app g a) ((Alg).act g x) := (Alg).act_strictMono ((Alg).app g a) hgx
    _ = (Alg).act g ((Alg).act a x) := (Alg).act_app g a x
    _ = (Alg).act ((Cmp).comp g a) x := ((Cmp).act_comp g a x).symm

/-- **Pointwise Equality Below `crit g`**: for every `x < crit g`, `(g · a)(x) = (g ∘ a)(x)`. -/
theorem act_app_eq_act_comp_of_lt_crit (g a : Self ho) {x : Set.Iio o}
    (hx : x < (Alg).crit g) :
    (Alg).act ((Alg).app g a) x = (Alg).act ((Cmp).comp g a) x := by
  have hfix : (Alg).act g x = x := (Alg).crit_fix g x hx
  calc
    (Alg).act ((Alg).app g a) x
        = (Alg).act ((Alg).app g a) ((Alg).act g x) := by rw [hfix]
    _ = (Alg).act g ((Alg).act a x) := (Alg).act_app g a x
    _ = (Alg).act ((Cmp).comp g a) x := ((Cmp).act_comp g a x).symm

/-- **Master All-Regime Equivalence**: whenever `g ≤ h` pointwise, `Coinc (g · a) (h ∘ a)`
holds if and only if `crit a < crit g` and `g(a(x)) = h(a(x))` for some `x ∈ [crit a, crit g)`. -/
theorem coinc_app_vs_comp_iff_of_le (g h a : Self ho)
    (hle : ∀ y : Set.Iio o, (Alg).act g y ≤ (Alg).act h y) :
    Coinc ((Alg).app g a) ((Cmp).comp h a) ↔
      (Alg).crit a < (Alg).crit g ∧
      ∃ x : Set.Iio o, (Alg).crit a ≤ x ∧ x < (Alg).crit g ∧
        (Alg).act g ((Alg).act a x) = (Alg).act h ((Alg).act a x) := by
  constructor
  · rintro ⟨x, hge, heq⟩
    have hx_lt_g : x < (Alg).crit g := by
      by_contra hnot
      have hgx : (Alg).crit g ≤ x := not_lt.mp hnot
      have hlt : (Alg).act ((Alg).app g a) x < (Alg).act ((Cmp).comp h a) x := by
        calc
          (Alg).act ((Alg).app g a) x
              < (Alg).act ((Cmp).comp g a) x := act_app_lt_act_comp_of_crit_le g a hgx
          _ = (Alg).act g ((Alg).act a x) := (Cmp).act_comp g a x
          _ ≤ (Alg).act h ((Alg).act a x) := hle ((Alg).act a x)
          _ = (Alg).act ((Cmp).comp h a) x := ((Cmp).act_comp h a x).symm
      exact hlt.ne heq
    have hca_lt_cg : (Alg).crit a < (Alg).crit g := by
      by_contra hnot
      have hcg_le_ca : (Alg).crit g ≤ (Alg).crit a := not_lt.mp hnot
      have hcrit_ga : (Alg).crit g < (Alg).crit ((Alg).app g a) := by
        rw [(Alg).crit_app]
        exact lt_of_le_of_lt hcg_le_ca (GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hcg_le_ca)
      have hga_le_x : (Alg).crit ((Alg).app g a) ≤ x := (le_max_left _ _).trans hge
      exact (not_lt_of_ge (hcrit_ga.le.trans hga_le_x)) hx_lt_g
    have hcrit_ga_eq : (Alg).crit ((Alg).app g a) = (Alg).crit a := by
      rw [(Alg).crit_app, (Alg).crit_fix g _ hca_lt_cg]
    have hca_le_x : (Alg).crit a ≤ x := by
      rw [← hcrit_ga_eq]
      exact (le_max_left _ _).trans hge
    have heq' : (Alg).act g ((Alg).act a x) = (Alg).act h ((Alg).act a x) := by
      rw [← (Cmp).act_comp g a x, ← act_app_eq_act_comp_of_lt_crit g a hx_lt_g, heq, (Cmp).act_comp]
    exact ⟨hca_lt_cg, x, hca_le_x, hx_lt_g, heq'⟩
  · rintro ⟨hca_lt_cg, x, hca_le_x, hx_lt_g, heq⟩
    have hcrit_ga_eq : (Alg).crit ((Alg).app g a) = (Alg).crit a := by
      rw [(Alg).crit_app, (Alg).crit_fix g _ hca_lt_cg]
    have hcrit_ha_le : (Alg).crit ((Cmp).comp h a) ≤ (Alg).crit a := by
      rw [(Cmp).crit_comp]
      exact min_le_right _ _
    refine ⟨x, max_le (hcrit_ga_eq ▸ hca_le_x) (hcrit_ha_le.trans hca_le_x), ?_⟩
    rw [act_app_eq_act_comp_of_lt_crit g a hx_lt_g, (Cmp).act_comp, (Cmp).act_comp, heq]

theorem act_le_act_compPrefixMover (L : List (Self ho)) (g : Self ho) (y : Set.Iio o) :
    (Alg).act g y ≤ (Alg).act (compPrefixMover L g) y := by
  induction L with
  | nil => exact le_rfl
  | cons u tl ih =>
    change (Alg).act g y ≤ (Alg).act ((Cmp).comp u (compPrefixMover tl g)) y
    rw [(Cmp).act_comp]
    exact ih.trans (self_le_act u _)

theorem act_compPrefixMover_eq_iff (L : List (Self ho)) (g : Self ho) (y : Set.Iio o) :
    (Alg).act (compPrefixMover L g) y = (Alg).act g y ↔
      ∀ u ∈ L, (Alg).act g y < (Alg).crit u := by
  induction L with
  | nil => simp
  | cons u tl ih =>
    change (Alg).act ((Cmp).comp u (compPrefixMover tl g)) y = (Alg).act g y ↔ _
    rw [(Cmp).act_comp]
    constructor
    · intro heq
      have hle1 : (Alg).act g y ≤ (Alg).act (compPrefixMover tl g) y :=
        act_le_act_compPrefixMover tl g y
      have hle2 : (Alg).act (compPrefixMover tl g) y ≤
          (Alg).act u ((Alg).act (compPrefixMover tl g) y) :=
        self_le_act u _
      have htl_eq : (Alg).act (compPrefixMover tl g) y = (Alg).act g y :=
        le_antisymm (hle2.trans heq.le) hle1
      have hu_fix : (Alg).act u ((Alg).act g y) = (Alg).act g y := by
        rwa [htl_eq] at heq
      have hu_lt : (Alg).act g y < (Alg).crit u :=
        (RoadRecover.fixed_iff u _).mp hu_fix
      have htl_all : ∀ v ∈ tl, (Alg).act g y < (Alg).crit v := ih.mp htl_eq
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu_lt
      · exact htl_all v hv'
    · intro hall
      have hu_lt : (Alg).act g y < (Alg).crit u := hall u List.mem_cons_self
      have htl_eq : (Alg).act (compPrefixMover tl g) y = (Alg).act g y :=
        ih.mpr (fun v hv => hall v (List.mem_cons_of_mem u hv))
      rw [htl_eq, (Alg).crit_fix u _ hu_lt]

theorem act_le_act_compSuffixMover (g : Self ho) (L : List (Self ho)) (x : Set.Iio o) :
    (Alg).act g x ≤ (Alg).act (compSuffixMover g L) x := by
  induction L generalizing g with
  | nil => exact le_rfl
  | cons u tl ih =>
    change (Alg).act g x ≤ (Alg).act (compSuffixMover ((Cmp).comp g u) tl) x
    have h1 : (Alg).act g x ≤ (Alg).act ((Cmp).comp g u) x := by
      rw [(Cmp).act_comp]
      exact ((Alg).act_strictMono g).monotone (self_le_act u x)
    exact h1.trans (ih ((Cmp).comp g u))

theorem act_compSuffixMover_eq_iff (g : Self ho) (L : List (Self ho)) (x : Set.Iio o) :
    (Alg).act (compSuffixMover g L) x = (Alg).act g x ↔
      ∀ u ∈ L, x < (Alg).crit u := by
  induction L generalizing g with
  | nil => simp
  | cons u tl ih =>
    change (Alg).act (compSuffixMover ((Cmp).comp g u) tl) x = (Alg).act g x ↔ _
    constructor
    · intro heq
      have h1 : (Alg).act g x ≤ (Alg).act ((Cmp).comp g u) x := by
        rw [(Cmp).act_comp]
        exact ((Alg).act_strictMono g).monotone (self_le_act u x)
      have h2 : (Alg).act ((Cmp).comp g u) x ≤ (Alg).act (compSuffixMover ((Cmp).comp g u) tl) x :=
        act_le_act_compSuffixMover ((Cmp).comp g u) tl x
      have hgu_eq : (Alg).act ((Cmp).comp g u) x = (Alg).act g x :=
        le_antisymm (h2.trans heq.le) h1
      rw [(Cmp).act_comp] at hgu_eq
      have hu_fix : (Alg).act u x = x := ((Alg).act_strictMono g).injective hgu_eq
      have hu_lt : x < (Alg).crit u := (RoadRecover.fixed_iff u x).mp hu_fix
      have htl_eq : (Alg).act (compSuffixMover ((Cmp).comp g u) tl) x =
          (Alg).act ((Cmp).comp g u) x := by
        rw [heq, (Cmp).act_comp, hu_fix]
      have htl_all : ∀ v ∈ tl, x < (Alg).crit v := (ih ((Cmp).comp g u)).mp htl_eq
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu_lt
      · exact htl_all v hv'
    · intro hall
      have hu_lt : x < (Alg).crit u := hall u List.mem_cons_self
      have htl_eq : (Alg).act (compSuffixMover ((Cmp).comp g u) tl) x =
          (Alg).act ((Cmp).comp g u) x :=
        (ih ((Cmp).comp g u)).mpr (fun v hv => hall v (List.mem_cons_of_mem u hv))
      rw [htl_eq, (Cmp).act_comp, (Alg).crit_fix u x hu_lt]

/-- **Exact All-Regime Left-Prefix Composition Dichotomy**:
for all `L : List (Self ho)` and `g, a : Self ho` (zero side conditions),
`Coinc (g · a) (compPrefixMover L g ∘ a) ↔ crit a < crit g ∧ ∀ u ∈ L, g(a(crit a)) < crit u`. -/
theorem coinc_app_vs_compPrefix_left_iff (L : List (Self ho)) (g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp (compPrefixMover L g) a) ↔
      (Alg).crit a < (Alg).crit g ∧
      ∀ u ∈ L, (Alg).act g ((Alg).act a ((Alg).crit a)) < (Alg).crit u := by
  rw [coinc_app_vs_comp_iff_of_le g (compPrefixMover L g) a (act_le_act_compPrefixMover L g)]
  constructor
  · rintro ⟨hca_lt_cg, x, hca_le_x, _, heq⟩
    refine ⟨hca_lt_cg, fun u hu => ?_⟩
    have hlt := (act_compPrefixMover_eq_iff L g ((Alg).act a x)).mp heq.symm u hu
    have hmono : (Alg).act g ((Alg).act a ((Alg).crit a)) ≤ (Alg).act g ((Alg).act a x) :=
      ((Alg).act_strictMono g).monotone (((Alg).act_strictMono a).monotone hca_le_x)
    exact lt_of_le_of_lt hmono hlt
  · rintro ⟨hca_lt_cg, hall⟩
    refine ⟨hca_lt_cg, (Alg).crit a, le_rfl, hca_lt_cg, ?_⟩
    exact ((act_compPrefixMover_eq_iff L g ((Alg).act a ((Alg).crit a))).mpr hall).symm

theorem crit_compPrefixMover_le (L : List (Self ho)) (a : Self ho) :
    (Alg).crit (compPrefixMover L a) ≤ (Alg).crit a := by
  induction L with
  | nil => exact le_rfl
  | cons u tl ih =>
    change (Alg).crit ((Cmp).comp u (compPrefixMover tl a)) ≤ (Alg).crit a
    rw [(Cmp).crit_comp]
    exact (min_le_right _ _).trans ih

theorem crit_compSuffixMover_le (a : Self ho) (L : List (Self ho)) :
    (Alg).crit (compSuffixMover a L) ≤ (Alg).crit a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons u tl ih =>
    change (Alg).crit (compSuffixMover ((Cmp).comp a u) tl) ≤ (Alg).crit a
    refine (ih ((Cmp).comp a u)).trans ?_
    rw [(Cmp).crit_comp]
    exact min_le_left _ _

/-- **Master Right-Side All-Regime Equivalence**: whenever `a ≤ b` pointwise and
`crit b ≤ crit a`, `Coinc (g · a) (g ∘ b)` holds if and only if `crit a < crit g` and
`a(x) = b(x)` for some `x ∈ [crit a, crit g)`. -/
theorem coinc_app_vs_comp_right_iff_of_le (g a b : Self ho)
    (hle : ∀ x : Set.Iio o, (Alg).act a x ≤ (Alg).act b x)
    (hcrit : (Alg).crit b ≤ (Alg).crit a) :
    Coinc ((Alg).app g a) ((Cmp).comp g b) ↔
      (Alg).crit a < (Alg).crit g ∧
      ∃ x : Set.Iio o, (Alg).crit a ≤ x ∧ x < (Alg).crit g ∧
        (Alg).act a x = (Alg).act b x := by
  constructor
  · rintro ⟨x, hge, heq⟩
    have hx_lt_g : x < (Alg).crit g := by
      by_contra hnot
      have hgx : (Alg).crit g ≤ x := not_lt.mp hnot
      have hlt : (Alg).act ((Alg).app g a) x < (Alg).act ((Cmp).comp g b) x := by
        calc
          (Alg).act ((Alg).app g a) x
              < (Alg).act ((Cmp).comp g a) x := act_app_lt_act_comp_of_crit_le g a hgx
          _ = (Alg).act g ((Alg).act a x) := (Cmp).act_comp g a x
          _ ≤ (Alg).act g ((Alg).act b x) := ((Alg).act_strictMono g).monotone (hle x)
          _ = (Alg).act ((Cmp).comp g b) x := ((Cmp).act_comp g b x).symm
      exact hlt.ne heq
    have hca_lt_cg : (Alg).crit a < (Alg).crit g := by
      by_contra hnot
      have hcg_le_ca : (Alg).crit g ≤ (Alg).crit a := not_lt.mp hnot
      have hcrit_ga : (Alg).crit g < (Alg).crit ((Alg).app g a) := by
        rw [(Alg).crit_app]
        exact lt_of_le_of_lt hcg_le_ca (GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hcg_le_ca)
      have hga_le_x : (Alg).crit ((Alg).app g a) ≤ x := (le_max_left _ _).trans hge
      exact (not_lt_of_ge (hcrit_ga.le.trans hga_le_x)) hx_lt_g
    have hcrit_ga_eq : (Alg).crit ((Alg).app g a) = (Alg).crit a := by
      rw [(Alg).crit_app, (Alg).crit_fix g _ hca_lt_cg]
    have hca_le_x : (Alg).crit a ≤ x := by
      rw [← hcrit_ga_eq]
      exact (le_max_left _ _).trans hge
    have heq_g : (Alg).act g ((Alg).act a x) = (Alg).act g ((Alg).act b x) := by
      rw [← (Cmp).act_comp g a x, ← act_app_eq_act_comp_of_lt_crit g a hx_lt_g, heq, (Cmp).act_comp]
    exact ⟨hca_lt_cg, x, hca_le_x, hx_lt_g, ((Alg).act_strictMono g).injective heq_g⟩
  · rintro ⟨hca_lt_cg, x, hca_le_x, hx_lt_g, heq⟩
    have hcrit_ga_eq : (Alg).crit ((Alg).app g a) = (Alg).crit a := by
      rw [(Alg).crit_app, (Alg).crit_fix g _ hca_lt_cg]
    have hcrit_gb_le : (Alg).crit ((Cmp).comp g b) ≤ (Alg).crit a := by
      rw [(Cmp).crit_comp]
      exact (min_le_right _ _).trans hcrit
    refine ⟨x, max_le (hcrit_ga_eq ▸ hca_le_x) (hcrit_gb_le.trans hca_le_x), ?_⟩
    rw [act_app_eq_act_comp_of_lt_crit g a hx_lt_g, (Cmp).act_comp, (Cmp).act_comp, heq]

/-- **Exact All-Regime Inner-Prefix Composition Dichotomy**:
for all `L : List (Self ho)` and `g, a : Self ho` (zero side conditions),
`Coinc (g · a) (g ∘ compPrefixMover L a) ↔ crit a < crit g ∧ ∀ u ∈ L, a(crit a) < crit u`. -/
theorem coinc_app_vs_compPrefix_inner_iff (L : List (Self ho)) (g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp g (compPrefixMover L a)) ↔
      (Alg).crit a < (Alg).crit g ∧
      ∀ u ∈ L, (Alg).act a ((Alg).crit a) < (Alg).crit u := by
  rw [coinc_app_vs_comp_right_iff_of_le g a (compPrefixMover L a)
      (act_le_act_compPrefixMover L a) (crit_compPrefixMover_le L a)]
  constructor
  · rintro ⟨hca_lt_cg, x, hca_le_x, _, heq⟩
    refine ⟨hca_lt_cg, fun u hu => ?_⟩
    have hlt := (act_compPrefixMover_eq_iff L a x).mp heq.symm u hu
    have hmono : (Alg).act a ((Alg).crit a) ≤ (Alg).act a x :=
      ((Alg).act_strictMono a).monotone hca_le_x
    exact lt_of_le_of_lt hmono hlt
  · rintro ⟨hca_lt_cg, hall⟩
    refine ⟨hca_lt_cg, (Alg).crit a, le_rfl, hca_lt_cg, ?_⟩
    exact ((act_compPrefixMover_eq_iff L a ((Alg).crit a)).mpr hall).symm

/-- **Exact All-Regime Inner-Suffix Composition Dichotomy**:
for all `L : List (Self ho)` and `g, a : Self ho` (zero side conditions),
`Coinc (g · a) (g ∘ compSuffixMover a L) ↔ crit a < crit g ∧ ∀ u ∈ L, crit a < crit u`. -/
theorem coinc_app_vs_compSuffix_inner_iff (L : List (Self ho)) (g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp g (compSuffixMover a L)) ↔
      (Alg).crit a < (Alg).crit g ∧
      ∀ u ∈ L, (Alg).crit a < (Alg).crit u := by
  rw [coinc_app_vs_comp_right_iff_of_le g a (compSuffixMover a L)
      (act_le_act_compSuffixMover a L) (crit_compSuffixMover_le a L)]
  constructor
  · rintro ⟨hca_lt_cg, x, hca_le_x, _, heq⟩
    refine ⟨hca_lt_cg, fun u hu => ?_⟩
    have hlt := (act_compSuffixMover_eq_iff a L x).mp heq.symm u hu
    exact lt_of_le_of_lt hca_le_x hlt
  · rintro ⟨hca_lt_cg, hall⟩
    refine ⟨hca_lt_cg, (Alg).crit a, le_rfl, hca_lt_cg, ?_⟩
    exact ((act_compSuffixMover_eq_iff a L ((Alg).crit a)).mpr hall).symm

theorem act_le_act_compPowMover (g : Self ho) :
    ∀ (k : ℕ) (y : Set.Iio o), (Alg).act g y ≤ (Alg).act (compPowMover g k) y
  | 0, _ => le_rfl
  | k + 1, y => by
    change (Alg).act g y ≤ (Alg).act ((Cmp).comp g (compPowMover g k)) y
    rw [(Cmp).act_comp]
    exact (act_le_act_compPowMover g k y).trans (self_le_act g _)

theorem act_compPowMover_succ_eq_iff (g : Self ho) (m : ℕ) (y : Set.Iio o) :
    (Alg).act (compPowMover g (m + 1)) y = (Alg).act g y ↔ y < (Alg).crit g := by
  constructor
  · intro heq
    by_contra hnot
    have hgy : (Alg).crit g ≤ y := not_lt.mp hnot
    have hy_lt : y < (Alg).act g y := GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hgy
    have hle : (Alg).act g y ≤ (Alg).act (compPowMover g m) y :=
      act_le_act_compPowMover g m y
    have hlt : (Alg).act g y < (Alg).act (compPowMover g (m + 1)) y := by
      change (Alg).act g y < (Alg).act ((Cmp).comp g (compPowMover g m)) y
      rw [(Cmp).act_comp]
      exact (Alg).act_strictMono g (lt_of_lt_of_le hy_lt hle)
    exact hlt.ne' heq
  · intro hy_lt
    have hfix : ∀ k : ℕ, (Alg).act (compPowMover g k) y = y := by
      intro k
      induction k with
      | zero => exact (Alg).crit_fix g y hy_lt
      | succ n ih =>
        change (Alg).act ((Cmp).comp g (compPowMover g n)) y = y
        rw [(Cmp).act_comp, ih, (Alg).crit_fix g y hy_lt]
    rw [hfix (m + 1), (Alg).crit_fix g y hy_lt]

/-- **Exact All-Regime Composition-Power Dichotomy**:
for all `g, a : Self ho` and `k : ℕ` (zero side conditions),
`Coinc (g · a) (compPowMover g k ∘ a) ↔ (k = 0 ∧ crit a < crit g) ∨ (0 < k ∧ a(crit a) < crit g)`. -/
theorem coinc_app_vs_compPow_iff (g a : Self ho) (k : ℕ) :
    Coinc ((Alg).app g a) ((Cmp).comp (compPowMover g k) a) ↔
      (k = 0 ∧ (Alg).crit a < (Alg).crit g) ∨
      (0 < k ∧ (Alg).act a ((Alg).crit a) < (Alg).crit g) := by
  cases k with
  | zero =>
    have h0 := coinc_app_vs_compPrefix_left_iff ([] : List (Self ho)) g a
    simpa [compPowMover] using h0
  | succ m =>
    rw [coinc_app_vs_comp_iff_of_le g (compPowMover g (m + 1)) a
        (act_le_act_compPowMover g (m + 1))]
    simp only [Nat.succ_ne_zero, false_and, false_or, Nat.succ_pos, true_and]
    constructor
    · rintro ⟨_, x, hca_le_x, _, heq⟩
      have hlt : (Alg).act a x < (Alg).crit g :=
        (act_compPowMover_succ_eq_iff g m ((Alg).act a x)).mp heq.symm
      exact lt_of_le_of_lt (((Alg).act_strictMono a).monotone hca_le_x) hlt
    · intro ha_lt_g
      have hca_lt_a : (Alg).crit a < (Alg).act a ((Alg).crit a) := (Alg).crit_lt a
      have hca_lt_g : (Alg).crit a < (Alg).crit g := hca_lt_a.trans ha_lt_g
      refine ⟨hca_lt_g, (Alg).crit a, le_rfl, hca_lt_g, ?_⟩
      exact ((act_compPowMover_succ_eq_iff g m ((Alg).act a ((Alg).crit a))).mpr ha_lt_g).symm

/-- Single-element specialization: `Coinc (g · a) (g ∘ a) ↔ crit a < crit g`. -/
theorem coinc_app_vs_comp_self_iff (g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp g a) ↔ (Alg).crit a < (Alg).crit g := by
  simpa using coinc_app_vs_compPrefix_left_iff ([] : List (Self ho)) g a

/-- Single-element specialization: `Coinc (g · a) ((u ∘ g) ∘ a) ↔ crit a < crit g ∧ g(a(crit a)) < crit u`. -/
theorem coinc_app_vs_comp_left_iff (u g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp ((Cmp).comp u g) a) ↔
      (Alg).crit a < (Alg).crit g ∧ (Alg).act g ((Alg).act a ((Alg).crit a)) < (Alg).crit u := by
  simpa using coinc_app_vs_compPrefix_left_iff [u] g a

/-- Single-element specialization: `Coinc (g · a) (g ∘ (u ∘ a)) ↔ crit a < crit g ∧ a(crit a) < crit u`. -/
theorem coinc_app_vs_comp_mid_iff (u g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp g ((Cmp).comp u a)) ↔
      (Alg).crit a < (Alg).crit g ∧ (Alg).act a ((Alg).crit a) < (Alg).crit u := by
  simpa using coinc_app_vs_compPrefix_inner_iff [u] g a

/-- Single-element specialization: `Coinc (g · a) (g ∘ (a ∘ u)) ↔ crit a < crit g ∧ crit a < crit u`. -/
theorem coinc_app_vs_comp_right_iff (u g a : Self ho) :
    Coinc ((Alg).app g a) ((Cmp).comp g ((Cmp).comp a u)) ↔
      (Alg).crit a < (Alg).crit g ∧ (Alg).crit a < (Alg).crit u := by
  simpa using coinc_app_vs_compSuffix_inner_iff [u] g a

/-- **Intermediate-Regime Sharpness Witness**: for every strong mover `z : Self ho`,
setting `a = z`, `g = z · z`, and `u = (z · z) · (z · z)` places `(g, a)` in the
intermediate regime `crit a < crit g = a(crit a)` and strictly separates all three
coincidence thresholds:
- `Coinc (g · a) (g ∘ a)` holds;
- `¬ Coinc (g · a) ((g ∘ g) ∘ a)` (quadratic power fails even though `k = 0` holds);
- `Coinc (g · a) (g ∘ (a ∘ u))` and `Coinc (g · a) (g ∘ (u ∘ a))` both hold (`crit a < a(crit a) < crit u`);
- `¬ Coinc (g · a) ((u ∘ g) ∘ a)` (`g(a(crit a)) = crit u`). -/
theorem intermediate_regime_separation (z : Self ho) :
    let a := z
    let g := (Alg).app z z
    let u := (Alg).app g g
    (Alg).crit a < (Alg).crit g ∧
    (Alg).crit g = (Alg).act a ((Alg).crit a) ∧
    Coinc ((Alg).app g a) ((Cmp).comp g a) ∧
    ¬ Coinc ((Alg).app g a) ((Cmp).comp ((Cmp).comp g g) a) ∧
    Coinc ((Alg).app g a) ((Cmp).comp g ((Cmp).comp a u)) ∧
    Coinc ((Alg).app g a) ((Cmp).comp g ((Cmp).comp u a)) ∧
    ¬ Coinc ((Alg).app g a) ((Cmp).comp ((Cmp).comp u g) a) := by
  intro a g u
  have hcg : (Alg).crit g = (Alg).act a ((Alg).crit a) := (Alg).crit_app z z
  have hca_lt_cg : (Alg).crit a < (Alg).crit g := by
    rw [hcg]
    exact (Alg).crit_lt a
  have hcu : (Alg).crit u = (Alg).act g ((Alg).crit g) := (Alg).crit_app g g
  have hcg_lt_cu : (Alg).crit g < (Alg).crit u := by
    rw [hcu]
    exact (Alg).crit_lt g
  refine ⟨hca_lt_cg, hcg, ?_, ?_, ?_, ?_, ?_⟩
  · exact (coinc_app_vs_comp_self_iff g a).mpr hca_lt_cg
  · intro hcoinc
    have hpow : Coinc ((Alg).app g a) ((Cmp).comp (compPowMover g 1) a) := hcoinc
    rw [coinc_app_vs_compPow_iff g a 1] at hpow
    rcases hpow with ⟨h0, _⟩ | ⟨_, hlt⟩
    · exact Nat.one_ne_zero h0
    · rw [hcg] at hlt
      exact lt_irrefl _ hlt
  · exact (coinc_app_vs_comp_right_iff u g a).mpr ⟨hca_lt_cg, hca_lt_cg.trans hcg_lt_cu⟩
  · exact (coinc_app_vs_comp_mid_iff u g a).mpr ⟨hca_lt_cg, by rwa [← hcg]⟩
  · rw [coinc_app_vs_comp_left_iff u g a]
    rintro ⟨_, hlt⟩
    rw [← hcg, ← hcu] at hlt
    exact lt_irrefl _ hlt

end MoverDichotomies

/-! ## Section 2. Composition Context Lifting and Mover-Invariant Thresholds -/

section CompositionContextAndShift

/-- Iterated syntactic left-composition of a list of codes onto a base code. -/
def compPrefixCode (L : List Code) (g : Code) : Code :=
  L.foldr Code.comp g

/-- Iterated syntactic right-composition of a list of codes onto a base code. -/
def compSuffixCode (g : Code) (L : List Code) : Code :=
  L.foldl Code.comp g

theorem eval_compPrefixCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    (L : List Code) (g : Code) :
    RealizeQiSource.eval (universeComp ho) z (compPrefixCode L g) =
      compPrefixMover (L.map (RealizeQiSource.eval (universeComp ho) z))
        (RealizeQiSource.eval (universeComp ho) z g) := by
  induction L with
  | nil => rfl
  | cons u tl ih =>
    change (universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z u)
      (RealizeQiSource.eval (universeComp ho) z (compPrefixCode tl g)) = _
    rw [ih]
    rfl

theorem eval_compSuffixCode {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    (g : Code) (L : List Code) :
    RealizeQiSource.eval (universeComp ho) z (compSuffixCode g L) =
      compSuffixMover (RealizeQiSource.eval (universeComp ho) z g)
        (L.map (RealizeQiSource.eval (universeComp ho) z)) := by
  induction L generalizing g with
  | nil => rfl
  | cons u tl ih =>
    change RealizeQiSource.eval (universeComp ho) z (compSuffixCode (.comp g u) tl) = _
    rw [ih (.comp g u)]
    rfl

theorem codeShift_compPrefixCode (L : List Code) (g : Code) :
    codeShift (compPrefixCode L g) = (L.map codeShift).sum + codeShift g := by
  induction L with
  | nil => simp [compPrefixCode]
  | cons u tl ih =>
    change codeShift u + codeShift (compPrefixCode tl g) = _
    rw [ih]
    simp [Nat.add_assoc]

theorem codeShift_compSuffixCode (g : Code) (L : List Code) :
    codeShift (compSuffixCode g L) = codeShift g + (L.map codeShift).sum := by
  induction L generalizing g with
  | nil => simp [compSuffixCode]
  | cons u tl ih =>
    change codeShift (compSuffixCode (.comp g u) tl) = _
    rw [ih (.comp g u)]
    simp [codeShift, Nat.add_assoc]

theorem codeShift_compPowCode (g : Code) :
    ∀ k : ℕ, codeShift (compPowCode g k) = (k + 1) * codeShift g
  | 0 => by simp [compPowCode]
  | k + 1 => by
    change codeShift g + codeShift (compPowCode g k) = _
    rw [codeShift_compPowCode g k]
    ring

/-- **Exact Single-Step Left-Composition Coincidence Law**:
for all strong movers `c, f₁, f₂ : Self ho`,
`Coinc (c ∘ f₁) (c ∘ f₂) ↔ (crit c < crit f₁ ∧ crit c < crit f₂) ∨ Coinc f₁ f₂`. -/
theorem coinc_comp_left_iff_full {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (c f₁ f₂ : Self ho) :
    Coinc ((universeComp ho).comp c f₁) ((universeComp ho).comp c f₂) ↔
      ((universeAlgebra ho).crit c < (universeAlgebra ho).crit f₁ ∧
       (universeAlgebra ho).crit c < (universeAlgebra ho).crit f₂) ∨
      Coinc f₁ f₂ := by
  let Alg := universeAlgebra ho
  let Cmp := universeComp ho
  constructor
  · rintro ⟨x, hge, heq⟩
    have hge1 : min (Alg.crit c) (Alg.crit f₁) ≤ x := by
      have h := (le_max_left _ _).trans hge
      rwa [Cmp.crit_comp] at h
    have hge2 : min (Alg.crit c) (Alg.crit f₂) ≤ x := by
      have h := (le_max_right _ _).trans hge
      rwa [Cmp.crit_comp] at h
    have heq' : Alg.act f₁ x = Alg.act f₂ x := by
      rw [Cmp.act_comp, Cmp.act_comp] at heq
      exact (Alg.act_strictMono c).injective heq
    by_cases hmax : max (Alg.crit f₁) (Alg.crit f₂) ≤ x
    · exact Or.inr ⟨x, hmax, heq'⟩
    · have hx_lt_max : x < max (Alg.crit f₁) (Alg.crit f₂) := not_le.mp hmax
      have hx_lt1 : x < Alg.crit f₁ := by
        by_contra hnot
        have h1 : Alg.crit f₁ ≤ x := not_lt.mp hnot
        have h2 : x < Alg.crit f₂ := by
          rcases lt_max_iff.mp hx_lt_max with hlt1 | hlt2
          · exact False.elim ((not_lt_of_ge h1) hlt1)
          · exact hlt2
        have hgt : x < Alg.act f₁ x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le f₁ h1
        have hfix : Alg.act f₂ x = x := Alg.crit_fix f₂ x h2
        exact hgt.ne' (heq'.trans hfix)
      have hx_lt2 : x < Alg.crit f₂ := by
        by_contra hnot
        have h2 : Alg.crit f₂ ≤ x := not_lt.mp hnot
        have hgt : x < Alg.act f₂ x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le f₂ h2
        have hfix : Alg.act f₁ x = x := Alg.crit_fix f₁ x hx_lt1
        exact hgt.ne' (heq'.symm.trans hfix)
      have hc_le_x : Alg.crit c ≤ x := by
        rcases min_le_iff.mp hge1 with hc | hf1
        · exact hc
        · exact False.elim ((not_lt_of_ge hf1) hx_lt1)
      exact Or.inl ⟨lt_of_le_of_lt hc_le_x hx_lt1, lt_of_le_of_lt hc_le_x hx_lt2⟩
  · rintro (⟨hc1, hc2⟩ | ⟨x, hge, heq⟩)
    · refine ⟨Alg.crit c, ?_, ?_⟩
      · refine max_le ?_ ?_
        · rw [Cmp.crit_comp]; exact min_le_left _ _
        · rw [Cmp.crit_comp]; exact min_le_left _ _
      · rw [Cmp.act_comp, Cmp.act_comp, Alg.crit_fix f₁ _ hc1, Alg.crit_fix f₂ _ hc2]
    · refine ⟨x, ?_, ?_⟩
      · refine max_le ?_ ?_
        · rw [Cmp.crit_comp]; exact (min_le_right _ _).trans ((le_max_left _ _).trans hge)
        · rw [Cmp.crit_comp]; exact (min_le_right _ _).trans ((le_max_right _ _).trans hge)
      · rw [Cmp.act_comp, Cmp.act_comp, heq]

/-- **Exact Iterated Left-Composition Coincidence Law**:
for any list `C : List (Self ho)` and strong movers `f₁, f₂ : Self ho`,
`Coinc (compPrefixMover C f₁) (compPrefixMover C f₂)` holds iff either some `c ∈ C` has
`crit c < min (crit f₁) (crit f₂)` or `Coinc f₁ f₂`. -/
theorem coinc_compPrefixMover_left_iff {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (C : List (Self ho)) (f₁ f₂ : Self ho) :
    Coinc (compPrefixMover C f₁) (compPrefixMover C f₂) ↔
      (∃ c ∈ C, (universeAlgebra ho).crit c < (universeAlgebra ho).crit f₁ ∧
        (universeAlgebra ho).crit c < (universeAlgebra ho).crit f₂) ∨
      Coinc f₁ f₂ := by
  induction C with
  | nil => simp
  | cons c tl ih =>
    change Coinc ((universeComp ho).comp c (compPrefixMover tl f₁))
        ((universeComp ho).comp c (compPrefixMover tl f₂)) ↔ _
    rw [coinc_comp_left_iff_full, ih]
    constructor
    · rintro (⟨hc1, hc2⟩ | ⟨d, hd, hd1, hd2⟩ | hcoinc)
      · exact Or.inl ⟨c, List.mem_cons_self,
          lt_of_lt_of_le hc1 (crit_compPrefixMover_le tl f₁),
          lt_of_lt_of_le hc2 (crit_compPrefixMover_le tl f₂)⟩
      · exact Or.inl ⟨d, List.mem_cons_of_mem c hd, hd1, hd2⟩
      · exact Or.inr hcoinc
    · rintro (⟨d, hd, hd1, hd2⟩ | hcoinc)
      · rcases List.mem_cons.mp hd with rfl | hdtl
        · by_cases hall : ∀ e ∈ tl, (universeAlgebra ho).crit d < (universeAlgebra ho).crit e
          · have hcrit_lt : ∀ f : Self ho,
                (universeAlgebra ho).crit d < (universeAlgebra ho).crit f →
                (universeAlgebra ho).crit d < (universeAlgebra ho).crit (compPrefixMover tl f) := by
              intro f hf
              clear hd hd1 hd2 ih
              induction tl with
              | nil => exact hf
              | cons e rest ih_e =>
                change (universeAlgebra ho).crit d <
                    (universeAlgebra ho).crit ((universeComp ho).comp e (compPrefixMover rest f))
                rw [(universeComp ho).crit_comp]
                exact lt_min (hall e List.mem_cons_self)
                  (ih_e (fun x hx => hall x (List.mem_cons_of_mem e hx)))
            exact Or.inl ⟨hcrit_lt f₁ hd1, hcrit_lt f₂ hd2⟩
          · push Not at hall
            rcases hall with ⟨e, hetl, hele⟩
            exact Or.inr (Or.inl ⟨e, hetl, lt_of_le_of_lt hele hd1, lt_of_le_of_lt hele hd2⟩)
        · exact Or.inr (Or.inl ⟨d, hdtl, hd1, hd2⟩)
      · exact Or.inr (Or.inr hcoinc)

theorem crit_lt_iff_movers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₁) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w₂) ↔
    (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w₁) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' w₂) :=
  (RoadRecover.cross_rank z z').order w₁ w₂

theorem act_crit_lt_iff_movers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (a u : Code) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
      ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) ↔
    (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
      ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u) := by
  have h1 : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z (.app a a)) =
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a)) :=
    (universeAlgebra ho).crit_app _ _
  have h2 : (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' (.app a a)) =
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a)) :=
    (universeAlgebra ho').crit_app _ _
  rw [← h1, ← h2]
  exact crit_lt_iff_movers z z' (.app a a) u

theorem act_act_crit_lt_iff_movers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (g a u : Code) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z g)
      ((universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
        ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a))) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) ↔
    (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' g)
      ((universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
        ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a))) <
      (universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' u) := by
  have h1 : (universeAlgebra ho).crit
      (RealizeQiSource.eval (universeComp ho) z (.app g (.app a a))) =
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z g)
        ((universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a)
          ((universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a))) := by
    change (universeAlgebra ho).crit ((universeAlgebra ho).app _ ((universeAlgebra ho).app _ _)) = _
    rw [(universeAlgebra ho).crit_app, (universeAlgebra ho).crit_app]
  have h2 : (universeAlgebra ho').crit
      (RealizeQiSource.eval (universeComp ho') z' (.app g (.app a a))) =
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' g)
        ((universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a)
          ((universeAlgebra ho').crit (RealizeQiSource.eval (universeComp ho') z' a))) := by
    change (universeAlgebra ho').crit ((universeAlgebra ho').app _ ((universeAlgebra ho').app _ _)) = _
    rw [(universeAlgebra ho').crit_app, (universeAlgebra ho').crit_app]
  rw [← h1, ← h2]
  exact crit_lt_iff_movers z z' (.app g (.app a a)) u

/-- **Master Context-Lifting Theorem for Unequal-Shift Pairs**:
if `codeShift w₁ ≠ codeShift w₂` and `z, z'` agree on `Coinc (eval w₁) (eval w₂)`, then
for ANY outer application prefix `M : List Code` and ANY outer composition prefix `C : List Code`,
full all-`n` `Fin 2` pattern invariance holds unconditionally on
`{appPrefixList M (compPrefixCode C w₁), appPrefixList M (compPrefixCode C w₂)}`. -/
theorem two_invariant_appPrefix_compPrefix_of_codeShift_ne
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (M C : List Code) (w₁ w₂ : Code)
    (hshift : codeShift w₁ ≠ codeShift w₂)
    (hcoinc : Coinc (RealizeQiSource.eval (universeComp ho) z w₁)
                    (RealizeQiSource.eval (universeComp ho) z w₂) ↔
              Coinc (RealizeQiSource.eval (universeComp ho') z' w₁)
                    (RealizeQiSource.eval (universeComp ho') z' w₂))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C w₁),
        appPrefixList M (compPrefixCode C w₂)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C w₁),
        appPrefixList M (compPrefixCode C w₂)} : Set Code) P := by
  refine (recover_appPrefixList_pair_iff z z' M (compPrefixCode C w₁) (compPrefixCode C w₂)).mpr ?_ P
  have hshiftC : codeShift (compPrefixCode C w₁) ≠ codeShift (compPrefixCode C w₂) := by
    rw [codeShift_compPrefixCode, codeShift_compPrefixCode]
    omega
  rw [two_invariant_pair_iff_coinc z z' (compPrefixCode C w₁) (compPrefixCode C w₂)
        (Or.inr (Or.inr (pairSep_of_codeShift_ne z hshiftC)))]
  change Coinc (RealizeQiSource.eval (universeComp ho) z (compPrefixCode C w₁))
               (RealizeQiSource.eval (universeComp ho) z (compPrefixCode C w₂)) ↔
         Coinc (RealizeQiSource.eval (universeComp ho') z' (compPrefixCode C w₁))
               (RealizeQiSource.eval (universeComp ho') z' (compPrefixCode C w₂))
  rw [eval_compPrefixCode, eval_compPrefixCode, eval_compPrefixCode, eval_compPrefixCode,
      coinc_compPrefixMover_left_iff, coinc_compPrefixMover_left_iff]
  refine or_congr ?_ hcoinc
  simp only [List.mem_map, exists_exists_and_eq_and]
  exact exists_congr (fun c => and_congr Iff.rfl
    (and_congr (crit_lt_iff_movers z z' c w₁) (crit_lt_iff_movers z z' c w₂)))

end CompositionContextAndShift

/-! ## Section 3. Zero-Hypothesis All-`n` `Fin 2` Invariance Across All Regimes -/

section AllRegimeFin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- **Main Theorem A (Left-Prefix Family, All Regimes & Arbitrary Outer Contexts)**:
zero critical-point or `Leveled` hypotheses. -/
theorem two_invariant_app_vs_compPrefix_left_ctx
    (z : Self ho) (z' : Self ho')
    (M C L : List Code) (g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPrefixCode L g) a))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPrefixCode L g) a))} : Set Code) P := by
  have hshift : codeShift (.app g a) ≠ codeShift (.comp (compPrefixCode L g) a) := by
    have hg := codeShift_pos g
    simp only [codeShift, codeShift_compPrefixCode]
    omega
  refine two_invariant_appPrefix_compPrefix_of_codeShift_ne z z' M C
    (.app g a) (.comp (compPrefixCode L g) a) hshift ?_ P
  change Coinc ((universeAlgebra ho).app _ _)
      ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z (compPrefixCode L g)) _) ↔
    Coinc ((universeAlgebra ho').app _ _)
      ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' (compPrefixCode L g)) _)
  rw [eval_compPrefixCode, eval_compPrefixCode,
      coinc_app_vs_compPrefix_left_iff, coinc_app_vs_compPrefix_left_iff]
  refine and_congr (crit_lt_iff_movers z z' a g) ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' (fun u => imp_congr Iff.rfl (act_act_crit_lt_iff_movers z z' g a u))

/-- **Main Theorem B (Inner-Prefix Family, All Regimes & Arbitrary Outer Contexts)**:
zero critical-point or `Leveled` hypotheses. -/
theorem two_invariant_app_vs_compPrefix_inner_ctx
    (z : Self ho) (z' : Self ho')
    (M C L : List Code) (g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp g (compPrefixCode L a)))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp g (compPrefixCode L a)))} : Set Code) P := by
  have hshift : codeShift (.app g a) ≠ codeShift (.comp g (compPrefixCode L a)) := by
    have hg := codeShift_pos g
    simp only [codeShift, codeShift_compPrefixCode]
    omega
  refine two_invariant_appPrefix_compPrefix_of_codeShift_ne z z' M C
    (.app g a) (.comp g (compPrefixCode L a)) hshift ?_ P
  change Coinc ((universeAlgebra ho).app _ _)
      ((universeComp ho).comp _ (RealizeQiSource.eval (universeComp ho) z (compPrefixCode L a))) ↔
    Coinc ((universeAlgebra ho').app _ _)
      ((universeComp ho').comp _ (RealizeQiSource.eval (universeComp ho') z' (compPrefixCode L a)))
  rw [eval_compPrefixCode, eval_compPrefixCode,
      coinc_app_vs_compPrefix_inner_iff, coinc_app_vs_compPrefix_inner_iff]
  refine and_congr (crit_lt_iff_movers z z' a g) ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' (fun u => imp_congr Iff.rfl (act_crit_lt_iff_movers z z' a u))

/-- **Main Theorem C (Inner-Suffix Family, All Regimes & Arbitrary Outer Contexts)**:
zero critical-point or `Leveled` hypotheses. -/
theorem two_invariant_app_vs_compSuffix_inner_ctx
    (z : Self ho) (z' : Self ho')
    (M C L : List Code) (g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp g (compSuffixCode a L)))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp g (compSuffixCode a L)))} : Set Code) P := by
  have hshift : codeShift (.app g a) ≠ codeShift (.comp g (compSuffixCode a L)) := by
    have hg := codeShift_pos g
    simp only [codeShift, codeShift_compSuffixCode]
    omega
  refine two_invariant_appPrefix_compPrefix_of_codeShift_ne z z' M C
    (.app g a) (.comp g (compSuffixCode a L)) hshift ?_ P
  change Coinc ((universeAlgebra ho).app _ _)
      ((universeComp ho).comp _ (RealizeQiSource.eval (universeComp ho) z (compSuffixCode a L))) ↔
    Coinc ((universeAlgebra ho').app _ _)
      ((universeComp ho').comp _ (RealizeQiSource.eval (universeComp ho') z' (compSuffixCode a L)))
  rw [eval_compSuffixCode, eval_compSuffixCode,
      coinc_app_vs_compSuffix_inner_iff, coinc_app_vs_compSuffix_inner_iff]
  refine and_congr (crit_lt_iff_movers z z' a g) ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' (fun u => imp_congr Iff.rfl (crit_lt_iff_movers z z' a u))

/-- **Main Theorem D (Composition-Power Family, All Regimes & Arbitrary Outer Contexts)**:
zero critical-point or `Leveled` hypotheses. -/
theorem two_invariant_app_vs_compPow_ctx
    (z : Self ho) (z' : Self ho')
    (M C : List Code) (g a : Code) (k : ℕ) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPowCode g k) a))} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({appPrefixList M (compPrefixCode C (.app g a)),
        appPrefixList M (compPrefixCode C (.comp (compPowCode g k) a))} : Set Code) P := by
  have hshift : codeShift (.app g a) ≠ codeShift (.comp (compPowCode g k) a) := by
    have hg := codeShift_pos g
    simp only [codeShift, codeShift_compPowCode]
    nlinarith
  refine two_invariant_appPrefix_compPrefix_of_codeShift_ne z z' M C
    (.app g a) (.comp (compPowCode g k) a) hshift ?_ P
  change Coinc ((universeAlgebra ho).app _ _)
      ((universeComp ho).comp (RealizeQiSource.eval (universeComp ho) z (compPowCode g k)) _) ↔
    Coinc ((universeAlgebra ho').app _ _)
      ((universeComp ho').comp (RealizeQiSource.eval (universeComp ho') z' (compPowCode g k)) _)
  rw [eval_compPowCode, eval_compPowCode,
      coinc_app_vs_compPow_iff, coinc_app_vs_compPow_iff]
  exact or_congr
    (and_congr Iff.rfl (crit_lt_iff_movers z z' a g))
    (and_congr Iff.rfl (act_crit_lt_iff_movers z z' a g))

/-- Base specialization: `{.app g a, .comp g a}` is unconditionally all-`n` `Fin 2` invariant. -/
theorem two_invariant_app_vs_comp_self
    (z : Self ho) (z' : Self ho') (g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp g a} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp g a} : Set Code) P :=
  two_invariant_app_vs_compPrefix_left_ctx z z' [] [] [] g a P

/-- Base specialization: `{.app g a, .comp (.comp u g) a}` is unconditionally all-`n` `Fin 2` invariant. -/
theorem two_invariant_app_vs_comp_left
    (z : Self ho) (z' : Self ho') (u g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp (.comp u g) a} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp (.comp u g) a} : Set Code) P :=
  two_invariant_app_vs_compPrefix_left_ctx z z' [] [] [u] g a P

/-- Base specialization: `{.app g a, .comp g (.comp u a)}` is unconditionally all-`n` `Fin 2` invariant. -/
theorem two_invariant_app_vs_comp_mid
    (z : Self ho) (z' : Self ho') (u g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp g (.comp u a)} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp g (.comp u a)} : Set Code) P :=
  two_invariant_app_vs_compPrefix_inner_ctx z z' [] [] [u] g a P

/-- Base specialization: `{.app g a, .comp g (.comp a u)}` is unconditionally all-`n` `Fin 2` invariant. -/
theorem two_invariant_app_vs_comp_right
    (z : Self ho) (z' : Self ho') (u g a : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp g (.comp a u)} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp g (.comp a u)} : Set Code) P :=
  two_invariant_app_vs_compSuffix_inner_ctx z z' [] [] [u] g a P

/-- Base specialization: `{.app g a, .comp (compPowCode g k) a}` is unconditionally all-`n` `Fin 2` invariant. -/
theorem two_invariant_app_vs_compPow
    (z : Self ho) (z' : Self ho') (g a : Code) (k : ℕ) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp (compPowCode g k) a} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp (compPowCode g k) a} : Set Code) P :=
  two_invariant_app_vs_compPow_ctx z z' [] [] g a k P

end AllRegimeFin2Invariance

end LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy

#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_comp_iff_of_le
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_comp_right_iff_of_le
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPrefix_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPrefix_inner_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compSuffix_inner_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_app_vs_compPow_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.intermediate_regime_separation
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.coinc_compPrefixMover_left_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_appPrefix_compPrefix_of_codeShift_ne
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPrefix_left_ctx
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPrefix_inner_ctx
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compSuffix_inner_ctx
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPow_ctx
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_self
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_left
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_mid
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_comp_right
#print axioms LogicUnity.CrossRepo.GeminiRecoverAppCompFullDichotomy.two_invariant_app_vs_compPow
