import LogicUnity.CrossRepo.GeminiRecoverCompCoinc
import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc

/-!
# RECOVER: Unconditional Right-Composition Coincidence Laws for Coincident & Non-Coincident Pairs and All-`n` `Fin 2` Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` on Open Item #1 of `2026-12-25-1655-gemini-recover-right-comp-coinc.md`
(right-composition `g ∘ b` vs. `h ∘ b` without assuming `¬ Coinc g h`). The item is not closed: law 1 restates
it as agreement on the range of `b`, which is decided only for the families below. (Header corrected when filed, N:integrate-gemini-11.)

1. **Unconditional Right-Composition Range-Coincidence Dichotomy (`coinc_comp_right_iff`)**:
   For **all** strong movers `g, h, b : Self ho` (zero hypotheses, whether `Coinc g h` holds or not),
   `Coinc (g ∘ b) (h ∘ b) ↔ b(crit b) < min (crit g) (crit h) ∨ ∃ x, max (crit g) (crit h) ≤ b(x) ∧ g(b(x)) = h(b(x))`.
   Also proves below-`crit b` coincidence preservation (`coinc_comp_right_of_lt_crit`).
2. **Braid-Image Right-Composition Dichotomy (`coinc_comp_right_braid_iff`)**:
   For all `b, g, h : Self ho`,
   `Coinc ((b · g) ∘ b) ((b · h) ∘ b) ↔ (crit b < crit g ∧ crit b < crit h) ∨ Coinc g h`.
3. **Associative, Braid-Mixed & Power Right-Composition Laws**:
   - `coinc_comp_right_of_comp_right_iff`:
     `Coinc (a ∘ b) ((a ∘ u) ∘ b) ↔ (crit a < crit b ∧ crit a < crit u) ∨ b(crit b) < crit u`.
   - `coinc_comp_right_of_comp_left_iff`:
     `Coinc (a ∘ b) ((u ∘ a) ∘ b) ↔ (a ∘ b)(crit (a ∘ b)) < crit u`.
   - `coinc_comp_right_braid_vs_comp_iff`:
     `Coinc ((a · g) ∘ a) ((a ∘ g) ∘ a) ↔ crit g < crit a`.
   - `coinc_compPowMover_iff` & `coinc_comp_right_braid_compPow_iff`:
     `Coinc ((b · u^[m+1]) ∘ b) ((b · u^[k+1]) ∘ b) ↔ crit b < crit u ∨ m = k`.
4. **Universal Sharpness Witnesses** (for every strong mover `g : Self ho`):
   - `coinc_comp_right_destroys`: `Coinc g (g ∘ (g · g))` holds, yet `¬ Coinc (g ∘ g) ((g ∘ (g · g)) ∘ g)`.
   - `coinc_comp_right_creates`: `¬ Coinc (g · (g · g)) ((g · (g · g)) ∘ (g · (g · g)))`, yet
     `Coinc ((g · (g · g)) ∘ g) (((g · (g · g)) ∘ (g · (g · g))) ∘ g)`.
5. **All-`n` `Fin 2` Pattern Invariance** (arbitrary limit ranks `o, o'` and strong movers `z, z'`):
   - Braid-image regime invariance (`two_invariant_comp_right_braid_of_lt_crit`),
     exact cancellation (`two_invariant_comp_right_braid_cancel_iff`), and equal-shift invariance
     (`two_invariant_comp_right_braid_of_codeShift_eq`).
   - Five unconditional zero-hypothesis families:
     `{a ∘ b, (a ∘ u) ∘ b}`, `{a ∘ b, (u ∘ a) ∘ b}`, `{(a · g) ∘ a, (a ∘ g) ∘ a}`,
     `{(b · compPow u m) ∘ b, (b · compPow u k) ∘ b}`, and `{(b · v) ∘ b, (b · (u · v)) ∘ b}`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverCompCoinc GeminiRecoverKappaShiftCoinc GeminiRecoverAppCompTowerCoinc
open scoped Classical

universe u v

/-! ## Section 1. Universal Right-Composition Coincidence Laws -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- **Unconditional Right-Composition Range-Coincidence Dichotomy**:
    for all strong movers `g, h, b : Self ho` (whether or not `Coinc g h` holds),
    `g ∘ b` and `h ∘ b` coincide on `[max (crit (g ∘ b)) (crit (h ∘ b)), o)` iff either
    `b(crit b) < min (crit g) (crit h)` or `g` and `h` coincide on `Set.range b` at or above
    `max (crit g) (crit h)`. -/
theorem coinc_comp_right_iff (g h b : Self ho) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) ↔
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h) ∨
      ∃ x : Set.Iio o,
        max ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act b x ∧
        (Alg).act g ((Alg).act b x) = (Alg).act h ((Alg).act b x) := by
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [(Cmp).act_comp, (Cmp).act_comp] at heq
    rw [crit_comp_eq_min, crit_comp_eq_min] at hx
    rcases lt_or_ge ((Alg).act b x) (min ((Alg).crit g) ((Alg).crit h)) with hlt | hge
    · left
      have hx_lt_g : x < (Alg).crit g :=
        lt_of_le_of_lt ((Alg).act_strictMono b).le_apply (lt_of_lt_of_le hlt (min_le_left _ _))
      have hmin_g : min ((Alg).crit g) ((Alg).crit b) ≤ x := (le_max_left _ _).trans hx
      have hcb_le_x : (Alg).crit b ≤ x := by
        rcases min_cases ((Alg).crit g) ((Alg).crit b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hmin_g
          exact (hx_lt_g.not_ge hmin_g).elim
        · rwa [hmin] at hmin_g
      exact (((Alg).act_strictMono b).monotone hcb_le_x).trans_lt hlt
    · right
      refine ⟨x, ?_, heq⟩
      rw [max_le_iff]
      rcases le_total ((Alg).crit g) ((Alg).crit h) with hgh | hhg
      · have hg_le : (Alg).crit g ≤ (Alg).act b x := by
          rwa [min_eq_left hgh] at hge
        have hh_le : (Alg).crit h ≤ (Alg).act b x := by
          by_contra! hh_lt
          have hgt : (Alg).act b x < (Alg).act g ((Alg).act b x) :=
            GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hg_le
          have hfix : (Alg).act h ((Alg).act b x) = (Alg).act b x :=
            (Alg).crit_fix h _ hh_lt
          exact hgt.ne' (heq.trans hfix)
        exact ⟨hg_le, hh_le⟩
      · have hh_le : (Alg).crit h ≤ (Alg).act b x := by
          rwa [min_eq_right hhg] at hge
        have hg_le : (Alg).crit g ≤ (Alg).act b x := by
          by_contra! hg_lt
          have hgt : (Alg).act b x < (Alg).act h ((Alg).act b x) :=
            GeminiRecoverCompCoinc.act_gt_self_of_crit_le h hh_le
          have hfix : (Alg).act g ((Alg).act b x) = (Alg).act b x :=
            (Alg).crit_fix g _ hg_lt
          exact hgt.ne' (heq.symm.trans hfix)
        exact ⟨hg_le, hh_le⟩
  · rintro (hlt | ⟨x, hge, heq⟩)
    · have hcb_lt_min : (Alg).crit b < min ((Alg).crit g) ((Alg).crit h) :=
        ((Alg).crit_lt b).trans hlt
      have hcb_lt_g : (Alg).crit b < (Alg).crit g :=
        lt_of_lt_of_le hcb_lt_min (min_le_left _ _)
      have hcb_lt_h : (Alg).crit b < (Alg).crit h :=
        lt_of_lt_of_le hcb_lt_min (min_le_right _ _)
      refine ⟨(Alg).crit b, ?_, ?_⟩
      · rw [crit_comp_eq_min, crit_comp_eq_min,
            min_eq_right hcb_lt_g.le, min_eq_right hcb_lt_h.le, max_self]
      · rw [(Cmp).act_comp, (Cmp).act_comp,
            (Alg).crit_fix g _ (lt_of_lt_of_le hlt (min_le_left _ _)),
            (Alg).crit_fix h _ (lt_of_lt_of_le hlt (min_le_right _ _))]
    · refine ⟨x, ?_, ?_⟩
      · rw [crit_comp_eq_min, crit_comp_eq_min, max_le_iff]
        rcases le_or_gt ((Alg).crit b) x with hle | hlt
        · exact ⟨(min_le_right _ _).trans hle, (min_le_right _ _).trans hle⟩
        · have hbx : (Alg).act b x = x := (Alg).crit_fix b x hlt
          rw [hbx] at hge
          exact ⟨(min_le_left _ _).trans ((le_max_left _ _).trans hge),
                 (min_le_left _ _).trans ((le_max_right _ _).trans hge)⟩
      · rw [(Cmp).act_comp, (Cmp).act_comp, heq]

/-- **Below-`crit b` Coincidence Preservation**:
    any coincidence of `g` and `h` at an ordinal `x` with `max (crit g) (crit h) ≤ x < crit b`
    is automatically preserved under right-composition by `b`. -/
theorem coinc_comp_right_of_lt_crit (g h b : Self ho) {x : Set.Iio o}
    (hx_ge : max ((Alg).crit g) ((Alg).crit h) ≤ x)
    (hx_lt : x < (Alg).crit b)
    (heq : (Alg).act g x = (Alg).act h x) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) := by
  rw [coinc_comp_right_iff]
  right
  refine ⟨x, ?_, ?_⟩
  · rwa [(Alg).crit_fix b x hx_lt]
  · rwa [(Alg).crit_fix b x hx_lt]

private theorem coinc_congr {g₁ g₂ h₁ h₂ : Self ho}
    (hc₁ : (Alg).crit g₁ = (Alg).crit g₂)
    (hc₂ : (Alg).crit h₁ = (Alg).crit h₂)
    (ha₁ : ∀ x : Set.Iio o, (Alg).act g₁ x = (Alg).act g₂ x)
    (ha₂ : ∀ x : Set.Iio o, (Alg).act h₁ x = (Alg).act h₂ x) :
    Coinc g₁ h₁ ↔ Coinc g₂ h₂ := by
  simp only [Coinc, hc₁, hc₂, ha₁, ha₂]

theorem crit_comp_braid_eq (b g : Self ho) :
    (Alg).crit ((Cmp).comp ((Alg).app b g) b) = (Alg).crit ((Cmp).comp b g) := by
  rw [crit_comp_eq_min, crit_comp_eq_min, (Alg).crit_app]
  rcases lt_or_ge ((Alg).crit g) ((Alg).crit b) with hlt | hle
  · rw [(Alg).crit_fix b _ hlt, min_eq_left hlt.le, min_eq_right hlt.le]
  · have hgt : (Alg).crit b < (Alg).act b ((Alg).crit g) :=
      lt_of_le_of_lt hle (GeminiRecoverCompCoinc.act_gt_self_of_crit_le b hle)
    rw [min_eq_right hgt.le, min_eq_left hle]

theorem act_comp_braid_eq (b g : Self ho) (x : Set.Iio o) :
    (Alg).act ((Cmp).comp ((Alg).app b g) b) x = (Alg).act ((Cmp).comp b g) x := by
  rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).act_app]

/-- **Braid-Image Right-Composition Dichotomy**:
    for all strong movers `b, g, h : Self ho`,
    `Coinc ((b · g) ∘ b) ((b · h) ∘ b) ↔ (crit b < crit g ∧ crit b < crit h) ∨ Coinc g h`. -/
theorem coinc_comp_right_braid_iff (b g h : Self ho) :
    Coinc ((Cmp).comp ((Alg).app b g) b) ((Cmp).comp ((Alg).app b h) b) ↔
      ((Alg).crit b < (Alg).crit g ∧ (Alg).crit b < (Alg).crit h) ∨ Coinc g h := by
  rw [coinc_congr (crit_comp_braid_eq b g) (crit_comp_braid_eq b h)
        (act_comp_braid_eq b g) (act_comp_braid_eq b h)]
  exact coinc_comp_left_iff b g h

theorem crit_comp_assoc_eq (a u b : Self ho) :
    (Alg).crit ((Cmp).comp ((Cmp).comp a u) b) = (Alg).crit ((Cmp).comp a ((Cmp).comp u b)) := by
  simp only [crit_comp_eq_min, min_assoc]

theorem act_comp_assoc_eq (a u b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Cmp).comp ((Cmp).comp a u) b) x =
      (Alg).act ((Cmp).comp a ((Cmp).comp u b)) x := by
  simp only [(Cmp).act_comp]

/-- **Associative Right-Composition Coincidence Dichotomy (`a ∘ b` vs. `(a ∘ u) ∘ b`)**:
    for all strong movers `a, u, b : Self ho`,
    `Coinc (a ∘ b) ((a ∘ u) ∘ b) ↔ (crit a < crit b ∧ crit a < crit u) ∨ b(crit b) < crit u`. -/
theorem coinc_comp_right_of_comp_right_iff (a u b : Self ho) :
    Coinc ((Cmp).comp a b) ((Cmp).comp ((Cmp).comp a u) b) ↔
      ((Alg).crit a < (Alg).crit b ∧ (Alg).crit a < (Alg).crit u) ∨
      (Alg).act b ((Alg).crit b) < (Alg).crit u := by
  rw [coinc_congr rfl (crit_comp_assoc_eq a u b) (fun _ => rfl) (act_comp_assoc_eq a u b),
      coinc_comp_left_iff, crit_comp_eq_min, lt_min_iff]
  have hL : Coinc b ((Cmp).comp u b) ↔ (Alg).act b ((Alg).crit b) < (Alg).crit u :=
    coincident_comp_left_iff b u
  rw [hL]
  tauto

/-- **Associative Left-Composition Right-Extension Dichotomy (`a ∘ b` vs. `(u ∘ a) ∘ b`)**:
    for all strong movers `a, u, b : Self ho`,
    `Coinc (a ∘ b) ((u ∘ a) ∘ b) ↔ (a ∘ b)(crit (a ∘ b)) < crit u`. -/
theorem coinc_comp_right_of_comp_left_iff (a u b : Self ho) :
    Coinc ((Cmp).comp a b) ((Cmp).comp ((Cmp).comp u a) b) ↔
      (Alg).act ((Cmp).comp a b) ((Alg).crit ((Cmp).comp a b)) < (Alg).crit u := by
  rw [coinc_congr rfl (crit_comp_assoc_eq u a b) (fun _ => rfl) (act_comp_assoc_eq u a b)]
  exact coincident_comp_left_iff ((Cmp).comp a b) u

/-- **Braid-vs-Composition Right-Extension Dichotomy (`(a · g) ∘ a` vs. `(a ∘ g) ∘ a`)**:
    for all strong movers `a, g : Self ho`,
    `Coinc ((a · g) ∘ a) ((a ∘ g) ∘ a) ↔ crit g < crit a`. -/
theorem coinc_comp_right_braid_vs_comp_iff (a g : Self ho) :
    Coinc ((Cmp).comp ((Alg).app a g) a) ((Cmp).comp ((Cmp).comp a g) a) ↔
      (Alg).crit g < (Alg).crit a := by
  rw [coinc_congr (crit_comp_braid_eq a g) (crit_comp_assoc_eq a g a)
        (act_comp_braid_eq a g) (act_comp_assoc_eq a g a),
      coinc_comp_left_iff, crit_comp_eq_min]
  have hfalse : ¬ ((Alg).crit a < (Alg).crit g ∧ (Alg).crit a < min ((Alg).crit g) ((Alg).crit a)) := by
    rintro ⟨_, hlt⟩
    exact (lt_of_lt_of_le hlt (min_le_right _ _)).false
  have hR : Coinc g ((Cmp).comp g a) ↔ (Alg).crit g < (Alg).crit a :=
    coincident_comp_right_iff g a
  rw [hR]
  tauto

private theorem iterate_strictMono_of_crit_le (u : Self ho) {x : Set.Iio o}
    (hx : (Alg).crit u ≤ x) : StrictMono (fun n : ℕ => ((Alg).act u)^[n] x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hge : (Alg).crit u ≤ ((Alg).act u)^[n] x := by
    induction n with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Alg).act_strictMono u).le_apply
  rw [Function.iterate_succ_apply']
  exact GeminiRecoverCompCoinc.act_gt_self_of_crit_le u hge

/-- **Exact Composition-Power Coincidence Law**:
    for every strong mover `u : Self ho` and all `m, k : ℕ`,
    `Coinc (compPowMover u m) (compPowMover u k) ↔ m = k`. -/
theorem coinc_compPowMover_iff (u : Self ho) (m k : ℕ) :
    Coinc (compPowMover u m) (compPowMover u k) ↔ m = k := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxu : (Alg).crit u ≤ x := by
      have h1 : (Alg).crit (compPowMover u m) ≤ x := (le_max_left _ _).trans hx
      rwa [crit_compPowMover] at h1
    rw [act_compPowMover, act_compPowMover] at heq
    have hsucc : m + 1 = k + 1 := (iterate_strictMono_of_crit_le u hxu).injective heq
    omega
  · rintro rfl
    exact ⟨(Alg).crit (compPowMover u m), by simp, rfl⟩

/-- **Braid-Image Composition-Power Right-Composition Dichotomy**:
    for all strong movers `b, u : Self ho` and all `m, k : ℕ`,
    `Coinc ((b · u^[m+1]) ∘ b) ((b · u^[k+1]) ∘ b) ↔ crit b < crit u ∨ m = k`. -/
theorem coinc_comp_right_braid_compPow_iff (b u : Self ho) (m k : ℕ) :
    Coinc ((Cmp).comp ((Alg).app b (compPowMover u m)) b)
          ((Cmp).comp ((Alg).app b (compPowMover u k)) b) ↔
      (Alg).crit b < (Alg).crit u ∨ m = k := by
  rw [coinc_comp_right_braid_iff, crit_compPowMover, crit_compPowMover,
      and_self, coinc_compPowMover_iff]

/-- **Universal Sharpness Witness (Destruction of Coincidence by Right-Composition)**:
    for every strong mover `g : Self ho`, setting `a := g`, `u := g · g`, `b := g` gives a
    coincident pair `Coinc a (a ∘ u)` whose right-composition by `b` is non-coincident:
    `¬ Coinc (a ∘ b) ((a ∘ u) ∘ b)`. -/
theorem coinc_comp_right_destroys (g : Self ho) :
    Coinc g ((Cmp).comp g ((Alg).app g g)) ∧
      ¬ Coinc ((Cmp).comp g g) ((Cmp).comp ((Cmp).comp g ((Alg).app g g)) g) := by
  constructor
  · exact (coincident_comp_right_iff g ((Alg).app g g)).mpr
      (by rw [(Alg).crit_app]; exact (Alg).crit_lt g)
  · rw [coinc_comp_right_of_comp_right_iff]
    rintro (⟨hlt, _⟩ | hlt)
    · exact lt_irrefl _ hlt
    · rw [(Alg).crit_app] at hlt
      exact lt_irrefl _ hlt

/-- **Universal Sharpness Witness (Creation of Coincidence by Right-Composition)**:
    for every strong mover `g : Self ho`, setting `a := g · (g · g)`, `u := g · (g · g)`,
    `b := g` gives a non-coincident pair `¬ Coinc a (a ∘ u)` whose right-composition by `b`
    is coincident: `Coinc (a ∘ b) ((a ∘ u) ∘ b)`. -/
theorem coinc_comp_right_creates (g : Self ho) :
    let a := (Alg).app g ((Alg).app g g)
    ¬ Coinc a ((Cmp).comp a a) ∧
      Coinc ((Cmp).comp a g) ((Cmp).comp ((Cmp).comp a a) g) := by
  intro a
  constructor
  · rw [show Coinc a ((Cmp).comp a a) ↔ (Alg).crit a < (Alg).crit a from
        coincident_comp_right_iff a a]
    exact lt_irrefl _
  · rw [coinc_comp_right_of_comp_right_iff]
    right
    change (Alg).act g ((Alg).crit g) < (Alg).crit ((Alg).app g ((Alg).app g g))
    rw [(Alg).crit_app, (Alg).crit_app]
    exact (Alg).act_strictMono g ((Alg).crit_lt g)

end MoverLaws

/-! ## Section 2. All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

private theorem crit_lt_iff_crit_lt (z : Self ho) (z' : Self ho') (u v : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z v) ↔
    (Alg').crit (RealizeQiSource.eval Cmp' z' u) < (Alg').crit (RealizeQiSource.eval Cmp' z' v) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  rw [RealizeQiUniversality.critical H z L u,
      RealizeQiUniversality.critical H z L v,
      RealizeQiUniversality.critical H z' L' u,
      RealizeQiUniversality.critical H z' L' v,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]

private theorem pairSep_of_crit_ne (z : Self ho) (w₁ w₂ : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) := by
  have H := levelled z
  have L := universeLaws ho
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨RealizeQiComparison.index H w₁, ?_⟩
    rw [← RealizeQiUniversality.critical H z L w₁, (Alg).crit_fix _ _ hlt]
    exact ((Alg).crit_lt _).ne'
  · refine ⟨RealizeQiComparison.index H w₂, ?_⟩
    rw [← RealizeQiUniversality.critical H z L w₂, (Alg).crit_fix _ _ hgt]
    exact ((Alg).crit_lt _).ne

/-- Left-composition unconditionally preserves `PairSep` (on `γ z k`). -/
theorem pairSep_comp_left (z : Self ho) (a w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₁)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₂)) ∨
      RealizeQiSource.eval Cmp z (.comp a w₁) = RealizeQiSource.eval Cmp z (.comp a w₂) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₁)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₂)) (γ z k) := by
  rcases hsep with hne | heq | ⟨k, hk⟩
  · right; right
    obtain ⟨k, hk⟩ := pairSep_of_crit_ne z w₁ w₂ hne
    refine ⟨k, ?_⟩
    simp only [RealizeQiSource.eval, (Cmp).act_comp]
    exact fun h => hk (((Alg).act_strictMono _).injective h)
  · right; left
    simp only [RealizeQiSource.eval, heq]
  · right; right
    refine ⟨k, ?_⟩
    simp only [RealizeQiSource.eval, (Cmp).act_comp]
    exact fun h => hk (((Alg).act_strictMono _).injective h)

/-- Braid-image right-composition `(b · _) ∘ b` unconditionally preserves `PairSep`. -/
theorem pairSep_comp_right_braid (z : Self ho) (b w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.app b w₁) b)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.app b w₂) b)) ∨
      RealizeQiSource.eval Cmp z (.comp (.app b w₁) b) =
        RealizeQiSource.eval Cmp z (.comp (.app b w₂) b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp (.app b w₁) b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.app b w₂) b)) (γ z k) := by
  rcases hsep with hne | heq | ⟨k, hk⟩
  · right; right
    obtain ⟨k, hk⟩ := pairSep_of_crit_ne z w₁ w₂ hne
    refine ⟨k, ?_⟩
    simp only [RealizeQiSource.eval, (Cmp).act_comp, (Alg).act_app]
    exact fun h => hk (((Alg).act_strictMono _).injective h)
  · right; left
    simp only [RealizeQiSource.eval, heq]
  · right; right
    refine ⟨k, ?_⟩
    simp only [RealizeQiSource.eval, (Cmp).act_comp, (Alg).act_app]
    exact fun h => hk (((Alg).act_strictMono _).injective h)

/-- **Braid-Image Right-Composition Regime Invariance**:
    if `crit b < crit w₁ ∧ crit b < crit w₂` and `{w₁, w₂}` satisfies `PairSep`, then
    `{(b · w₁) ∘ b, (b · w₂) ∘ b}` is unconditionally `Fin 2`-invariant across arbitrary
    limit ranks and strong movers. -/
theorem two_invariant_comp_right_braid_of_lt_crit (z : Self ho) (z' : Self ho')
    (b w₁ w₂ : Code)
    (h1 : (Alg).crit (RealizeQiSource.eval Cmp z b) <
          (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (h2 : (Alg).crit (RealizeQiSource.eval Cmp z b) <
          (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P := by
  have h1' : (Alg').crit (RealizeQiSource.eval Cmp' z' b) <
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) :=
    (crit_lt_iff_crit_lt z z' b w₁).mp h1
  have h2' : (Alg').crit (RealizeQiSource.eval Cmp' z' b) <
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) :=
    (crit_lt_iff_crit_lt z z' b w₂).mp h2
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp (.app b w₁) b) (.comp (.app b w₂) b)
    (pairSep_comp_right_braid z b w₁ w₂ hsep)).mpr ?_ P
  have hL : Coinc (RealizeQiSource.eval Cmp z (.comp (.app b w₁) b))
      (RealizeQiSource.eval Cmp z (.comp (.app b w₂) b)) :=
    (coinc_comp_right_braid_iff _ _ _).mpr (Or.inl ⟨h1, h2⟩)
  have hR : Coinc (RealizeQiSource.eval Cmp' z' (.comp (.app b w₁) b))
      (RealizeQiSource.eval Cmp' z' (.comp (.app b w₂) b)) :=
    (coinc_comp_right_braid_iff _ _ _).mpr (Or.inl ⟨h1', h2'⟩)
  exact iff_of_true hL hR

/-- **Exact Braid-Image Right-Composition Cancellation for `Fin 2` Invariance**:
    when `¬ (crit b < crit w₁ ∧ crit b < crit w₂)` and `{w₁, w₂}` satisfies `PairSep`,
    all-`n` `Fin 2` invariance of `{(b · w₁) ∘ b, (b · w₂) ∘ b}` is equivalent to that
    of `{w₁, w₂}`. -/
theorem two_invariant_comp_right_braid_cancel_iff (z : Self ho) (z' : Self ho')
    (b w₁ w₂ : Code)
    (hnot : ¬ ((Alg).crit (RealizeQiSource.eval Cmp z b) <
               (Alg).crit (RealizeQiSource.eval Cmp z w₁) ∧
               (Alg).crit (RealizeQiSource.eval Cmp z b) <
               (Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P ↔
      Observes Cmp' z' ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) := by
  have hnot' : ¬ ((Alg').crit (RealizeQiSource.eval Cmp' z' b) <
                  (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ∧
                  (Alg').crit (RealizeQiSource.eval Cmp' z' b) <
                  (Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := by
    rintro ⟨h1', h2'⟩
    exact hnot ⟨(crit_lt_iff_crit_lt z z' b w₁).mpr h1',
                (crit_lt_iff_crit_lt z z' b w₂).mpr h2'⟩
  rw [GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
        (.comp (.app b w₁) b) (.comp (.app b w₂) b)
        (pairSep_comp_right_braid z b w₁ w₂ hsep),
      GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z' w₁ w₂ hsep]
  have hL : Coinc (RealizeQiSource.eval Cmp z (.comp (.app b w₁) b))
        (RealizeQiSource.eval Cmp z (.comp (.app b w₂) b)) ↔
      Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) := by
    change Coinc ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z b)
        (RealizeQiSource.eval Cmp z w₁)) (RealizeQiSource.eval Cmp z b))
      ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z b)
        (RealizeQiSource.eval Cmp z w₂)) (RealizeQiSource.eval Cmp z b)) ↔ _
    rw [coinc_comp_right_braid_iff]
    tauto
  have hR : Coinc (RealizeQiSource.eval Cmp' z' (.comp (.app b w₁) b))
        (RealizeQiSource.eval Cmp' z' (.comp (.app b w₂) b)) ↔
      Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂) := by
    change Coinc ((Cmp').comp ((Alg').app (RealizeQiSource.eval Cmp' z' b)
        (RealizeQiSource.eval Cmp' z' w₁)) (RealizeQiSource.eval Cmp' z' b))
      ((Cmp').comp ((Alg').app (RealizeQiSource.eval Cmp' z' b)
        (RealizeQiSource.eval Cmp' z' w₂)) (RealizeQiSource.eval Cmp' z' b)) ↔ _
    rw [coinc_comp_right_braid_iff]
    tauto
  exact iff_congr hL hR

/-- **Equal-Shift Braid-Image Right-Composition `Fin 2` Invariance**:
    for all `b, w₁, w₂ : Code` with `codeShift w₁ = codeShift w₂` and `PairSep z w₁ w₂`,
    `{(b · w₁) ∘ b, (b · w₂) ∘ b}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_right_braid_of_codeShift_eq (z : Self ho) (z' : Self ho')
    (b w₁ w₂ : Code) (hshift : codeShift w₁ = codeShift w₂)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b w₁) b, .comp (.app b w₂) b} : Set Code) P := by
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp (.app b w₁) b) (.comp (.app b w₂) b)
    (pairSep_comp_right_braid z b w₁ w₂ hsep)).mpr ?_ P
  have hL : Coinc (RealizeQiSource.eval Cmp z (.comp (.app b w₁) b))
      (RealizeQiSource.eval Cmp z (.comp (.app b w₂) b)) :=
    (coinc_comp_right_braid_iff _ _ _).mpr (Or.inr (coinc_of_codeShift_eq z hshift))
  have hR : Coinc (RealizeQiSource.eval Cmp' z' (.comp (.app b w₁) b))
      (RealizeQiSource.eval Cmp' z' (.comp (.app b w₂) b)) :=
    (coinc_comp_right_braid_iff _ _ _).mpr (Or.inr (coinc_of_codeShift_eq z' hshift))
  exact iff_of_true hL hR

/-- **Unconditional All-`n` `Fin 2` Invariance for `{a ∘ b, (a ∘ u) ∘ b}`** (zero hypotheses). -/
theorem two_invariant_pair_comp_right_of_comp_right (z : Self ho) (z' : Self ho')
    (a u b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a b, .comp (.comp a u) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp a b, .comp (.comp a u) b} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a b)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.comp a u) b)) ∨
      RealizeQiSource.eval Cmp z (.comp a b) =
        RealizeQiSource.eval Cmp z (.comp (.comp a u) b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp a b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp a u) b)) (γ z k) := by
    right; right
    rcases comp_left_ne_at_crit (RealizeQiSource.eval Cmp z b)
        (RealizeQiSource.eval Cmp z u) with h1 | h2
    · refine ⟨RealizeQiComparison.index H b, ?_⟩
      rw [← RealizeQiUniversality.critical H z L b]
      simp only [RealizeQiSource.eval, (Cmp).act_comp]
      rw [(Cmp).act_comp] at h1
      exact fun h => h1 (((Alg).act_strictMono _).injective h)
    · refine ⟨RealizeQiComparison.index H u, ?_⟩
      rw [← RealizeQiUniversality.critical H z L u]
      simp only [RealizeQiSource.eval, (Cmp).act_comp]
      rw [(Cmp).act_comp] at h2
      exact fun h => h2 (((Alg).act_strictMono _).injective h)
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp a b) (.comp (.comp a u) b) hsep).mpr ?_ P
  change Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))
      ((Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z u))
        (RealizeQiSource.eval Cmp z b)) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' b))
      ((Cmp').comp ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' u))
        (RealizeQiSource.eval Cmp' z' b))
  rw [coinc_comp_right_of_comp_right_iff, coinc_comp_right_of_comp_right_iff]
  have h1 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z b) ↔
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) < (Alg').crit (RealizeQiSource.eval Cmp' z' b) :=
    crit_lt_iff_crit_lt z z' a b
  have h2 : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z u) ↔
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) < (Alg').crit (RealizeQiSource.eval Cmp' z' u) :=
    crit_lt_iff_crit_lt z z' a u
  have h3 : (Alg).act (RealizeQiSource.eval Cmp z b) ((Alg).crit (RealizeQiSource.eval Cmp z b)) <
        (Alg).crit (RealizeQiSource.eval Cmp z u) ↔
      (Alg').act (RealizeQiSource.eval Cmp' z' b) ((Alg').crit (RealizeQiSource.eval Cmp' z' b)) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' u) := by
    have hb : (Alg).act (RealizeQiSource.eval Cmp z b) ((Alg).crit (RealizeQiSource.eval Cmp z b)) =
        (Alg).crit (RealizeQiSource.eval Cmp z (.app b b)) := by
      rw [RealizeQiSource.eval, (Alg).crit_app]
    have hb' : (Alg').act (RealizeQiSource.eval Cmp' z' b)
        ((Alg').crit (RealizeQiSource.eval Cmp' z' b)) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' (.app b b)) := by
      rw [RealizeQiSource.eval, (Alg').crit_app]
    rw [hb, hb']
    exact crit_lt_iff_crit_lt z z' (.app b b) u
  exact or_congr (and_congr h1 h2) h3

/-- **Unconditional All-`n` `Fin 2` Invariance for `{a ∘ b, (u ∘ a) ∘ b}`** (zero hypotheses). -/
theorem two_invariant_pair_comp_right_of_comp_left (z : Self ho) (z' : Self ho')
    (a u b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a b, .comp (.comp u a) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp a b, .comp (.comp u a) b} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a b)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.comp u a) b)) ∨
      RealizeQiSource.eval Cmp z (.comp a b) =
        RealizeQiSource.eval Cmp z (.comp (.comp u a) b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp a b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp u a) b)) (γ z k) := by
    right; right
    rcases comp_left_ne_at_crit (RealizeQiSource.eval Cmp z (.comp a b))
        (RealizeQiSource.eval Cmp z u) with h1 | h2
    · refine ⟨RealizeQiComparison.index H (.comp a b), ?_⟩
      rw [← RealizeQiUniversality.critical H z L (.comp a b)]
      simpa only [RealizeQiSource.eval, act_comp_assoc_eq] using h1
    · refine ⟨RealizeQiComparison.index H u, ?_⟩
      rw [← RealizeQiUniversality.critical H z L u]
      simpa only [RealizeQiSource.eval, act_comp_assoc_eq] using h2
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp a b) (.comp (.comp u a) b) hsep).mpr ?_ P
  change Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))
      ((Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z a))
        (RealizeQiSource.eval Cmp z b)) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' b))
      ((Cmp').comp ((Cmp').comp (RealizeQiSource.eval Cmp' z' u) (RealizeQiSource.eval Cmp' z' a))
        (RealizeQiSource.eval Cmp' z' b))
  rw [coinc_comp_right_of_comp_left_iff, coinc_comp_right_of_comp_left_iff]
  have hab : (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))
        ((Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app (.comp a b) (.comp a b))) := by
    rw [RealizeQiSource.eval, (Alg).crit_app]; rfl
  have hab' : (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' b))
        ((Alg').crit ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' b))) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (.app (.comp a b) (.comp a b))) := by
    rw [RealizeQiSource.eval, (Alg').crit_app]; rfl
  rw [hab, hab']
  exact crit_lt_iff_crit_lt z z' (.app (.comp a b) (.comp a b)) u

/-- **Unconditional All-`n` `Fin 2` Invariance for `{(a · g) ∘ a, (a ∘ g) ∘ a}`** (zero hypotheses). -/
theorem two_invariant_pair_comp_right_braid_vs_comp (z : Self ho) (z' : Self ho')
    (a g : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app a g) a, .comp (.comp a g) a} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app a g) a, .comp (.comp a g) a} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.app a g) a)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (.comp (.comp a g) a)) ∨
      RealizeQiSource.eval Cmp z (.comp (.app a g) a) =
        RealizeQiSource.eval Cmp z (.comp (.comp a g) a) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp (.app a g) a)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (.comp a g) a)) (γ z k) := by
    right; right
    rcases comp_right_ne_at_crit (RealizeQiSource.eval Cmp z g)
        (RealizeQiSource.eval Cmp z a) with h1 | h2
    · refine ⟨RealizeQiComparison.index H g, ?_⟩
      rw [← RealizeQiUniversality.critical H z L g]
      simp only [RealizeQiSource.eval, (Cmp).act_comp, (Alg).act_app]
      rw [(Cmp).act_comp] at h1
      exact fun h => h1 (((Alg).act_strictMono _).injective h)
    · refine ⟨RealizeQiComparison.index H a, ?_⟩
      rw [← RealizeQiUniversality.critical H z L a]
      simp only [RealizeQiSource.eval, (Cmp).act_comp, (Alg).act_app]
      rw [(Cmp).act_comp] at h2
      exact fun h => h2 (((Alg).act_strictMono _).injective h)
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp (.app a g) a) (.comp (.comp a g) a) hsep).mpr ?_ P
  change Coinc ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z g))
        (RealizeQiSource.eval Cmp z a))
      ((Cmp).comp ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z g))
        (RealizeQiSource.eval Cmp z a)) ↔
    Coinc ((Cmp').comp ((Alg').app (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' g))
        (RealizeQiSource.eval Cmp' z' a))
      ((Cmp').comp ((Cmp').comp (RealizeQiSource.eval Cmp' z' a) (RealizeQiSource.eval Cmp' z' g))
        (RealizeQiSource.eval Cmp' z' a))
  rw [coinc_comp_right_braid_vs_comp_iff, coinc_comp_right_braid_vs_comp_iff]
  exact crit_lt_iff_crit_lt z z' g a

/-- **Unconditional All-`n` `Fin 2` Invariance for `{(b · compPow u m) ∘ b, (b · compPow u k) ∘ b}`**
    (zero hypotheses, for all `b, u : Code` and all `m, k : ℕ`). -/
theorem two_invariant_pair_comp_right_braid_compPow (z : Self ho) (z' : Self ho')
    (b u : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b (compPow u m)) b, .comp (.app b (compPow u k)) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b (compPow u m)) b, .comp (.app b (compPow u k)) b} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep_pow : (Alg).crit (RealizeQiSource.eval Cmp z (compPow u m)) ≠
        (Alg).crit (RealizeQiSource.eval Cmp z (compPow u k)) ∨
      RealizeQiSource.eval Cmp z (compPow u m) = RealizeQiSource.eval Cmp z (compPow u k) ∨
      ∃ j : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (compPow u m)) (γ z j) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (compPow u k)) (γ z j) := by
    by_cases hmk : m = k
    · right; left; subst hmk; rfl
    · right; right
      refine ⟨RealizeQiComparison.index H u, ?_⟩
      rw [← RealizeQiUniversality.critical H z L u,
          eval_compPow, eval_compPow, act_compPowMover, act_compPowMover]
      intro heq
      have hsucc : m + 1 = k + 1 :=
        (iterate_strictMono_of_crit_le (RealizeQiSource.eval Cmp z u) le_rfl).injective heq
      exact hmk (by omega)
  refine (GeminiRecoverAppCompTowerCoinc.two_invariant_pair_iff_coinc z z'
    (.comp (.app b (compPow u m)) b) (.comp (.app b (compPow u k)) b)
    (pairSep_comp_right_braid z b (compPow u m) (compPow u k) hsep_pow)).mpr ?_ P
  change Coinc ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z b)
        (RealizeQiSource.eval Cmp z (compPow u m))) (RealizeQiSource.eval Cmp z b))
      ((Cmp).comp ((Alg).app (RealizeQiSource.eval Cmp z b)
        (RealizeQiSource.eval Cmp z (compPow u k))) (RealizeQiSource.eval Cmp z b)) ↔
    Coinc ((Cmp').comp ((Alg').app (RealizeQiSource.eval Cmp' z' b)
        (RealizeQiSource.eval Cmp' z' (compPow u m))) (RealizeQiSource.eval Cmp' z' b))
      ((Cmp').comp ((Alg').app (RealizeQiSource.eval Cmp' z' b)
        (RealizeQiSource.eval Cmp' z' (compPow u k))) (RealizeQiSource.eval Cmp' z' b))
  rw [eval_compPow, eval_compPow, eval_compPow, eval_compPow,
      coinc_comp_right_braid_compPow_iff, coinc_comp_right_braid_compPow_iff]
  exact or_congr (crit_lt_iff_crit_lt z z' b u) Iff.rfl

/-- **Unconditional All-`n` `Fin 2` Invariance for `{(b · v) ∘ b, (b · (u · v)) ∘ b}`**
    (zero hypotheses, for all `b, u, v : Code`). -/
theorem two_invariant_pair_comp_right_braid_app_right (z : Self ho) (z' : Self ho')
    (b u v : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (.app b v) b, .comp (.app b (.app u v)) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (.app b v) b, .comp (.app b (.app u v)) b} : Set Code) P :=
  two_invariant_comp_right_braid_of_codeShift_eq z z' b v (.app u v) rfl
    (pairSep_app_right z u v) P

end Fin2Invariance

#print axioms coinc_comp_right_iff
#print axioms coinc_comp_right_of_lt_crit
#print axioms coinc_comp_right_braid_iff
#print axioms coinc_comp_right_of_comp_right_iff
#print axioms coinc_comp_right_of_comp_left_iff
#print axioms coinc_comp_right_braid_vs_comp_iff
#print axioms coinc_compPowMover_iff
#print axioms coinc_comp_right_braid_compPow_iff
#print axioms coinc_comp_right_destroys
#print axioms coinc_comp_right_creates
#print axioms pairSep_comp_left
#print axioms pairSep_comp_right_braid
#print axioms two_invariant_comp_right_braid_of_lt_crit
#print axioms two_invariant_comp_right_braid_cancel_iff
#print axioms two_invariant_comp_right_braid_of_codeShift_eq
#print axioms two_invariant_pair_comp_right_of_comp_right
#print axioms two_invariant_pair_comp_right_of_comp_left
#print axioms two_invariant_pair_comp_right_braid_vs_comp
#print axioms two_invariant_pair_comp_right_braid_compPow
#print axioms two_invariant_pair_comp_right_braid_app_right

end LogicUnity.CrossRepo.GeminiRecoverRightCompCoincPairs
