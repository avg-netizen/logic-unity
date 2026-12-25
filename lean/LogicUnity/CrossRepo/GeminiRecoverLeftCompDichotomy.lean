import LogicUnity.CrossRepo.GeminiRecoverUnequalShiftDominance

/-!
# RECOVER: Unconditional Left-Composition Coincidence Dichotomy, `PairSep` Equivalence, and All-`n` `Fin 2` Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** for left-composition
`{.comp a w₁, .comp a w₂}` and iterated left-composition prefix lists
`{compPrefixList l w₁, compPrefixList l w₂}` across arbitrary limit ranks `o, o'` and
arbitrary strong movers `z : Self ho`, `z' : Self ho'`:

1. **Unconditional Left-Composition Coincidence Dichotomy (Zero Side Conditions)**:
   - `coinc_comp_left_iff`: for all strong movers `a, g, h : Self ho`,
     `Coinc (a ∘ g) (a ∘ h) ↔ crit a < min (crit g) (crit h) ∨ Coinc g h`.
   - `coinc_compList_left_iff`: for every prefix list `l : List (Self ho)` and all `g, h : Self ho`,
     `Coinc (l.foldr comp g) (l.foldr comp h) ↔ (∃ a ∈ l, crit a < min (crit g) (crit h)) ∨ Coinc g h`.
   - `coinc_comp_left_strict_not_cancel`: sharpness witness showing `crit a < min (crit g) (crit h)`
     genuinely creates coincidence out of a non-coincident pair (`a = g`, `u = g · g`, `v = (g · g) ∘ (g · g)`).
2. **Exact Unconditional `PairSep` Equivalence under Left-Composition**:
   - `comp_left_injective`: `a ∘ g = a ∘ h ↔ g = h` for all `a, g, h : Self ho`.
   - `pairSep_iff_eq_or_exists_gamma_ne`: `PairSep z w₁ w₂ ↔ eval z w₁ = eval z w₂ ∨ ∃ k, act w₁ (γ k) ≠ act w₂ (γ k)`.
   - `pairSep_comp_left_iff` & `pairSep_compPrefixList_iff`:
     `PairSep z (.comp a w₁) (.comp a w₂) ↔ PairSep z w₁ w₂` (zero critical-point bounds).
   - `pairSep_mover_invariant`: `PairSep z w₁ w₂ ↔ PairSep z' w₁ w₂`.
3. **All-`n` `Fin 2` Left-Composition Reduction** (every item assumes `PairSep z w₁ w₂`). (Header corrected when filed, N:integrate-gemini-11.):
   - `two_invariant_comp_left_cancel_iff_of_min_le`: exact `Fin 2` cancellation for
     `min (crit w₁) (crit w₂) ≤ crit a` (strictly generalizing `GeminiRecoverCompCoinc.two_invariant_comp_left_cancel_iff`,
     which required `max (crit w₁) (crit w₂) ≤ crit a`).
   - `two_invariant_comp_left_of_lt_min`: all-`n` `Fin 2` invariance in the
     shielded regime `crit a < min (crit w₁) (crit w₂)` whenever `PairSep z w₁ w₂` holds
     (even when `Coinc w₁ w₂` is unknown).
   - `two_invariant_compPrefixList_cancel_iff_of_forall_min_le` and
     `two_invariant_compPrefixList_of_exists_lt_min`: full prefix-list generalizations.
4. **Zero-`PairSep` Concrete Unconditional Families**:
   - `two_invariant_comp_left_of_lt_min_of_crit_ne` (shielded unequal-crit pairs).
   - `two_invariant_comp_left_of_lt_min_of_codeShift_ne` and `..._base` (shielded unequal-shift pairs).
   - `two_invariant_comp_left_cancel_iff_of_min_le_of_crit_ne` and `..._codeShift_ne`.
   - `two_invariant_comp_left_app_self`: `{w ∘ (w · u), w ∘ (w · v)}` unconditionally for all
     `w, u, v` with `crit w ≤ crit u`, `crit w ≤ crit v`, and `PairSep z u v` (in particular
     for all `crit u ≠ crit v` or `codeShift u ≠ codeShift v`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverUnequalShiftDominance
open scoped Classical

universe u v

/-! ## Section 1. Unconditional Left-Composition Coincidence Dichotomy -/

section MoverDichotomy

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- Coincidence of two strong movers on or above the maximum of their critical points. -/
def Coinc (g h : Self ho) : Prop :=
  ∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧ (Alg).act g x = (Alg).act h x

/-- Iterated left-composition of a list of strong movers onto a base mover. -/
noncomputable def compListMover (l : List (Self ho)) (g : Self ho) : Self ho :=
  l.foldr (Cmp).comp g

theorem crit_comp_min (a g : Self ho) :
    (Alg).crit ((Cmp).comp a g) = min ((Alg).crit a) ((Alg).crit g) :=
  (Cmp).crit_comp a g

theorem max_crit_comp_left (a g h : Self ho) :
    max ((Alg).crit ((Cmp).comp a g)) ((Alg).crit ((Cmp).comp a h)) =
      min ((Alg).crit a) (max ((Alg).crit g) ((Alg).crit h)) := by
  rw [(Cmp).crit_comp, (Cmp).crit_comp, min_max_distrib_left]

/-- **Shielded Regime**: if `crit a < min (crit g) (crit h)`, then `a ∘ g` and `a ∘ h`
    unconditionally coincide at `x = crit a` (regardless of whether `g` and `h` coincide). -/
theorem coinc_comp_left_of_lt (a g h : Self ho)
    (hlt : (Alg).crit a < min ((Alg).crit g) ((Alg).crit h)) :
    Coinc ((Cmp).comp a g) ((Cmp).comp a h) := by
  have hltg : (Alg).crit a < (Alg).crit g := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlth : (Alg).crit a < (Alg).crit h := lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨(Alg).crit a, ?_, ?_⟩
  · rw [max_crit_comp_left]
    exact min_le_left _ _
  · rw [(Cmp).act_comp, (Cmp).act_comp, (Alg).crit_fix g _ hltg, (Alg).crit_fix h _ hlth]

/-- **Unshielded Regime**: if `min (crit g) (crit h) ≤ crit a`, then `a ∘ g` and `a ∘ h`
    coincide if and only if `g` and `h` coincide. -/
theorem coinc_comp_left_iff_of_min_le (a g h : Self ho)
    (hle : min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).crit a) :
    Coinc ((Cmp).comp a g) ((Cmp).comp a h) ↔ Coinc g h := by
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [max_crit_comp_left] at hx
    rw [(Cmp).act_comp, (Cmp).act_comp] at heq
    have hgh : (Alg).act g x = (Alg).act h x := ((Alg).act_strictMono a).injective heq
    refine ⟨x, ?_, hgh⟩
    by_contra hlt
    push Not at hlt
    have hmin_le_x : min ((Alg).crit g) ((Alg).crit h) ≤ x := by
      rcases le_total ((Alg).crit a) (max ((Alg).crit g) ((Alg).crit h)) with ha | ha
      · rw [min_eq_left ha] at hx
        exact le_trans hle hx
      · rw [min_eq_right ha] at hx
        exact absurd hx (not_le_of_gt hlt)
    rcases le_total ((Alg).crit g) ((Alg).crit h) with hcg | hch
    · rw [min_eq_left hcg] at hmin_le_x
      rw [max_eq_right hcg] at hlt
      have hgx : x < (Alg).act g x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le g hmin_le_x
      have hhx : (Alg).act h x = x := (Alg).crit_fix h x hlt
      exact (ne_of_gt hgx) (hgh.trans hhx)
    · rw [min_eq_right hch] at hmin_le_x
      rw [max_eq_left hch] at hlt
      have hhx : x < (Alg).act h x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le h hmin_le_x
      have hgx : (Alg).act g x = x := (Alg).crit_fix g x hlt
      exact (ne_of_lt hhx) (hgx.symm.trans hgh)
  · rintro ⟨x, hx, hgh⟩
    refine ⟨x, ?_, ?_⟩
    · rw [max_crit_comp_left]
      exact le_trans (min_le_right _ _) hx
    · rw [(Cmp).act_comp, (Cmp).act_comp, hgh]

/-- **Exact Unconditional Left-Composition Coincidence Dichotomy**:
    for all strong movers `a, g, h : Self ho` (with zero critical-point side conditions),
    `Coinc (a ∘ g) (a ∘ h) ↔ crit a < min (crit g) (crit h) ∨ Coinc g h`. -/
theorem coinc_comp_left_iff (a g h : Self ho) :
    Coinc ((Cmp).comp a g) ((Cmp).comp a h) ↔
      (Alg).crit a < min ((Alg).crit g) ((Alg).crit h) ∨ Coinc g h := by
  by_cases hlt : (Alg).crit a < min ((Alg).crit g) ((Alg).crit h)
  · exact ⟨fun _ => Or.inl hlt, fun _ => coinc_comp_left_of_lt a g h hlt⟩
  · have hle : min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).crit a := not_lt.mp hlt
    rw [coinc_comp_left_iff_of_min_le a g h hle]
    exact ⟨Or.inr, fun h => h.resolve_left hlt⟩

theorem crit_compListMover_le (l : List (Self ho)) (g : Self ho) :
    (Alg).crit (compListMover l g) ≤ (Alg).crit g := by
  induction l with
  | nil => exact le_rfl
  | cons a tl ih =>
    change (Alg).crit ((Cmp).comp a (compListMover tl g)) ≤ (Alg).crit g
    rw [(Cmp).crit_comp]
    exact le_trans (min_le_right _ _) ih

theorem min_crit_compListMover_eq_of_forall_le (l : List (Self ho)) (g h : Self ho)
    (hall : ∀ a ∈ l, min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).crit a) :
    min ((Alg).crit (compListMover l g)) ((Alg).crit (compListMover l h)) =
      min ((Alg).crit g) ((Alg).crit h) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ha : min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).crit a :=
      hall a List.mem_cons_self
    have htl : min ((Alg).crit (compListMover tl g)) ((Alg).crit (compListMover tl h)) =
        min ((Alg).crit g) ((Alg).crit h) :=
      ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
    change min ((Alg).crit ((Cmp).comp a (compListMover tl g)))
               ((Alg).crit ((Cmp).comp a (compListMover tl h))) = _
    rw [(Cmp).crit_comp, (Cmp).crit_comp]
    have hdist : min (min ((Alg).crit a) ((Alg).crit (compListMover tl g)))
        (min ((Alg).crit a) ((Alg).crit (compListMover tl h))) =
        min ((Alg).crit a)
          (min ((Alg).crit (compListMover tl g)) ((Alg).crit (compListMover tl h))) := by
      simp [min_assoc, min_left_comm]
    rw [hdist, htl, min_eq_right ha]

/-- **Exact Iterated Left-Composition Coincidence Dichotomy**:
    for every prefix list `l : List (Self ho)` and all `g, h : Self ho`,
    `Coinc (l.foldr comp g) (l.foldr comp h) ↔ (∃ a ∈ l, crit a < min (crit g) (crit h)) ∨ Coinc g h`. -/
theorem coinc_compList_left_iff (l : List (Self ho)) (g h : Self ho) :
    Coinc (compListMover l g) (compListMover l h) ↔
      (∃ a ∈ l, (Alg).crit a < min ((Alg).crit g) ((Alg).crit h)) ∨ Coinc g h := by
  induction l with
  | nil =>
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (by simp)⟩
  | cons a tl ih =>
    change Coinc ((Cmp).comp a (compListMover tl g)) ((Cmp).comp a (compListMover tl h)) ↔ _
    rw [coinc_comp_left_iff, ih]
    constructor
    · rintro (hlt | (⟨b, hb, hblt⟩ | hgh))
      · left
        refine ⟨a, List.mem_cons_self, lt_of_lt_of_le hlt ?_⟩
        exact min_le_min (crit_compListMover_le tl g) (crit_compListMover_le tl h)
      · exact Or.inl ⟨b, List.mem_cons_of_mem a hb, hblt⟩
      · exact Or.inr hgh
    · rintro (⟨b, hb, hblt⟩ | hgh)
      · rw [List.mem_cons] at hb
        rcases hb with rfl | hbtl
        · by_cases hex : ∃ c ∈ tl, (Alg).crit c < min ((Alg).crit g) ((Alg).crit h)
          · exact Or.inr (Or.inl hex)
          · push Not at hex
            left
            rw [min_crit_compListMover_eq_of_forall_le tl g h hex]
            exact hblt
        · exact Or.inr (Or.inl ⟨b, hbtl, hblt⟩)
      · exact Or.inr (Or.inr hgh)

/-- **Sharpness Witness**: for every strong mover `g : Self ho`, setting `a = g`, `u = g · g`,
    and `v = (g · g) ∘ (g · g)` yields `crit a < min (crit u) (crit v)`, `¬ Coinc u v`, and
    `Coinc (a ∘ u) (a ∘ v)`. Thus `min (crit u) (crit v) ≤ crit a` is sharp for cancellation. -/
theorem coinc_comp_left_strict_not_cancel (g : Self ho) :
    let u := (Alg).app g g
    let v := (Cmp).comp u u
    (Alg).crit g < min ((Alg).crit u) ((Alg).crit v) ∧
    ¬ Coinc u v ∧
    Coinc ((Cmp).comp g u) ((Cmp).comp g v) := by
  intro u v
  have hcu : (Alg).crit u = (Alg).act g ((Alg).crit g) := (Alg).crit_app g g
  have hcv : (Alg).crit v = (Alg).crit u := by
    change (Alg).crit ((Cmp).comp u u) = (Alg).crit u
    rw [(Cmp).crit_comp, min_self]
  have hlt : (Alg).crit g < min ((Alg).crit u) ((Alg).crit v) := by
    rw [hcv, min_self, hcu]
    exact GeminiRecoverCompCoinc.act_gt_self_of_crit_le g le_rfl
  refine ⟨hlt, ?_, coinc_comp_left_of_lt g u v hlt⟩
  rintro ⟨x, hx, heq⟩
  rw [hcv, max_self] at hx
  have hux_gt : x < (Alg).act u x := GeminiRecoverCompCoinc.act_gt_self_of_crit_le u hx
  have huv_lt : (Alg).act u x < (Alg).act v x := by
    change (Alg).act u x < (Alg).act ((Cmp).comp u u) x
    rw [(Cmp).act_comp]
    exact (Alg).act_strictMono u hux_gt
  exact (ne_of_lt huv_lt) heq

end MoverDichotomy

/-! ## Section 2. Exact Unconditional `PairSep` Equivalence under Left-Composition -/

section PairSepLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Iterated left-composition of a list of `Code` prefixes onto a base code. -/
def compPrefixList (l : List Code) (w : Code) : Code :=
  l.foldr Code.comp w

theorem eval_compPrefixList (z : Self ho) (l : List Code) (w : Code) :
    RealizeQiSource.eval Cmp z (compPrefixList l w) =
      compListMover (l.map (RealizeQiSource.eval Cmp z)) (RealizeQiSource.eval Cmp z w) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [compPrefixList, List.foldr_cons, RealizeQiSource.eval, List.map_cons,
      compListMover] at ih ⊢
    rw [ih]
    rfl

/-- Separation predicate used by `GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc`. -/
def PairSep (z : Self ho) (w₁ w₂ : Code) : Prop :=
  (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
  RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
  ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
    (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)

/-- Left-composition on `Self ho` is injective (`a ∘ g = a ∘ h ↔ g = h`). -/
theorem comp_left_injective (a g h : Self ho) :
    (Cmp).comp a g = (Cmp).comp a h ↔ g = h := by
  constructor
  · intro heq
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have happ : a.val.val (g.val.val x) = a.val.val (h.val.val x) := by
      have h1 := congrArg (fun m : Self ho => m.val.val x) heq
      exact h1
    have hinj := Strong.form a.prop (Form.eq (o := o) (0 : Fin 2) 1)
      ![g.val.val x, h.val.val x]
    simpa [Function.comp] using hinj.mpr (by simpa [Function.comp] using happ)
  · intro heq; rw [heq]

/-- Two codes with distinct critical points always disagree on a named critical point `γ z k`. -/
theorem exists_gamma_ne_of_crit_ne (z : Self ho) {w₁ w₂ : Code}
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
           (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) := by
  have H := levelled z
  have L := universeLaws ho
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨RealizeQiComparison.index H w₁, ?_⟩
    have hc : (Alg).crit (RealizeQiSource.eval Cmp z w₁) =
        γ z (RealizeQiComparison.index H w₁) :=
      RealizeQiUniversality.critical H z L w₁
    rw [← hc]
    have h1 : (Alg).crit (RealizeQiSource.eval Cmp z w₁) <
        (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) :=
      GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ le_rfl
    have h2 : (Alg).act (RealizeQiSource.eval Cmp z w₂)
        ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) =
        (Alg).crit (RealizeQiSource.eval Cmp z w₁) :=
      (Alg).crit_fix _ _ hlt
    rw [h2]
    exact ne_of_gt h1
  · refine ⟨RealizeQiComparison.index H w₂, ?_⟩
    have hc : (Alg).crit (RealizeQiSource.eval Cmp z w₂) =
        γ z (RealizeQiComparison.index H w₂) :=
      RealizeQiUniversality.critical H z L w₂
    rw [← hc]
    have h1 : (Alg).act (RealizeQiSource.eval Cmp z w₁)
        ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) =
        (Alg).crit (RealizeQiSource.eval Cmp z w₂) :=
      (Alg).crit_fix _ _ hgt
    have h2 : (Alg).crit (RealizeQiSource.eval Cmp z w₂) <
        (Alg).act (RealizeQiSource.eval Cmp z w₂) ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) :=
      GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ le_rfl
    rw [h1]
    exact ne_of_lt h2

/-- Simplified form of `PairSep`: distinct critical points automatically yield a named `γ`-disagreement. -/
theorem pairSep_iff_eq_or_exists_gamma_ne (z : Self ho) (w₁ w₂ : Code) :
    PairSep z w₁ w₂ ↔
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) := by
  constructor
  · rintro (hne | heq | ⟨k, hk⟩)
    · exact Or.inr (exists_gamma_ne_of_crit_ne z hne)
    · exact Or.inl heq
    · exact Or.inr ⟨k, hk⟩
  · rintro (heq | ⟨k, hk⟩)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨k, hk⟩)

/-- **Exact Unconditional `PairSep` Equivalence under Left-Composition** (zero critical bounds). -/
theorem pairSep_comp_left_iff (z : Self ho) (a w₁ w₂ : Code) :
    PairSep z (.comp a w₁) (.comp a w₂) ↔ PairSep z w₁ w₂ := by
  rw [pairSep_iff_eq_or_exists_gamma_ne, pairSep_iff_eq_or_exists_gamma_ne]
  constructor
  · rintro (heq | ⟨k, hk⟩)
    · left
      exact (comp_left_injective (RealizeQiSource.eval Cmp z a) _ _).mp heq
    · right
      refine ⟨k, fun h => hk ?_⟩
      simp only [RealizeQiSource.eval, (Cmp).act_comp, h]
  · rintro (heq | ⟨k, hk⟩)
    · left
      simp only [RealizeQiSource.eval, heq]
    · right
      refine ⟨k, fun h => hk ?_⟩
      simp only [RealizeQiSource.eval, (Cmp).act_comp] at h
      exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z a)).injective h

/-- **Exact Unconditional `PairSep` Equivalence under Iterated Left-Composition**. -/
theorem pairSep_compPrefixList_iff (z : Self ho) (l : List Code) (w₁ w₂ : Code) :
    PairSep z (compPrefixList l w₁) (compPrefixList l w₂) ↔ PairSep z w₁ w₂ := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    change PairSep z (.comp a (compPrefixList tl w₁)) (.comp a (compPrefixList tl w₂)) ↔ _
    rw [pairSep_comp_left_iff, ih]

/-- `PairSep` is mover-invariant across arbitrary limit ranks `o, o'`. -/
theorem pairSep_mover_invariant (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    PairSep z w₁ w₂ ↔ PairSep z' w₁ w₂ := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hobs := RoadRecover.cross_rank z z'
  rw [pairSep_iff_eq_or_exists_gamma_ne, pairSep_iff_eq_or_exists_gamma_ne]
  refine or_congr (hobs.same w₁ w₂) (exists_congr fun k => ?_)
  constructor
  · intro hne heq'
    apply hne
    rw [RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k,
        RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k,
        (RealizeAbstractTables.strict Alg' z').injective.eq_iff] at heq'
    rw [RealizeQiUniversality.action (C := Cmp) H z L w₁ k,
        RealizeQiUniversality.action (C := Cmp) H z L w₂ k, heq']
  · intro hne' heq
    apply hne'
    rw [RealizeQiUniversality.action (C := Cmp) H z L w₁ k,
        RealizeQiUniversality.action (C := Cmp) H z L w₂ k,
        (RealizeAbstractTables.strict Alg z).injective.eq_iff] at heq
    rw [RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k,
        RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k, heq]

end PairSepLaws

/-! ## Section 3. Complete All-`n` `Fin 2` Left-Composition Classification -/

section Fin2Classification

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

private theorem crit_lt_min_iff (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z a) <
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ↔
    (Alg').crit (RealizeQiSource.eval Cmp' z' a) <
      min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
          ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := by
  have hobs := RoadRecover.cross_rank z z'
  simp only [lt_min_iff]
  exact and_congr (hobs.order a w₁) (hobs.order a w₂)

private theorem min_le_crit_iff (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code) :
    min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
        ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z a) ↔
    min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
        ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) := by
  rw [← not_lt, ← not_lt]
  exact not_congr (crit_lt_min_iff z z' a w₁ w₂)

/-- **Sharp Left-Composition Cancellation for `Fin 2` Invariance**:
    whenever `min (crit w₁) (crit w₂) ≤ crit a` (weakening the `max ≤ crit a` hypothesis of
    `GeminiRecoverCompCoinc.two_invariant_comp_left_cancel_iff`) and `PairSep z w₁ w₂`,
    full all-`n` `Fin 2` invariance on `{.comp a w₁, .comp a w₂}` holds **if and only if**
    it holds on `{w₁, w₂}`. -/
theorem two_invariant_comp_left_cancel_iff_of_min_le (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hle : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
           (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) := by
  have hle' : min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤
              (Alg').crit (RealizeQiSource.eval Cmp' z' a) :=
    (min_le_crit_iff z z' a w₁ w₂).mp hle
  have hsep_comp : PairSep z (.comp a w₁) (.comp a w₂) :=
    (pairSep_comp_left_iff z a w₁ w₂).mpr hsep
  rw [GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc z z' (.comp a w₁) (.comp a w₂) hsep_comp,
      GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc z z' w₁ w₂ hsep]
  have hz : Coinc (RealizeQiSource.eval Cmp z (.comp a w₁))
                  (RealizeQiSource.eval Cmp z (.comp a w₂)) ↔
            Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) :=
    coinc_comp_left_iff_of_min_le _ _ _ hle
  have hz' : Coinc (RealizeQiSource.eval Cmp' z' (.comp a w₁))
                   (RealizeQiSource.eval Cmp' z' (.comp a w₂)) ↔
             Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂) :=
    coinc_comp_left_iff_of_min_le _ _ _ hle'
  exact iff_congr hz hz'

/-- **Unconditional All-`n` `Fin 2` Invariance in the Shielded Left-Composition Regime**:
    whenever `crit a < min (crit w₁) (crit w₂)` and `PairSep z w₁ w₂`,
    `{.comp a w₁, .comp a w₂}` is unconditionally `Fin 2`-invariant across all limit ranks
    and strong movers (even if `Coinc w₁ w₂` is unknown). -/
theorem two_invariant_comp_left_of_lt_min (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z a) <
           min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : PairSep z w₁ w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
    Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P := by
  have hlt' : (Alg').crit (RealizeQiSource.eval Cmp' z' a) <
              min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) :=
    (crit_lt_min_iff z z' a w₁ w₂).mp hlt
  have hsep_comp : PairSep z (.comp a w₁) (.comp a w₂) :=
    (pairSep_comp_left_iff z a w₁ w₂).mpr hsep
  have hc : Coinc (RealizeQiSource.eval Cmp z (.comp a w₁))
                  (RealizeQiSource.eval Cmp z (.comp a w₂)) :=
    coinc_comp_left_of_lt _ _ _ hlt
  have hc' : Coinc (RealizeQiSource.eval Cmp' z' (.comp a w₁))
                   (RealizeQiSource.eval Cmp' z' (.comp a w₂)) :=
    coinc_comp_left_of_lt _ _ _ hlt'
  exact (GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc
    z z' (.comp a w₁) (.comp a w₂) hsep_comp).mpr (iff_of_true hc hc') P

/-- **Iterated Left-Composition Cancellation**: if every `a ∈ l` satisfies
    `min (crit w₁) (crit w₂) ≤ crit a` and `PairSep z w₁ w₂`, then `Fin 2` invariance on
    `{compPrefixList l w₁, compPrefixList l w₂}` is equivalent to `Fin 2` invariance on `{w₁, w₂}`. -/
theorem two_invariant_compPrefixList_cancel_iff_of_forall_min_le (z : Self ho) (z' : Self ho')
    (l : List Code) (w₁ w₂ : Code)
    (hall : ∀ a ∈ l, min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
                         ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
                     (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hsep : PairSep z w₁ w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({compPrefixList l w₁, compPrefixList l w₂} : Set Code) P ↔
      Observes Cmp' z' ({compPrefixList l w₁, compPrefixList l w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) := by
  have hall' : ∀ a ∈ l, min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
                            ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤
                        (Alg').crit (RealizeQiSource.eval Cmp' z' a) :=
    fun a ha => (min_le_crit_iff z z' a w₁ w₂).mp (hall a ha)
  have hsep_l : PairSep z (compPrefixList l w₁) (compPrefixList l w₂) :=
    (pairSep_compPrefixList_iff z l w₁ w₂).mpr hsep
  rw [GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc
        z z' (compPrefixList l w₁) (compPrefixList l w₂) hsep_l,
      GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc z z' w₁ w₂ hsep]
  have hz : Coinc (RealizeQiSource.eval Cmp z (compPrefixList l w₁))
                  (RealizeQiSource.eval Cmp z (compPrefixList l w₂)) ↔
            Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂) := by
    rw [eval_compPrefixList, eval_compPrefixList, coinc_compList_left_iff]
    refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
    rintro ⟨m, hm, hmlt⟩
    rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
    exact (not_lt_of_ge (hall a ha)) hmlt
  have hz' : Coinc (RealizeQiSource.eval Cmp' z' (compPrefixList l w₁))
                   (RealizeQiSource.eval Cmp' z' (compPrefixList l w₂)) ↔
             Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂) := by
    rw [eval_compPrefixList, eval_compPrefixList, coinc_compList_left_iff]
    refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
    rintro ⟨m, hm, hmlt⟩
    rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
    exact (not_lt_of_ge (hall' a ha)) hmlt
  exact iff_congr hz hz'

/-- **Iterated Shielded Left-Composition Invariance**: if some `a ∈ l` satisfies
    `crit a < min (crit w₁) (crit w₂)` and `PairSep z w₁ w₂`, then
    `{compPrefixList l w₁, compPrefixList l w₂}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_compPrefixList_of_exists_lt_min (z : Self ho) (z' : Self ho')
    (l : List Code) (w₁ w₂ : Code)
    (hex : ∃ a ∈ l, (Alg).crit (RealizeQiSource.eval Cmp z a) <
                    min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
                        ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : PairSep z w₁ w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({compPrefixList l w₁, compPrefixList l w₂} : Set Code) P ↔
    Observes Cmp' z' ({compPrefixList l w₁, compPrefixList l w₂} : Set Code) P := by
  rcases hex with ⟨a, ha, hlt⟩
  have hlt' : (Alg').crit (RealizeQiSource.eval Cmp' z' a) <
              min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) :=
    (crit_lt_min_iff z z' a w₁ w₂).mp hlt
  have hsep_l : PairSep z (compPrefixList l w₁) (compPrefixList l w₂) :=
    (pairSep_compPrefixList_iff z l w₁ w₂).mpr hsep
  have hc : Coinc (RealizeQiSource.eval Cmp z (compPrefixList l w₁))
                  (RealizeQiSource.eval Cmp z (compPrefixList l w₂)) := by
    rw [eval_compPrefixList, eval_compPrefixList, coinc_compList_left_iff]
    exact Or.inl ⟨RealizeQiSource.eval Cmp z a, List.mem_map_of_mem ha, hlt⟩
  have hc' : Coinc (RealizeQiSource.eval Cmp' z' (compPrefixList l w₁))
                   (RealizeQiSource.eval Cmp' z' (compPrefixList l w₂)) := by
    rw [eval_compPrefixList, eval_compPrefixList, coinc_compList_left_iff]
    exact Or.inl ⟨RealizeQiSource.eval Cmp' z' a, List.mem_map_of_mem ha, hlt'⟩
  exact (GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc
    z z' (compPrefixList l w₁) (compPrefixList l w₂) hsep_l).mpr (iff_of_true hc hc') P

end Fin2Classification

/-! ## Section 4. Zero-`PairSep` Concrete Unconditional Families -/

section ConcreteFamilies

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- **Zero-`PairSep` Shielded Unequal-Crit Invariance**:
    whenever `crit a < min (crit w₁) (crit w₂)` and `crit w₁ ≠ crit w₂`,
    `{.comp a w₁, .comp a w₂}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_left_of_lt_min_of_crit_ne (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z a) <
           min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
           (Alg).crit (RealizeQiSource.eval Cmp z w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
    Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P :=
  two_invariant_comp_left_of_lt_min z z' a w₁ w₂ hlt (Or.inl hne) P

/-- **Zero-`PairSep` Shielded Unequal-Shift Invariance**:
    whenever `crit a < min (crit w₁) (crit w₂)` and `codeShift w₁ ≠ codeShift w₂`,
    `{.comp a w₁, .comp a w₂}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_left_of_lt_min_of_codeShift_ne (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z a) <
           min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hne : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
    Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P :=
  two_invariant_comp_left_of_lt_min z z' a w₁ w₂ hlt
    (Or.inr (Or.inr (pairSep_of_codeShift_ne z hne))) P

/-- **Zero-`PairSep` Shielded Unequal-Shift Invariance (Substituted Base)**:
    for any base code `w` and any `a, c₁, c₂ : Code` with `codeShift c₁ ≠ codeShift c₂`
    and `crit a < min (crit (substCode w c₁)) (crit (substCode w c₂))`,
    `{.comp a (substCode w c₁), .comp a (substCode w c₂)}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_left_of_lt_min_of_codeShift_ne_base (z : Self ho) (z' : Self ho')
    (a w c₁ c₂ : Code)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z a) <
           min ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₁)))
               ((Alg).crit (RealizeQiSource.eval Cmp z (substCode w c₂))))
    (hne : codeShift c₁ ≠ codeShift c₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a (substCode w c₁), .comp a (substCode w c₂)} : Set Code) P ↔
    Observes Cmp' z' ({.comp a (substCode w c₁), .comp a (substCode w c₂)} : Set Code) P :=
  two_invariant_comp_left_of_lt_min z z' a (substCode w c₁) (substCode w c₂) hlt
    (Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w hne))) P

/-- **Zero-`PairSep` Unshielded Cancellation (Unequal-Crit)**:
    whenever `min (crit w₁) (crit w₂) ≤ crit a` and `crit w₁ ≠ crit w₂`,
    `Fin 2` invariance on `{.comp a w₁, .comp a w₂}` is equivalent to `Fin 2` invariance on `{w₁, w₂}`. -/
theorem two_invariant_comp_left_cancel_iff_of_min_le_of_crit_ne (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hle : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
           (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
           (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) :=
  two_invariant_comp_left_cancel_iff_of_min_le z z' a w₁ w₂ hle (Or.inl hne)

/-- **Zero-`PairSep` Unshielded Cancellation (Unequal-Shift)**:
    whenever `min (crit w₁) (crit w₂) ≤ crit a` and `codeShift w₁ ≠ codeShift w₂`,
    `Fin 2` invariance on `{.comp a w₁, .comp a w₂}` is equivalent to `Fin 2` invariance on `{w₁, w₂}`. -/
theorem two_invariant_comp_left_cancel_iff_of_min_le_of_codeShift_ne (z : Self ho) (z' : Self ho')
    (a w₁ w₂ : Code)
    (hle : min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤
           (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hne : codeShift w₁ ≠ codeShift w₂) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) :=
  two_invariant_comp_left_cancel_iff_of_min_le z z' a w₁ w₂ hle
    (Or.inr (Or.inr (pairSep_of_codeShift_ne z hne)))

/-- **Unconditional `{w ∘ (w · u), w ∘ (w · v)}` Family**:
    for all codes `w, u, v : Code` with `crit w ≤ crit u`, `crit w ≤ crit v`, and
    `PairSep z (.app w u) (.app w v)` (automatic whenever `crit u ≠ crit v` or `codeShift u ≠ codeShift v`),
    `{.comp w (.app w u), .comp w (.app w v)}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_left_app_self (z : Self ho) (z' : Self ho')
    (w u v : Code)
    (hu : (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
          (Alg).crit (RealizeQiSource.eval Cmp z u))
    (hv : (Alg).crit (RealizeQiSource.eval Cmp z w) ≤
          (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hsep : PairSep z (.app w u) (.app w v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w (.app w u), .comp w (.app w v)} : Set Code) P ↔
    Observes Cmp' z' ({.comp w (.app w u), .comp w (.app w v)} : Set Code) P := by
  have hlt1 : (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w u)) := by
    change (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z u))
    rw [(Alg).crit_app]
    exact lt_of_le_of_lt hu (GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ hu)
  have hlt2 : (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w v)) := by
    change (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z v))
    rw [(Alg).crit_app]
    exact lt_of_le_of_lt hv (GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ hv)
  exact two_invariant_comp_left_of_lt_min z z' w (.app w u) (.app w v)
    (lt_min hlt1 hlt2) hsep P

end ConcreteFamilies

#print axioms coinc_comp_left_of_lt
#print axioms coinc_comp_left_iff_of_min_le
#print axioms coinc_comp_left_iff
#print axioms coinc_compList_left_iff
#print axioms coinc_comp_left_strict_not_cancel
#print axioms comp_left_injective
#print axioms pairSep_iff_eq_or_exists_gamma_ne
#print axioms pairSep_comp_left_iff
#print axioms pairSep_compPrefixList_iff
#print axioms pairSep_mover_invariant
#print axioms two_invariant_comp_left_cancel_iff_of_min_le
#print axioms two_invariant_comp_left_of_lt_min
#print axioms two_invariant_compPrefixList_cancel_iff_of_forall_min_le
#print axioms two_invariant_compPrefixList_of_exists_lt_min
#print axioms two_invariant_comp_left_of_lt_min_of_crit_ne
#print axioms two_invariant_comp_left_of_lt_min_of_codeShift_ne
#print axioms two_invariant_comp_left_of_lt_min_of_codeShift_ne_base
#print axioms two_invariant_comp_left_cancel_iff_of_min_le_of_crit_ne
#print axioms two_invariant_comp_left_cancel_iff_of_min_le_of_codeShift_ne
#print axioms two_invariant_comp_left_app_self

end LogicUnity.CrossRepo.GeminiRecoverLeftCompDichotomy
