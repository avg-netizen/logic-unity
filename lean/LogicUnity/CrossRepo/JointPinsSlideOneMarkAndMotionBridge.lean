import LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge

/-!
# JOINTPINS (`E`-Side): `Slide`–`OneMark`/`Motion` Cofinal Reflection, Exact Low-Row Transport, Core-to-Stage-1 `Motion` Equivalence at `p*`, and Laminar `reachMaxE` Projection on `Iio S_E`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side: `S_E = C_E`),
directly extending `JointPinsSlideDemandAndPrefixBridge` and `JointPinsOneMarkFixedParamBridge`.
Every theorem in this module is unconditional in ZFC (arbitrary `OmegaRegular Ω`, no normal
measure, `Supply Ω`, or large-cardinal hypothesis).

## Main Results

1. **`Slide`–`Mark`/`Holds`/`OneMark` cofinal reflection and exact low-row transport (Part 1, ZFC):**
   - `slide_mark_of_holds`: `Slide a p d` (with `b < a`) transports any `Holds p D j` (even when
     `¬ Mark a p D j`) to cofinal `Mark a y D j` with `y ∈ (t, d)`.
   - `slide_not_motion_cofinal`: under `Slide a p d` (`o < q < p ≤ d ≤ a`), `¬ Motion o a q p`
     propagates to cofinal `y ∈ (t, d)` with `¬ Motion o a q y`.
   - `slide_exact_low_row_above_stageOne`: under `Slide S p d`, for every width `n ≥ 1` and any
     row `(x, y)` with `Left p n x` (`x 0 < … < x (n - 1) < p`) and `S ≤ x n`, every `t < d` and
     `b < S` admit a `PosCopy S p F f` with `t < f p < d`, `b < f (x n) < S`, `∀ i < n, f (x i) = x i`,
     and exact both-sign equivalence `E n x y ↔ E n (f ∘ x) (f ∘ y)`.
   - `slide_exact_motion_from_lt` & `slide_exact_send_from_lt`: exact both-sign transport of
     `Motion o S q p ↔ Motion o (f S) q (f p)` and `Send o S C q p ↔ Send o (f S) (f C) q (f p)`
     for every `o < q < p`.
   - `not_oneMark_leastFailParam_cofinal_mark`: when `S < C` and `¬ OneMark S p*`, the witnessing
     demand `(k, D, j)` with `Holds p* D j ∧ ¬ Mark S p* D j` nevertheless satisfies `Mark S y D j`
     for cofinal `y < d` (in `(p*, d)` when `p* < d`, and below `p*` when `¬ LowerPinBelow S p*`).

2. **Core-to-Stage-1 `Motion` descent and exact equivalence at and below `p*` (Part 2, ZFC):**
   - `transfer_of_core_motion_lt_leastFailParam`: in a gap `S < C`, for any `o < q < p*`,
     `Motion o C q p*` unconditionally implies `Transfer S q p*`, `Send o S C q p*`, and
     `Motion o S q p*`.
   - `not_core_motion_of_not_stageOne_motion_lt_leastFailParam`: contrapositively, no new
     motion from `q < p*` to `p*` appears at `C` that was absent at `S`.
   - `stageOne_motion_iff_core_motion_of_oneMark_leastFailParam`: under `OneMark S p*`,
     `Motion o S q p* ↔ Motion o C q p*` for every `o < q < p*`.
   - `stageOne_motion_iff_higher_of_lt_leastFailParam`: for all `o < q < r < p*` and `a ≥ S`,
     `Motion o S q r ↔ Motion o a q r` (in particular `↔ Motion o C q r`).

3. **Canonical greatest-reach projection `reachMaxE` on `Iio S_E` (Part 3, ZFC):**
   - `exists_greatest_reach_of_lt_stageOne`, `reachMaxE_isGreatest`, `reachMaxE_lt_stageOne`,
     `reach_iff_mem_Icc_reachMaxE`: every `y < S` has a unique greatest reachable point
     `reachMaxE hreg y < S` which is a relative hard wall above `y`.
   - `reachMaxE_laminar` & `reachMaxE_idempotent`: `[y, reachMaxE hreg y]` forms a laminar family
     on `Iio S` and `reachMaxE hreg (reachMaxE hreg y) = reachMaxE hreg y`.
   - `reachMaxE_le_leastTopParam` & `reachMaxE_eq_self_of_leastTopParam_self`: any
     `ParamDemand y (k + 1)` with `LeastTopParam q t` (`y ≤ t < S`) bounds `reachMaxE hreg y ≤ t`.
   - `not_slide_self_of_reachMaxE_eq_self`: `reachMaxE hreg y = y` (with `y < S`, `t₀ < y`)
     rules out `Slide S y y`.
   - `reachMaxE_lt_leastFailParam_or_ge_trap`: for every `q < p*`, `reachMaxE hreg q` never lands
     in the half-open trap interval `[p*, d)` (`reachMaxE hreg q < p* ∨ d ≤ reachMaxE hreg q`).

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`, Part 4).**

**Honest scope note:** This module does **not** settle `S_E = C_E` or `RelCut S_E`. Results
involving `p* := leastFailParam hreg hgap` are conditional on `S_E < C_E` and further constrain
any hypothetical stage-1 gap in ZFC.
-/

namespace LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsStageTwoTest
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsLeastFailParamAnatomy
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge
open LogicUnity.CrossRepo.JointPinsRoom
open SubtleOmega

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: `Slide`–`Mark`/`Holds`/`OneMark` Cofinal Reflection & Exact Low-Row Transport -/

section SlideOneMarkTransport

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- `Slide a p d` (with `b < a`) transports ANY `Holds p D j` (even if `¬ Mark a p D j`) to
cofinal `Mark a y D j` with `y ∈ (t, d)`. -/
theorem slide_mark_of_holds {a p d b : Ω} (hs : Slide a p d) (hb : b < a)
    {k : ℕ} {D : PosDemand (k + 1)} {j : Fin (k + 1)} (hh : Holds p D j) :
    ∀ t < d, ∃ y, t < y ∧ y < d ∧ Mark a y D j := by
  classical
  intro t ht
  obtain ⟨w, hwD, hwj⟩ := hh
  let F : Finset Ω := Finset.univ.image w
  have hmem : ∀ i : Fin (k + 1), w i ∈ F := fun i =>
    Finset.mem_image_of_mem w (Finset.mem_univ i)
  obtain ⟨f, hpos, _, _, htfp, hfpd, _⟩ := hs F t ht b hb
  refine ⟨f p, htfp, hfpd, f ∘ w, hwD.map hmem hpos.mono hpos.keep, ?_,
    hpos.bound _ (hmem (Fin.last k))⟩
  simp [Function.comp_apply, hwj]

/-- Under `Slide a p d` (`o < q < p < a`, `p ≤ d ≤ a`), failure of `Motion o a q p` propagates
cofinally below `d`: for every `t < d`, there is `y ∈ (t, d)` with `q < y` and `¬ Motion o a q y`. -/
theorem slide_not_motion_cofinal {a p d q : Ω} (hs : Slide a p d)
    (hoq : o < q) (hqp : q < p) (hpa : p < a) (hpd : p ≤ d) (hda : d ≤ a)
    (hnm : ¬ Motion o a q p) :
    ∀ t < d, ∃ y, t < y ∧ q < y ∧ y < d ∧ ¬ Motion o a q y := by
  classical
  obtain ⟨k, D, j, hMp, hnotMq⟩ := (separation_iff hreg hoq hqp hpa).mp hnm
  intro t ht
  have hmax : max t q < d := max_lt ht (hqp.trans_le hpd)
  obtain ⟨y, hmaxy, hyd, hMy⟩ :=
    slide_mark_of_holds hs ((hoq.trans hqp).trans hpa) hMp.holds (max t q) hmax
  have hty : t < y := (le_max_left t q).trans_lt hmaxy
  have hqy : q < y := (le_max_right t q).trans_lt hmaxy
  have hya : y < a := hyd.trans_le hda
  refine ⟨y, hty, hqy, hyd, ?_⟩
  exact (separation_iff hreg hoq hqy hya).mpr ⟨k, D, j, hMy, hnotMq⟩

/-- **Exact both-sign transport of `< p`-supported rows with roof `≥ S` under `Slide S p d`:**
For any width `n ≥ 1`, any `x, y : ℕ → Ω` with `x 0 < … < x (n - 1) < p` (`Left p n x`) and
`S ≤ x n`, and any `t < d` and `b < S`, there exists `f` with `PosCopy S p F f`, `t < f p < d`,
`b < f (x n) < S`, `∀ i < n, f (x i) = x i`, and `E n x y ↔ E n (f ∘ x) (f ∘ y)`. -/
theorem slide_exact_low_row_above_stageOne {p d : Ω} (hs : Slide S p d)
    {n : ℕ} {x y : ℕ → Ω} (hleft : Left p n x) (hxn : S ≤ x n)
    {t b : Ω} (ht : t < d) (hb : b < S) :
    ∃ f : Ω → Ω,
      t < f p ∧ f p < d ∧
      b < f (x n) ∧ f (x n) < S ∧
      (∀ i < n, f (x i) = x i) ∧
      (E n x y ↔ E n (f ∘ x) (f ∘ y)) := by
  classical
  let I := Finset.range (n + 1)
  let F : Finset Ω := insert p (I.image x ∪ I.image y)
  have hmem : On F n x y := by
    intro i hi
    have hi' : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi')),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem y hi'))⟩
  obtain ⟨f, hpos, hexact, hraised, htfp, hfpd, _⟩ := hs F t ht b hb
  refine ⟨f, htfp, hfpd, hraised _ (hmem n le_rfl).1 hxn, hpos.bound _ (hmem n le_rfl).1,
    fun i hi => hpos.fix _ (hmem i hi.le).1 (hleft.2 i hi),
    hexact.low hpos hmem hleft (Or.inr hxn)⟩

/-- **Exact both-sign transport of `Motion o S q p` under `Slide S p d`:**
For any `o < q < p` and `t < d`, `b < S`, there exists `f` with `t < f p < d`, `b < f S < S`,
and `Motion o S q p ↔ Motion o (f S) q (f p)`. -/
theorem slide_exact_motion_from_lt {p d q : Ω} (hs : Slide S p d)
    (hoq : o < q) (hqp : q < p)
    {t b : Ω} (ht : t < d) (hb : b < S) :
    ∃ f : Ω → Ω,
      t < f p ∧ f p < d ∧
      b < f S ∧ f S < S ∧
      (Motion o S q p ↔ Motion o (f S) q (f p)) := by
  classical
  let F : Finset Ω := {o, q, p, S}
  have hoF : o ∈ F := by simp [F]
  have hqF : q ∈ F := by simp [F]
  have hpF : p ∈ F := by simp [F]
  have hSF : S ∈ F := by simp [F]
  have hon : On F 2 (triple o q S) (triple o p S) := by
    intro i hi
    interval_cases i <;> simp [triple, cons, hoF, hqF, hpF, hSF]
  have hleft : Left p 2 (triple o q S) := by
    refine ⟨(hoq.trans hqp).le, fun i hi => ?_⟩
    interval_cases i <;> simp [triple, cons, hoq.trans hqp, hqp]
  obtain ⟨f, hpos, hexact, hraised, htfp, hfpd, _⟩ := hs F t ht b hb
  have hfo : f o = o := hpos.fix o hoF (hoq.trans hqp)
  have hfq : f q = q := hpos.fix q hqF hqp
  have hqfp : q < f p := hfq ▸ hpos.mono q hqF p hpF hqp
  have hiff : E 2 (triple o q S) (triple o p S) ↔
      E 2 (f ∘ triple o q S) (f ∘ triple o p S) :=
    hexact.low hpos hon hleft (Or.inr (by simp [triple, cons]))
  have hcongr : E 2 (f ∘ triple o q S) (f ∘ triple o p S) ↔
      E 2 (triple o q (f S)) (triple o (f p) (f S)) := by
    constructor <;> intro hE <;> refine hE.congr ?_ ?_ <;> intro i hi <;>
      interval_cases i <;> simp [Function.comp_apply, triple, cons, hfo, hfq]
  refine ⟨f, htfp, hfpd, hraised S hSF le_rfl, hpos.bound S hSF, ?_⟩
  constructor
  · intro hm
    exact ⟨hqfp, hcongr.mp (hiff.mp hm.2)⟩
  · intro hm
    exact ⟨hqp, hiff.mpr (hcongr.mpr hm.2)⟩

/-- **Exact both-sign transport of `Send o S C q p` under `Slide S p d`:**
For any `o < q < p` and `t < d`, `b < S`, there exists `f` with `t < f p < d`, `b < f S < S`,
`b < f C < S`, and `Send o S C q p ↔ Send o (f S) (f C) q (f p)`. -/
theorem slide_exact_send_from_lt {p d q : Ω} (hs : Slide S p d)
    (hoq : o < q) (hqp : q < p)
    {t b : Ω} (ht : t < d) (hb : b < S) :
    ∃ f : Ω → Ω,
      t < f p ∧ f p < d ∧
      b < f S ∧ f S < S ∧
      b < f C ∧ f C < S ∧
      (Send o S C q p ↔ Send o (f S) (f C) q (f p)) := by
  classical
  let F : Finset Ω := {o, q, p, S, C}
  have hoF : o ∈ F := by simp [F]
  have hqF : q ∈ F := by simp [F]
  have hpF : p ∈ F := by simp [F]
  have hSF : S ∈ F := by simp [F]
  have hCF : C ∈ F := by simp [F]
  have hon : On F 2 (triple o q S) (triple o p C) := by
    intro i hi
    interval_cases i <;> simp [triple, cons, hoF, hqF, hpF, hSF, hCF]
  have hleft : Left p 2 (triple o q S) := by
    refine ⟨(hoq.trans hqp).le, fun i hi => ?_⟩
    interval_cases i <;> simp [triple, cons, hoq.trans hqp, hqp]
  obtain ⟨f, hpos, hexact, hraised, htfp, hfpd, _⟩ := hs F t ht b hb
  have hfo : f o = o := hpos.fix o hoF (hoq.trans hqp)
  have hfq : f q = q := hpos.fix q hqF hqp
  have hSC : S ≤ C := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  have hiff : E 2 (triple o q S) (triple o p C) ↔
      E 2 (f ∘ triple o q S) (f ∘ triple o p C) :=
    hexact.low hpos hon hleft (Or.inr (by simp [triple, cons]))
  have hcongr : E 2 (f ∘ triple o q S) (f ∘ triple o p C) ↔
      E 2 (triple o q (f S)) (triple o (f p) (f C)) := by
    constructor <;> intro hE <;> refine hE.congr ?_ ?_ <;> intro i hi <;>
      interval_cases i <;> simp [Function.comp_apply, triple, cons, hfo, hfq]
  refine ⟨f, htfp, hfpd, hraised S hSF le_rfl, hpos.bound S hSF,
    hraised C hCF hSC, hpos.bound C hCF, hiff.trans hcongr⟩

/-- **Cofinal `Mark` reflection of a `OneMark` failure at `p*` (ZFC):**
When `S < C` and `¬ OneMark S p*`, the witnessing one-parameter demand `(k, D, j)` with
`Holds p* D j ∧ ¬ Mark S p* D j` nevertheless satisfies `Mark S y D j` for cofinal `y < d`
(where `d` is the least trap of `p*`), AND when `¬ LowerPinBelow S p*`, ALSO for cofinal `y < p*`. -/
theorem not_oneMark_leastFailParam_cofinal_mark (hgap : S < C)
    (hnom : ¬ OneMark S (leastFailParam hreg hgap)) :
    let p := leastFailParam hreg hgap
    ∃ (d : Ω) (k : ℕ) (D : PosDemand (k + 1)) (j : Fin (k + 1)),
      IsLeast {z | Trapped S p z} d ∧ p ≤ d ∧ d ≤ S ∧
      Holds p D j ∧ ¬ Mark S p D j ∧
      (∀ t < d, ∃ y, t < y ∧ y < d ∧ Mark S y D j) ∧
      (¬ LowerPinBelow S p → ∀ t < p, ∃ y, t < y ∧ y < p ∧ Mark S y D j) := by
  intro p
  obtain ⟨d, hd, hpd, hdS, hs_d, hs_down⟩ := first_slide hreg hgap
  have hnom' : ¬ ∀ k (D : PosDemand (k + 1)) (j : Fin (k + 1)), Holds p D j → Mark S p D j := hnom
  push Not at hnom'
  obtain ⟨k, D, j, hh, hnotM⟩ := hnom'
  have hb : o < S := botElem_lt_stageOne hreg
  exact ⟨d, k, D, j, hd, hpd, hdS, hh, hnotM,
    slide_mark_of_holds hs_d hb hh,
    fun hnl => slide_mark_of_holds (hs_down hnl) hb hh⟩

end SlideOneMarkTransport

/-! ## Part 2: Core-to-Stage-1 `Motion` Descent and Exact Equivalence at and Below `p*` (ZFC) -/

section CoreToStageOneMotion

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- **Core-to-Stage-1 `Motion` descent (ZFC):**
In a gap `S < C`, if `o < q < p*` and `Motion o C q p*` holds (at the core `C`), then
`Transfer S q p*`, `Send o S C q p*`, and `Motion o S q p*` all hold unconditionally. -/
theorem transfer_of_core_motion_lt_leastFailParam (hgap : S < C)
    {q : Ω} (hoq : o < q) (hqp : q < leastFailParam hreg hgap)
    (hmC : Motion o C q (leastFailParam hreg hgap)) :
    Transfer S q (leastFailParam hreg hgap) ∧
    Send o S C q (leastFailParam hreg hgap) ∧
    Motion o S q (leastFailParam hreg hgap) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  set p := leastFailParam hreg hgap
  have hpS : p < S := leastFailParam_lt_stageOne hreg hgap
  have hSC : S ≤ C := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  have hpC : p < C := hpS.trans_le hSC
  have hqS : q < S := hqp.trans hpS
  have hOneQ : OneMark S q := oneMark_of_lt_leastFailParam hreg hgap hqp
  have htr : Transfer S q p := by
    intro k D j hh
    have hMCp : Mark C p D j := core_oneMark (coreLimit_isCore hreg) hpC k D j hh
    have hMCq : Mark C q D j := Send.includes hmC.2 k D j hMCp
    exact hOneQ k D j hMCq.holds
  have hsend : Send o S C q p :=
    (send_iff hreg hoq hqp.le hqS hpC hSC).mpr (htr.includes C)
  have hmot : Motion o S q p :=
    (motion_iff hreg hoq hqp hpS).mpr (htr.includes S)
  exact ⟨htr, hsend, hmot⟩

/-- Contrapositively: no new `Motion` from `o < q < p*` to `p*` can appear at `C` that was
absent at `S`. -/
theorem not_core_motion_of_not_stageOne_motion_lt_leastFailParam (hgap : S < C)
    {q : Ω} (hoq : o < q) (hqp : q < leastFailParam hreg hgap)
    (hnm : ¬ Motion o S q (leastFailParam hreg hgap)) :
    ¬ Motion o C q (leastFailParam hreg hgap) :=
  fun hmC => hnm (transfer_of_core_motion_lt_leastFailParam hreg hgap hoq hqp hmC).2.2

/-- **Exact `Motion` equivalence at `p*` under `OneMark S p*` (ZFC):**
In Branch (b) of `oneMark_leastFailParam_dichotomy` (`OneMark S p*`), for every `o < q < p*`,
`Motion o S q p* ↔ Motion o C q p*`. -/
theorem stageOne_motion_iff_core_motion_of_oneMark_leastFailParam (hgap : S < C)
    (hOneP : OneMark S (leastFailParam hreg hgap))
    {q : Ω} (hoq : o < q) (hqp : q < leastFailParam hreg hgap) :
    Motion o S q (leastFailParam hreg hgap) ↔ Motion o C q (leastFailParam hreg hgap) := by
  have hSC : S ≤ C := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  exact ⟨fun hm => hm.higher hreg hOneP hSC,
    fun hmC => (transfer_of_core_motion_lt_leastFailParam hreg hgap hoq hqp hmC).2.2⟩

/-- **Exact `Motion` invariance strictly below `p*` (ZFC):**
For all `o < q < r < p*` and every `a ≥ S`, `Motion o S q r ↔ Motion o a q r`
(in particular `Motion o S q r ↔ Motion o C q r`). -/
theorem stageOne_motion_iff_ge_of_lt_leastFailParam (hgap : S < C)
    {q r a : Ω} (hoq : o < q) (hqr : q < r) (hrp : r < leastFailParam hreg hgap)
    (hSa : S ≤ a) :
    Motion o S q r ↔ Motion o a q r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hOneQ : OneMark S q := oneMark_of_lt_leastFailParam hreg hgap (hqr.trans hrp)
  have hOneR : OneMark S r := oneMark_of_lt_leastFailParam hreg hgap hrp
  have hrS : r < S := hrp.trans (leastFailParam_lt_stageOne hreg hgap)
  constructor
  · exact fun hm => hm.higher hreg hOneR hSa
  · intro hma
    refine (motion_iff hreg hoq hqr hrS).mpr fun k D j hMr => ?_
    have hMar : Mark a r D j := hMr.raise hSa
    have hMaq : Mark a q D j := Send.includes hma.2 k D j hMar
    exact hOneQ k D j hMaq.holds

end CoreToStageOneMotion

/-! ## Part 3: Canonical Greatest-Reach Projection `reachMaxE` on `Iio S_E` (ZFC) -/

section ReachMaxEProjection

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- No point strictly below `S` is a core point. -/
theorem not_core_of_lt_stageOne {y : Ω} (hy : y < S) : ¬ Core y := by
  intro hc
  exact (not_le_of_gt hy) (iterCore_le_core hreg hc 1)

/-- Every `y < S` has a unique greatest reachable point `H` with `y ≤ H < S`, which is a
relative hard wall above `y`. -/
theorem exists_greatest_reach_of_lt_stageOne {y : Ω} (hy : y < S) :
    ∃ H : Ω, y ≤ H ∧ H < S ∧ IsGreatest {z : Ω | Reach y z} H ∧
      (∀ u, y ≤ u → u ≤ H → ∀ c, H < c → ¬ Reach u c) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨H, hG⟩ := (JointPinsCoreHardWalls.not_core_iff_exists_lh y).mp
    (not_core_of_lt_stageOne hreg hy)
  have hreach : Reach y H := hG.1
  have hyH : y ≤ H := JointPinsCoreHardWalls.reach_le hreach
  have hHS : H < S := JointPinsOpusRestart.noCross_stageOne hreg 0 _ _ hreach 0 le_rfl hy
  have hrel : ∀ u, y ≤ u → u ≤ H → ∀ c, H < c → ¬ Reach u c := by
    intro u hyu huH c hHc huc
    exact (not_le_of_gt hHc) (hG.2 (JointPinsCoreHardWalls.reach_trans (hreach.lower hyu huH) huc))
  exact ⟨H, hyH, hHS, hG, hrel⟩

/-- The canonical greatest reachable point `reachMaxE hreg y` for `y < S` (defaulting to `y`
for `y ≥ S`). -/
noncomputable def reachMaxE (y : Ω) : Ω :=
  open Classical in
  if h : y < S then Classical.choose (exists_greatest_reach_of_lt_stageOne hreg h) else y

theorem reachMaxE_spec {y : Ω} (hy : y < S) :
    y ≤ reachMaxE hreg y ∧
    reachMaxE hreg y < S ∧
    IsGreatest {z : Ω | Reach y z} (reachMaxE hreg y) ∧
    (∀ u, y ≤ u → u ≤ reachMaxE hreg y → ∀ c, reachMaxE hreg y < c → ¬ Reach u c) := by
  unfold reachMaxE
  rw [dif_pos hy]
  exact Classical.choose_spec (exists_greatest_reach_of_lt_stageOne hreg hy)

theorem le_reachMaxE {y : Ω} (hy : y < S) : y ≤ reachMaxE hreg y :=
  (reachMaxE_spec hreg hy).1

theorem reachMaxE_lt_stageOne {y : Ω} (hy : y < S) : reachMaxE hreg y < S :=
  (reachMaxE_spec hreg hy).2.1

theorem reachMaxE_isGreatest {y : Ω} (hy : y < S) :
    IsGreatest {z : Ω | Reach y z} (reachMaxE hreg y) :=
  (reachMaxE_spec hreg hy).2.2.1

theorem reachMaxE_relHardWall {y : Ω} (hy : y < S) :
    ∀ u, y ≤ u → u ≤ reachMaxE hreg y → ∀ c, reachMaxE hreg y < c → ¬ Reach u c :=
  (reachMaxE_spec hreg hy).2.2.2

/-- Exact reach characterization on `Iio S`: `Reach y z ↔ y ≤ z ∧ z ≤ reachMaxE hreg y`. -/
theorem reach_iff_mem_Icc_reachMaxE {y z : Ω} (hy : y < S) :
    Reach y z ↔ y ≤ z ∧ z ≤ reachMaxE hreg y := by
  have hG := reachMaxE_isGreatest hreg hy
  have hreach : Reach y (reachMaxE hreg y) := hG.1
  exact ⟨fun h => ⟨JointPinsCoreHardWalls.reach_le h, hG.2 h⟩, fun ⟨hyz, hzH⟩ => hreach.lower hyz hzH⟩

/-- **Laminarity of `reachMaxE` on `Iio S` (ZFC):**
if `y₁ < S` and `y₁ ≤ y₂ ≤ reachMaxE hreg y₁`, then `reachMaxE hreg y₂ ≤ reachMaxE hreg y₁`. -/
theorem reachMaxE_laminar {y₁ y₂ : Ω} (hy₁ : y₁ < S)
    (hle : y₁ ≤ y₂) (hbound : y₂ ≤ reachMaxE hreg y₁) :
    reachMaxE hreg y₂ ≤ reachMaxE hreg y₁ := by
  have hy₂ : y₂ < S := hbound.trans_lt (reachMaxE_lt_stageOne hreg hy₁)
  by_contra hgt
  exact reachMaxE_relHardWall hreg hy₁ y₂ hle hbound (reachMaxE hreg y₂) (not_le.mp hgt)
    (reachMaxE_isGreatest hreg hy₂).1

/-- **Idempotence of `reachMaxE` on `Iio S` (ZFC):**
`reachMaxE hreg (reachMaxE hreg y) = reachMaxE hreg y` for every `y < S`. -/
theorem reachMaxE_idempotent {y : Ω} (hy : y < S) :
    reachMaxE hreg (reachMaxE hreg y) = reachMaxE hreg y :=
  le_antisymm
    (reachMaxE_laminar hreg hy (le_reachMaxE hreg hy) le_rfl)
    (le_reachMaxE hreg (reachMaxE_lt_stageOne hreg hy))

/-- Any `ParamDemand y (k + 1)` with `LeastTopParam q t` (`y ≤ t`) bounds `reachMaxE hreg y ≤ t`. -/
theorem reachMaxE_le_leastTopParam {y t : Ω} (hy : y < S)
    {k : ℕ} {q : JointPinsCoreLocation.ParamDemand y (k + 1)}
    (ht : JointPinsCoreLocation.LeastTopParam q t) (hyt : y ≤ t) :
    reachMaxE hreg y ≤ t := by
  by_contra hgt
  exact leastTopParam_rel_hardWall ht y le_rfl hyt (reachMaxE hreg y) (not_le.mp hgt)
    (reachMaxE_isGreatest hreg hy).1

/-- If `LeastTopParam q y` holds for some `q : ParamDemand y (k + 1)` with `y < S`, then
`reachMaxE hreg y = y`. -/
theorem reachMaxE_eq_self_of_leastTopParam_self {y : Ω} (hy : y < S)
    {k : ℕ} {q : JointPinsCoreLocation.ParamDemand y (k + 1)}
    (ht : JointPinsCoreLocation.LeastTopParam q y) :
    reachMaxE hreg y = y :=
  le_antisymm (reachMaxE_le_leastTopParam hreg hy ht le_rfl) (le_reachMaxE hreg hy)

/-- A fixed point `reachMaxE hreg y = y` (with `y < S` and `t₀ < y`) cannot self-slide
`Slide S y y`. -/
theorem not_slide_self_of_reachMaxE_eq_self {y t₀ : Ω} (hy : y < S) (ht0 : t₀ < y)
    (hfix : reachMaxE hreg y = y) :
    ¬ Slide S y y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro hs
  obtain ⟨y1, hcov⟩ := exists_covBy_of_noMaxOrder y
  have hreach : Reach y y1 := hs.reach (botElem_lt_stageOne hreg) ht0 hcov
  have hle : y1 ≤ reachMaxE hreg y := (reachMaxE_isGreatest hreg hy).2 hreach
  rw [hfix] at hle
  exact (not_le_of_gt hcov.lt) hle

/-- **Trap-interval exclusion for `reachMaxE` below `p*` (ZFC):**
In a gap `S < C`, with `p* := leastFailParam hreg hgap` and `d` its least trap (`p* ≤ d ≤ S`),
for EVERY `q < p*`, `reachMaxE hreg q` never lands in `[p*, d)`:
either `reachMaxE hreg q < p*` or `d ≤ reachMaxE hreg q` (and in the latter case `Reach q d`). -/
theorem reachMaxE_lt_leastFailParam_or_ge_trap (hgap : S < C)
    {d : Ω} (hd : IsLeast {z | Trapped S (leastFailParam hreg hgap) z} d)
    {q : Ω} (hqp : q < leastFailParam hreg hgap) :
    reachMaxE hreg q < leastFailParam hreg hgap ∨
      (d ≤ reachMaxE hreg q ∧ Reach q d) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  set p := leastFailParam hreg hgap
  have hpS : p < S := leastFailParam_lt_stageOne hreg hgap
  have hqS : q < S := hqp.trans hpS
  rcases lt_or_ge (reachMaxE hreg q) p with hlt | hge
  · exact Or.inl hlt
  · right
    have hRqp : Reach q p := (reach_iff_mem_Icc_reachMaxE hreg hqS).mpr ⟨hqp.le, hge⟩
    have hpd : p ≤ d := le_of_trapped
      (fun _ hr => fixedParam_of_lt_leastFailParam hreg hgap hr)
      ⟨o, botElem_lt_leastFailParam hreg hgap⟩ hd.1
    rcases hpd.eq_or_lt with rfl | hpd_lt
    · exact ⟨hge, hRqp⟩
    · obtain ⟨hRqd, hdle⟩ := trap_le_maxReach hpS
        (leastFailParam_not_fixedParam hreg hgap) hd hpd_lt hqp hRqp
        (reachMaxE_isGreatest hreg hqS)
      exact ⟨hdle, hRqd⟩

end ReachMaxEProjection

/-! ## Part 4: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 oZero
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOne
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
verifies idempotence `endpoint (endpoint α) = endpoint α` and laminar nesting
(`y₁ ≤ y₂ ≤ endpoint y₁ → endpoint y₂ ≤ endpoint y₁`) at `0, 1, ω, ω², ω²+1, ω^ω, ω^ω+1`. -/
theorem r1calc_reachMaxE_laminar_and_idempotent :
    endpoint oZero = oZero ∧
    endpoint oOne = oOne ∧
    endpoint oOmega = oOmegaPlusOne ∧
    endpoint (endpoint oOmega) = endpoint oOmega ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint (endpoint oOmegaSq) = endpoint oOmegaSq ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall ∧
    endpoint (endpoint oOmegaPowOmega) = endpoint oOmegaPowOmega ∧
    endpoint oOmegaPowOmegaPlusOne = oOmegaPowOmegaPlusOne ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaWall, by decide⟩ = true := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms slide_mark_of_holds
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms slide_not_motion_cofinal
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms slide_exact_low_row_above_stageOne
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms slide_exact_motion_from_lt
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms slide_exact_send_from_lt
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms not_oneMark_leastFailParam_cofinal_mark
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms transfer_of_core_motion_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms not_core_motion_of_not_stageOne_motion_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms stageOne_motion_iff_core_motion_of_oneMark_leastFailParam
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms stageOne_motion_iff_ge_of_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms not_core_of_lt_stageOne
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms exists_greatest_reach_of_lt_stageOne
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_spec
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms le_reachMaxE
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_lt_stageOne
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_isGreatest
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_relHardWall
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reach_iff_mem_Icc_reachMaxE
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_laminar
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_idempotent
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_le_leastTopParam
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_eq_self_of_leastTopParam_self
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms not_slide_self_of_reachMaxE_eq_self
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms reachMaxE_lt_leastFailParam_or_ge_trap
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge in
#print axioms r1calc_reachMaxE_laminar_and_idempotent
