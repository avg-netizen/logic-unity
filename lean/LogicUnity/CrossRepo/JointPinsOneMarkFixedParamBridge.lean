import LogicUnity.CrossRepo.JointPinsOneMark
import LogicUnity.CrossRepo.JointPinsSignedSlide
import LogicUnity.CrossRepo.JointPinsLeastFailParamAnatomy
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): `FixedParam` → `OneMark` Bridge, `leastFailParam` Localization & Dichotomy, `Motion` Lift Threshold, and `Slide`/`CovBy` Exclusion

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All theorems in Parts 1, 2 (except the `Supply Ω` corollary), and 3 are unconditional in ZFC
(arbitrary `OmegaRegular Ω`, no normal measure or large-cardinal hypothesis).

## Main Results

1. **`FixedParam` → `OneMark` and `leastFailParam` localization (Part 1, ZFC):**
   - `oneMark_of_E1_core`: for any `q < S`, `E 1 (cons q S) (cons q C) → OneMark S q`.
   - `oneMark_of_fixedParam`: for any `q < S`, `FixedParam S q → OneMark S q`.
   - `oneMark_bot`: `OneMark S o` holds unconditionally.
   - `oneMark_of_lt_leastFailParam` & `leastFailParam_le_of_not_oneMark`: when `S < C`, every
     `q < p*` satisfies `OneMark S q`, and every `q < S` with `¬ OneMark S q` satisfies `p* ≤ q`.
   - `no_mark_leastTop_in_gap`: sharpens `JointPinsRoom.no_mark_iff` with the core upper bound
     `t < C`, giving `¬ OneMark S q ↔ ∃ k D j t, LeastTopParam (nameAt hq D j) t ∧ S ≤ t ∧ t < C`.

2. **Exact `OneMark` vs `FixedParam` dichotomy at `p*` and `Motion` lift thresholds (Part 2):**
   - `oneMark_leastFailParam_dichotomy` (ZFC): when `S < C`, either
     (a) `¬ OneMark S p*` (witnessed by a single one-parameter positive demand `nameAt` at `p*`
         whose `LeastTopParam` `t` lies in `[S, C)`), or
     (b) `OneMark S p*` (`Send o S C p* p*`) holds while `¬ E 1 (cons p* S) (cons p* C)`, in which
         case there is a finite `A ⊂ C` such that every `Response 2 (triple o p* S) (triple o p* C)`
         on `A` must move some `x ∈ A` with `o < x < p*` (`f x ≠ x`).
   - `not_oneMark_leastFailParam_of_covBy_bot` (ZFC): if `o ⋖ p*`, Branch (b) is impossible, so
     `¬ OneMark S p*` holds automatically.
   - `motion_lifts_of_lt_leastFailParam` & `motion_disappears_ge_leastFailParam` (ZFC):
     any `Motion o S p q` with `q < p*` lifts to `Motion o a p q` for every `a ≥ S` (including
     `Motion o C p q`); contrapositively, any stage-1 motion disappearing at some `a ≥ S` has
     `p* ≤ q ∧ ¬ OneMark S q`.
   - `gap_core_motion_or_ge_leastFailParam` (conditional on `u : Supply Ω`): when `S < C`, either
     there is a core-level motion `Motion o C p q` with `q < p*`, or a stage-1 motion `Motion o S p q`
     with `p* ≤ q`.

3. **`Slide` ↔ `CovBy` exclusion and `Slide.recurrent` (Part 3, ZFC):**
   - `Slide.not_covBy`: if `Slide a p d` and `∃ b, b < a`, then `d` is not a successor (`¬ ∃ t, t ⋖ d`).
   - `Slide.recurrent`: if `Slide a p p`, `∃ b, b < a`, and `∃ t, t < p`, then `Recurrent p`.
   - `first_slide_of_covBy`: when `S < C` and `q ⋖ p*`, `LowerPinBelow S p*` is forced, and the
     least trap `d` satisfies `p* < d ≤ S`, `Slide S p* d`, `¬ Slide S p* p*`, and `¬ ∃ t, t ⋖ d`.
   - `leastFailParam_recurrent_of_not_lowerPin`: when `S < C` and `¬ LowerPinBelow S p*`,
     `Recurrent p*` holds.

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`, Part 4):**
   Verifies `endpoint` and `intervalCheck` at pure-`R₁` limit vs. successor landmarks below `ε₀`.

**Honest scope note:** This module does **not** settle `S_E = C_E`. Notice also that `FixedParam S q → OneMark S q`
is one-way in general because `OneMark S q` (`Send o S C q q`) only pins `o` and `q` without fixing `(o, q)`;
`oneMark_leastFailParam_dichotomy` isolates the exact gap between them at `p*`.
-/

namespace LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open SubtleOmega

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: `FixedParam` → `OneMark` and `leastFailParam` Localization (ZFC) -/

section FixedParamToOneMark

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Any `q < S` with `E 1 (cons q S) (cons q C)` satisfies `OneMark S q` (unconditional ZFC,
including `q = o`). -/
theorem oneMark_of_E1_core {q : Ω} (hq : q < S)
    (hE : E 1 (cons q (fun _ => S)) (cons q (fun _ => C))) :
    OneMark S q := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hqC : q < C := hq.trans_le (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
  intro k D j hholds
  obtain ⟨w, hDw, hwj, hwC⟩ := core_oneMark (coreLimit_isCore hreg) hqC k D j hholds
  let A : Finset Ω := Finset.univ.image w
  have hmem : ∀ i : Fin (k + 1), w i ∈ A := fun i => Finset.mem_image_of_mem w (Finset.mem_univ i)
  have hlow : ∀ x ∈ A, x < C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hDw.1.monotone (Fin.le_last i)).trans_lt hwC
  obtain ⟨f, hr⟩ := hE.respond A hlow
  have hfq : f q = q := hr.pin 0 (by decide) (hwj ▸ hmem j)
  refine ⟨f ∘ w, hDw.map hmem hr.mono hr.keep, ?_, hr.bound _ (hmem (Fin.last k))⟩
  simp [Function.comp_apply, hwj, hfq]

/-- Unconditional ZFC implication: for every `q < S`, `FixedParam S q → OneMark S q`. -/
theorem oneMark_of_fixedParam {q : Ω} (hq : q < S) (hfix : FixedParam S q) :
    OneMark S q :=
  oneMark_of_E1_core hreg hq (hfix C (iterCore_le_core hreg (coreLimit_isCore hreg) 1))

/-- The bottom element `o = botElem hreg` unconditionally satisfies `OneMark S o`. -/
theorem oneMark_bot : OneMark S o :=
  oneMark_of_E1_core hreg (botElem_lt_stageOne hreg) (stageOne_E1_coreLimit_bot hreg)

/-- In a gap `S < C`, every point strictly below `leastFailParam hreg hgap` satisfies `OneMark S q`. -/
theorem oneMark_of_lt_leastFailParam (hgap : S < C) {q : Ω}
    (hq : q < leastFailParam hreg hgap) :
    OneMark S q :=
  oneMark_of_fixedParam hreg (hq.trans (leastFailParam_lt_stageOne hreg hgap))
    (fixedParam_of_lt_leastFailParam hreg hgap hq)

/-- Contrapositive: in a gap `S < C`, every point `q < S` where `OneMark S` fails must lie
at or above `leastFailParam hreg hgap`. -/
theorem leastFailParam_le_of_not_oneMark (hgap : S < C) {q : Ω}
    (hnot : ¬ OneMark S q) :
    leastFailParam hreg hgap ≤ q := by
  by_contra hlt
  exact hnot (oneMark_of_lt_leastFailParam hreg hgap (not_le.mp hlt))

/-- Sharpens `JointPinsRoom.no_mark_iff` at stage one with the core upper bound `t < C`:
`¬ OneMark S q` iff some one-parameter positive demand `nameAt hq D j` has its `LeastTopParam`
strictly inside `[S, C)`. -/
theorem no_mark_leastTop_in_gap {q : Ω} (hq : q < S) :
    ¬ OneMark S q ↔
      ∃ (k : ℕ) (D : PosDemand (k + 1)) (j : Fin (k + 1)) (t : Ω),
        LeastTopParam (nameAt hq D j) t ∧ S ≤ t ∧ t < C := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro hnot
    obtain ⟨k, D, j, t, ht, hSt⟩ := (no_mark_iff hq).mp hnot
    obtain ⟨w, hDw, _⟩ := ht.1
    obtain ⟨hreal, hwj⟩ := (realizes_nameAt hq w).mp hDw
    have hqC : q < C := hq.trans_le (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
    obtain ⟨w', hreal', hw'j, hw'C⟩ := core_oneMark (coreLimit_isCore hreg) hqC k D j ⟨w, hreal, hwj⟩
    have ht_le : t ≤ w' (Fin.last k) := ht.2 w' ((realizes_nameAt hq w').mpr ⟨hreal', hw'j⟩)
    exact ⟨k, D, j, t, ht, hSt, ht_le.trans_lt hw'C⟩
  · rintro ⟨k, D, j, t, ht, hSt, _⟩
    exact (no_mark_iff hq).mpr ⟨k, D, j, t, ht, hSt⟩

end FixedParamToOneMark

/-! ## Part 2: Exact `OneMark` vs `FixedParam` Dichotomy at `p*` & `Motion` Lift Thresholds -/

section DichotomyAndMotionThresholds

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- **Exact dichotomy at `p* := leastFailParam hreg hgap` (ZFC):**
Either
- **(Branch 1, `¬ OneMark S p*`):** a single one-parameter positive demand `nameAt` at `p*` has
  its `LeastTopParam` `t` strictly inside `[S, C)`, OR
- **(Branch 2, `OneMark S p*`):** `Send o S C p* p*` holds (`E 2 (triple o p* S) (triple o p* C)`),
  AND there is a finite `A ⊂ C` such that EVERY `Response 2 (triple o p* S) (triple o p* C) E E A f`
  must move some `x ∈ A` with `o < x < p*` (`f x ≠ x`). -/
theorem oneMark_leastFailParam_dichotomy (hgap : S < C) :
    let p := leastFailParam hreg hgap
    (∃ (k : ℕ) (D : PosDemand (k + 1)) (j : Fin (k + 1)) (t : Ω),
      LeastTopParam (nameAt (leastFailParam_lt_stageOne hreg hgap) D j) t ∧ S ≤ t ∧ t < C) ∨
    (OneMark S p ∧ Send o S C p p ∧
      ∃ A : Finset Ω, (∀ x ∈ A, x < C) ∧
        ∀ f : Ω → Ω, Response 2 (triple o p S) (triple o p C) E E A f →
          ∃ x ∈ A, o < x ∧ x < p ∧ f x ≠ x) := by
  classical
  intro p
  have hpS : p < S := leastFailParam_lt_stageOne hreg hgap
  have hop : o < p := botElem_lt_leastFailParam hreg hgap
  by_cases hmark : OneMark S p
  · right
    have hsend : Send o S C p p := (oneMark_iff hreg hop hpS).mp hmark
    have hnotE1 : ¬ E 1 (cons p (fun _ => S)) (cons p (fun _ => C)) :=
      leastFailParam_not_E1 hreg hgap
    have hsh1 : Shape 1 (cons p (fun _ => S)) (cons p (fun _ => C)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hj
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        simpa [cons] using hpS
      · intro i j hij hj
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        simpa [cons] using hpS.trans hgap
      · intro i hi
        interval_cases i
        · simp [cons]
        · simpa [cons] using hgap.le
    have hnoresp : ∃ A : Finset Ω, (∀ x ∈ A, x < C) ∧
        ∀ f : Ω → Ω, ¬ Response 1 (cons p (fun _ => S)) (cons p (fun _ => C)) E E A f := by
      have h' := mt unfold_E.mpr hnotE1
      rw [not_and] at h'
      have h'' := h' hsh1
      push Not at h''
      exact h''
    obtain ⟨A, hAC, hnoA⟩ := hnoresp
    let B : Finset Ω := insert o (insert p A)
    have hBC : ∀ x ∈ B, x < C := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact (hop.trans hpS).trans hgap
      · exact hpS.trans hgap
      · exact hAC x hx
    refine ⟨hmark, hsend, B, hBC, fun f hf => ?_⟩
    by_contra hfix
    push Not at hfix
    have hsub : A ⊆ B := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hresp1 : Response 1 (cons p (fun _ => S)) (cons p (fun _ => C)) E E A f := by
      refine ⟨fun x hx y hy hxy => hf.mono x (hsub hx) y (hsub hy) hxy,
        ?_, ?_, fun x hx => hf.bound x (hsub hx),
        fun n x y hE hmem => hf.keep n x y hE (fun i hi => ⟨hsub (hmem i hi).1, hsub (hmem i hi).2⟩)⟩
      · intro x hx hxp
        rcases (botElem_le hreg x).eq_or_lt with heq | hox
        · rw [← heq]
          exact hf.pin 0 (by decide) (Finset.mem_insert_self o _)
        · exact hfix x (hsub hx) hox hxp
      · intro i hi hmem
        interval_cases i
        · exact hf.pin 1 (by decide) (hsub hmem)
        · exact (lt_irrefl C (hAC _ hmem)).elim
    exact hnoA f hresp1
  · left
    exact (no_mark_leastTop_in_gap hreg hpS).mp hmark

/-- If `p*` immediately covers the bottom element (`o ⋖ p*`), Branch 2 of
`oneMark_leastFailParam_dichotomy` is vacuous, so `¬ OneMark S p*` holds automatically. -/
theorem not_oneMark_leastFailParam_of_covBy_bot (hgap : S < C)
    (hcov : o ⋖ leastFailParam hreg hgap) :
    ¬ OneMark S (leastFailParam hreg hgap) := by
  rcases oneMark_leastFailParam_dichotomy hreg hgap with h1 | ⟨_, hsend, A, hAC, hmov⟩
  · exact (no_mark_leastTop_in_gap hreg (leastFailParam_lt_stageOne hreg hgap)).mpr h1
  · obtain ⟨f, hf⟩ := hsend.respond A hAC
    obtain ⟨x, _, hox, hxp, _⟩ := hmov f hf
    exact (hcov.2 hox hxp).elim

/-- Any stage-1 motion `Motion o S p q` with `q < leastFailParam hreg hgap` lifts to every
roof `a ≥ S` (including the core limit `C`), with `Transfer S p q` and `Send o S a p q`. -/
theorem motion_lifts_of_lt_leastFailParam (hgap : S < C) {p q a : Ω}
    (hmot : Motion o S p q) (hq : q < leastFailParam hreg hgap) (hSa : S ≤ a) :
    Transfer S p q ∧ Send o S a p q ∧ Motion o a p q := by
  have hmark : OneMark S q := oneMark_of_lt_leastFailParam hreg hgap hq
  exact ⟨hmot.transfer hreg hmark, hmot.send hreg hmark hSa, hmot.higher hreg hmark hSa⟩

/-- Contrapositive: any stage-1 motion `Motion o S p q` that disappears at some `a ≥ S`
must satisfy `leastFailParam hreg hgap ≤ q ∧ ¬ OneMark S q`. -/
theorem motion_disappears_ge_leastFailParam (hgap : S < C) {p q a : Ω}
    (hmot : Motion o S p q) (hSa : S ≤ a) (hdis : ¬ Motion o a p q) :
    leastFailParam hreg hgap ≤ q ∧ ¬ OneMark S q := by
  have hnot : ¬ OneMark S q := fun hmark => hdis (hmot.higher hreg hmark hSa)
  exact ⟨leastFailParam_le_of_not_oneMark hreg hgap hnot, hnot⟩

/-- Under `Supply Ω`, a strict gap `S < C` yields either a core-level motion `Motion o C p q`
strictly below `p*`, or a stage-1 motion `Motion o S p q` with `p* ≤ q`. -/
theorem gap_core_motion_or_ge_leastFailParam (u : Supply Ω) (hgap : S < C) :
    (∃ p q, Motion o C p q ∧ q < leastFailParam hreg hgap) ∨
    (∃ p q, Motion o S p q ∧ leastFailParam hreg hgap ≤ q) := by
  obtain ⟨p, q, hmot⟩ := gap_motion hreg u hgap
  rcases lt_or_ge q (leastFailParam hreg hgap) with hlt | hge
  · have hC := (motion_lifts_of_lt_leastFailParam hreg hgap hmot hlt hgap.le).2.2
    exact Or.inl ⟨p, q, hC, hlt⟩
  · exact Or.inr ⟨p, q, hmot, hge⟩

end DichotomyAndMotionThresholds

/-! ## Part 3: `Slide` ↔ `CovBy` Exclusion and `Slide.recurrent` (ZFC) -/

section SlideAndCovBy

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Any `Slide a p d` (with `∃ b, b < a`) forces `d` to be a limit point (`¬ ∃ t, t ⋖ d`). -/
theorem slide_not_covBy {a p d b : Ω} (hs : Slide a p d) (hb : b < a) :
    ¬ ∃ t : Ω, t ⋖ d := by
  rintro ⟨t, hcov⟩
  obtain ⟨f, _, _, _, htfp, hfpd, _⟩ := hs ∅ t hcov.lt b hb
  exact hcov.2 htfp hfpd

/-- Downward self-sliding `Slide a p p` (with `∃ b, b < a` and `∃ t, t < p`) implies
`Recurrent p` (`JointPinsRoofRecurrence.Recurrent`). -/
theorem slide_self_recurrent {a p b t₀ : Ω} (hs : Slide a p p) (hb : b < a) (ht0 : t₀ < p) :
    Recurrent p := by
  classical
  intro F hF
  let G : Finset Ω := insert t₀ F
  have hGne : G.Nonempty := Finset.insert_nonempty t₀ F
  let t : Ω := G.max' hGne
  have ht_lt : t < p := by
    have hmem := G.max'_mem hGne
    rcases Finset.mem_insert.mp hmem with heq | hmemF
    · simpa [t, heq] using ht0
    · exact hF t hmemF
  obtain ⟨f, hpos, _, _, htfp, hfpp, _⟩ := hs (insert p F) t ht_lt b hb
  refine ⟨f p, hfpp, fun x hx => ?_, fun n x y hfits => hfits.map hpos hF⟩
  have hxt : x ≤ t := Finset.le_max' G x (Finset.mem_insert_of_mem hx)
  exact hxt.trans_lt htfp

/-- When `S < C` and `p* := leastFailParam hreg hgap` is a successor (`q ⋖ p*`),
`first_slide` specializes sharply:
- `LowerPinBelow S p*` MUST hold;
- `¬ Slide S p* p*`;
- the least trap `d` satisfies `p* < d ≤ S`, `Slide S p* d`, and `¬ ∃ t, t ⋖ d`. -/
theorem first_slide_of_covBy (hgap : S < C) {q : Ω}
    (hcov : q ⋖ leastFailParam hreg hgap) :
    let p := leastFailParam hreg hgap
    LowerPinBelow S p ∧ ¬ Slide S p p ∧
      ∃ d, IsLeast {z | Trapped S p z} d ∧ p < d ∧ d ≤ S ∧ Slide S p d ∧ ¬ ∃ t : Ω, t ⋖ d := by
  intro p
  have hb : o < S := botElem_lt_stageOne hreg
  have hnot_self : ¬ Slide S p p := fun hs => slide_not_covBy hs hb ⟨q, hcov⟩
  obtain ⟨d, hd_least, hp_le_d, hd_le_S, hs_d, hnot_low⟩ := first_slide hreg hgap
  have hlow : LowerPinBelow S p := by
    by_contra hn
    exact hnot_self (hnot_low hn)
  have hp_lt_d : p < d := by
    rcases hp_le_d.eq_or_lt with rfl | hlt
    · exact (hnot_self hs_d).elim
    · exact hlt
  exact ⟨hlow, hnot_self, d, hd_least, hp_lt_d, hd_le_S, hs_d, slide_not_covBy hs_d hb⟩

/-- When `S < C` and `¬ LowerPinBelow S p*`, `p*` is unconditionally `Recurrent p*`. -/
theorem leastFailParam_recurrent_of_not_lowerPin (hgap : S < C)
    (hnot_low : ¬ LowerPinBelow S (leastFailParam hreg hgap)) :
    Recurrent (leastFailParam hreg hgap) := by
  obtain ⟨_, _, _, _, _, hdown⟩ := first_slide hreg hgap
  exact slide_self_recurrent (hdown hnot_low) (botElem_lt_stageOne hreg)
    (botElem_lt_leastFailParam hreg hgap)

end SlideAndCovBy

/-! ## Part 4: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaTwo : ONote := ONote.oadd oOne 2 oZero
private def oOmegaTwoPlusOne : ONote := ONote.oadd oOne 2 oOne
private def oOmegaTwoPlusTwo : ONote := ONote.oadd oOne 2 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 oZero
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOne
private def oOmegaPowOmegaPlusTwo : ONote := ONote.oadd oOmega 1 oTwo
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
limits (`ω`, `ω·2`, `ω^ω`) reach strictly above themselves, while their immediate successors
(`ω+1`, `ω·2+1`, `ω^ω+1`) are fixed endpoints (`endpoint α = α`). -/
theorem r1calc_limit_vs_succ_endpoints :
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    intervalCheck ⟨oOmegaPlusOne, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaTwo = oOmegaTwoPlusOne ∧
    intervalCheck ⟨oOmegaTwo, by decide⟩ ⟨oOmegaTwoPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaTwo, by decide⟩ ⟨oOmegaTwoPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaTwoPlusOne = oOmegaTwoPlusOne ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall ∧
    endpoint oOmegaPowOmegaPlusOne = oOmegaPowOmegaPlusOne ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaPlusTwo, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge

open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms oneMark_of_E1_core
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms oneMark_of_fixedParam
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms oneMark_bot
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms oneMark_of_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms leastFailParam_le_of_not_oneMark
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms no_mark_leastTop_in_gap
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms oneMark_leastFailParam_dichotomy
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms not_oneMark_leastFailParam_of_covBy_bot
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms motion_lifts_of_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms motion_disappears_ge_leastFailParam
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms gap_core_motion_or_ge_leastFailParam
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms slide_not_covBy
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms slide_self_recurrent
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms first_slide_of_covBy
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms leastFailParam_recurrent_of_not_lowerPin
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge in
#print axioms r1calc_limit_vs_succ_endpoints
