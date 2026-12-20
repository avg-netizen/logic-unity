import LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

/-!
# JOINTPINS (`E`-Side): `reachMaxE`–`Slide` Component Coupling, Cofinal `¬ Includes`/`¬ Motion` under `¬ OneMark S p*`, and `OneMark S p*` Criterion Above `p*`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side: `S_E = C_E`),
directly extending `JointPinsSlideOneMarkAndMotionBridge`.
Every theorem in this module is unconditional in ZFC (arbitrary `OmegaRegular Ω`, no normal
measure, `Supply Ω`, or large-cardinal hypothesis).

## Main Results

1. **`reachMaxE`–`Slide` component coupling on `Iio S` (Part 1, ZFC):**
   - `reachMaxE_lt_of_not_reach`: if `y < z < S` and `¬ Reach y z`, then `reachMaxE hreg y < z`.
   - `reachMaxE_eq_of_mutual_reach`: if `y₁ ≤ y₂ < S`, `Reach y₁ y₂`, and
     `Reach y₂ (reachMaxE hreg y₁)`, then `reachMaxE hreg y₂ = reachMaxE hreg y₁`.
   - `lowerPinBelow_and_limit_trap_of_reachMaxE_eq_self`: in a gap `S < C`, if `o < p*` and
     `reachMaxE hreg p* = p*`, then `¬ Slide S p* p*`, `LowerPinBelow S p*`, and the least trap `d`
     satisfies `p* < d ≤ S`, `Slide S p* d`, and `¬ ∃ t, t ⋖ d`.
   - `strict_reach_at_leastFailParam_of_not_lowerPin`: in a gap `S < C`, if `¬ LowerPinBelow S p*`,
     then `p* < reachMaxE hreg p* < S` (and `p*⁺ ≤ reachMaxE hreg p*` for the immediate successor `p*⁺`).
   - `slide_reach_cofinal_nontrivial`: if `Slide S p d` (`b < S`, `p ≤ d ≤ S`) and `p < r < d`
     with `Reach p r`, then for every `t < d` there exist `u, v` with `t < u < v < d`, `Reach u v`,
     and `u < reachMaxE hreg u`.
   - `leastFailParam_cofinal_nontrivial_of_reach_lt_trap`: specialization at `p*` and its least trap `d`.

2. **Cofinal `¬ Includes` / `¬ Motion` under `¬ OneMark S p*` and converse criterion (Part 2, ZFC):**
   - `not_oneMark_leastFailParam_cofinal_not_includes`: when `S < C`, `p* < d` (least trap `d`),
     and `¬ OneMark S p*`, for every `t < d` there exists `y` with `max t p* < y < d` and
     `¬ Includes S S p* y` (and when `o < p*`, `¬ Motion o S p* y`).
   - `not_oneMark_leastFailParam_cofinal_not_includes_below`: when `S < C`,
     `¬ LowerPinBelow S p*`, and `¬ OneMark S p*`, for every `t < p*` there exists `y` with
     `t < y < p*` and `¬ Includes S S p* y`.
   - `oneMark_of_motion_eventually_above_leastFailParam`: conversely, if `S < C`, `o < p* < d`,
     and `∃ t < d, ∀ y, max t p* < y → y < d → Motion o S p* y`, then `OneMark S p*` holds, and
     hence `Motion o S q p* ↔ Motion o C q p*` for every `o < q < p*`.

3. **`R1Calculator` `< ε₀` kernel verification (`by decide`, Part 3).**

**Honest scope note:** This module does **not** settle `S_E = C_E` or `RelCut S_E`. Results
involving `p* := leastFailParam hreg hgap` are conditional on `S_E < C_E` and further constrain
any hypothetical stage-1 gap in ZFC.
-/

namespace LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds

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
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge
open LogicUnity.CrossRepo.JointPinsRoom
open SubtleOmega

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: `reachMaxE`–`Slide` Component Coupling on `Iio S` (ZFC) -/

section ReachMaxSlideCoupling

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Contrapositive of `reach_iff_mem_Icc_reachMaxE`: if `y < z` and `¬ Reach y z` (with `y < S`),
then `reachMaxE hreg y < z`. -/
theorem reachMaxE_lt_of_not_reach {y z : Ω} (hy : y < S) (hyz : y < z) (hnr : ¬ Reach y z) :
    reachMaxE hreg y < z := by
  by_contra hge
  exact hnr ((reach_iff_mem_Icc_reachMaxE hreg hy).mpr ⟨hyz.le, not_lt.mp hge⟩)

/-- **Component collapse of `reachMaxE` on `Iio S` (ZFC):**
if `y₁ ≤ y₂`, `y₁ < S`, `Reach y₁ y₂`, and `Reach y₂ (reachMaxE hreg y₁)`, then
`reachMaxE hreg y₂ = reachMaxE hreg y₁`. -/
theorem reachMaxE_eq_of_mutual_reach {y₁ y₂ : Ω} (hy₁ : y₁ < S) (hle : y₁ ≤ y₂)
    (hr₁₂ : Reach y₁ y₂) (hr₂H : Reach y₂ (reachMaxE hreg y₁)) :
    reachMaxE hreg y₂ = reachMaxE hreg y₁ := by
  have hy₂_le : y₂ ≤ reachMaxE hreg y₁ := (reachMaxE_isGreatest hreg hy₁).2 hr₁₂
  have hy₂ : y₂ < S := hy₂_le.trans_lt (reachMaxE_lt_stageOne hreg hy₁)
  exact le_antisymm
    (reachMaxE_laminar hreg hy₁ hle hy₂_le)
    ((reachMaxE_isGreatest hreg hy₂).2 hr₂H)

/-- **Lower-pin and limit-trap forcing at a `reachMaxE`-fixed `p*` (ZFC):**
In a gap `S < C`, if `o < p*` and `reachMaxE hreg p* = p*`, then `¬ Slide S p* p*`,
`LowerPinBelow S p*`, and there exists a least trap `d` with `p* < d ≤ S`, `Slide S p* d`,
and `¬ ∃ t, t ⋖ d`. -/
theorem lowerPinBelow_and_limit_trap_of_reachMaxE_eq_self (hgap : S < C)
    (hop : o < leastFailParam hreg hgap)
    (hfix : reachMaxE hreg (leastFailParam hreg hgap) = leastFailParam hreg hgap) :
    let p := leastFailParam hreg hgap
    ¬ Slide S p p ∧
    LowerPinBelow S p ∧
    ∃ d, IsLeast {z | Trapped S p z} d ∧ p < d ∧ d ≤ S ∧ Slide S p d ∧ ¬ ∃ t, t ⋖ d := by
  intro p
  have hpS : p < S := leastFailParam_lt_stageOne hreg hgap
  have hns : ¬ Slide S p p := not_slide_self_of_reachMaxE_eq_self hreg hpS hop hfix
  obtain ⟨d, hd, hpd, hdS, hs_d, hs_down⟩ := first_slide hreg hgap
  have hlp : LowerPinBelow S p := by
    by_contra hnl
    exact hns (hs_down hnl)
  have hpd_lt : p < d := by
    rcases hpd.eq_or_lt with hEq | hlt
    · rw [← hEq] at hs_d
      exact (hns hs_d).elim
    · exact hlt
  have hlim : ¬ ∃ t, t ⋖ d := by
    rintro ⟨t, hcov⟩
    obtain ⟨_, _, _, _, htfp, hfpd, _⟩ := hs_d {p} t hcov.lt o (botElem_lt_stageOne hreg)
    exact hcov.2 htfp hfpd
  exact ⟨hns, hlp, d, hd, hpd_lt, hdS, hs_d, hlim⟩

/-- **Strict reach separation of `reachMaxE p*` under `¬ LowerPinBelow S p*` (ZFC):**
When `S < C` and `¬ LowerPinBelow S p*`, `p*` has an immediate successor `p*⁺` satisfying
`p* < p*⁺ ≤ reachMaxE hreg p* < S`. -/
theorem strict_reach_at_leastFailParam_of_not_lowerPin (hgap : S < C)
    (hnl : ¬ LowerPinBelow S (leastFailParam hreg hgap)) :
    let p := leastFailParam hreg hgap
    p < reachMaxE hreg p ∧ reachMaxE hreg p < S ∧
    ∃ p1, p ⋖ p1 ∧ p1 ≤ reachMaxE hreg p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p
  have hpS : p < S := leastFailParam_lt_stageOne hreg hgap
  obtain ⟨_, _, _, _, _, hs_down⟩ := first_slide hreg hgap
  have hs_self : Slide S p p := hs_down hnl
  obtain ⟨p1, hcov⟩ := exists_covBy_of_noMaxOrder p
  have hreach : Reach p p1 :=
    hs_self.reach (botElem_lt_stageOne hreg) (botElem_lt_leastFailParam hreg hgap) hcov
  have hle : p1 ≤ reachMaxE hreg p := (reachMaxE_isGreatest hreg hpS).2 hreach
  exact ⟨hcov.lt.trans_le hle, reachMaxE_lt_stageOne hreg hpS, p1, hcov, hle⟩

/-- **Cofinal non-trivial reach components below a sliding endpoint `d` (ZFC):**
If `Slide S p d` (`p ≤ d ≤ S`), `p < r < d`, and `Reach p r`, then for every `t < d` there exist
`u, v` with `t < u < v < d`, `Reach u v`, and `u < reachMaxE hreg u`. -/
theorem slide_reach_cofinal_nontrivial {p d r : Ω} (hs : Slide S p d)
    (hdS : d ≤ S) (hpr : p < r) (hrd : r < d) (hreach : Reach p r) :
    ∀ t < d, ∃ u v, t < u ∧ u < v ∧ v < d ∧ Reach u v ∧ u < reachMaxE hreg u := by
  classical
  intro t ht
  let F : Finset Ω := {p, r}
  have hpF : p ∈ F := by simp [F]
  have hrF : r ∈ F := by simp [F]
  obtain ⟨f, hpos, _, _, htfp, _, hband⟩ := hs F t ht o (botElem_lt_stageOne hreg)
  have hfp_lt_fr : f p < f r := hpos.mono p hpF r hrF hpr
  have hfr_band : t < f r ∧ f r < d := hband r hrF hpr.le hrd
  have hfr_S : f r < S := hfr_band.2.trans_le hdS
  have hfp_S : f p < S := hfp_lt_fr.trans hfr_S
  have hRf : Reach (f p) (f r) := by
    have hE : E 0 (fun _ => p) (fun _ => r) := hreach
    have hmap := hpos.keep 0 (fun _ => p) (fun _ => r) hE (fun _ _ => ⟨hpF, hrF⟩)
    exact hmap
  have hlt_max : f p < reachMaxE hreg (f p) :=
    hfp_lt_fr.trans_le ((reachMaxE_isGreatest hreg hfp_S).2 hRf)
  exact ⟨f p, f r, htfp, hfp_lt_fr, hfr_band.2, hRf, hlt_max⟩

/-- Specialization of `slide_reach_cofinal_nontrivial` at `p* := leastFailParam hreg hgap` and
its least trap `d`. -/
theorem leastFailParam_cofinal_nontrivial_of_reach_lt_trap (hgap : S < C)
    {d r : Ω} (hd : IsLeast {z | Trapped S (leastFailParam hreg hgap) z} d)
    (hpr : leastFailParam hreg hgap < r) (hrd : r < d)
    (hreach : Reach (leastFailParam hreg hgap) r) :
    ∀ t < d, ∃ u v, t < u ∧ u < v ∧ v < d ∧ Reach u v ∧ u < reachMaxE hreg u := by
  obtain ⟨d', hd', _, hd'S, hs_d', _⟩ := first_slide hreg hgap
  have hd_eq : d = d' := hd.unique hd'
  subst d'
  exact slide_reach_cofinal_nontrivial hreg hs_d' hd'S hpr hrd hreach

end ReachMaxSlideCoupling

/-! ## Part 2: Cofinal `¬ Includes` / `¬ Motion` under `¬ OneMark S p*` and Converse Criterion (ZFC) -/

section OneMarkCofinalObstruction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- **Cofinal `¬ Includes` (and `¬ Motion`) above `p*` when `¬ OneMark S p*` (ZFC):**
In a gap `S < C`, if `p* < d` (for the least trap `d`) and `¬ OneMark S p*`, then for every
`t < d` there exists `y` with `max t p* < y < d` and `¬ Includes S S p* y` (hence also
`¬ Motion o S p* y` whenever `o < p*`). -/
theorem not_oneMark_leastFailParam_cofinal_not_includes (hgap : S < C)
    {d : Ω} (hd : IsLeast {z | Trapped S (leastFailParam hreg hgap) z} d)
    (hpd : leastFailParam hreg hgap < d)
    (hnot : ¬ OneMark S (leastFailParam hreg hgap)) :
    ∀ t < d, ∃ y, max t (leastFailParam hreg hgap) < y ∧ y < d ∧
      ¬ Includes S S (leastFailParam hreg hgap) y ∧
      (o < leastFailParam hreg hgap → ¬ Motion o S (leastFailParam hreg hgap) y) := by
  set p := leastFailParam hreg hgap
  obtain ⟨d', k, D, j, hd', _, _, _, hnotMp, hcof, _⟩ :=
    not_oneMark_leastFailParam_cofinal_mark hreg hgap hnot
  have hd_eq : d' = d := hd'.unique hd
  subst d'
  intro t ht
  have hmax : max t p < d := max_lt ht hpd
  obtain ⟨y, hmaxy, hyd, hMy⟩ := hcof (max t p) hmax
  have hni : ¬ Includes S S p y := fun hinc => hnotMp (hinc k D j hMy)
  exact ⟨y, hmaxy, hyd, hni, fun hop hm => hni (Send.includes hm.2)⟩

/-- **Cofinal `¬ Includes` below `p*` when `¬ LowerPinBelow S p*` and `¬ OneMark S p*` (ZFC):**
For every `t < p*`, there exists `y` with `t < y < p*` and `¬ Includes S S p* y`. -/
theorem not_oneMark_leastFailParam_cofinal_not_includes_below (hgap : S < C)
    (hnl : ¬ LowerPinBelow S (leastFailParam hreg hgap))
    (hnot : ¬ OneMark S (leastFailParam hreg hgap)) :
    ∀ t < leastFailParam hreg hgap, ∃ y, t < y ∧ y < leastFailParam hreg hgap ∧
      ¬ Includes S S (leastFailParam hreg hgap) y := by
  set p := leastFailParam hreg hgap
  obtain ⟨_, k, D, j, _, _, _, _, hnotMp, _, hcof_down⟩ :=
    not_oneMark_leastFailParam_cofinal_mark hreg hgap hnot
  intro t ht
  obtain ⟨y, hty, hyp, hMy⟩ := hcof_down hnl t ht
  have hni : ¬ Includes S S p y := fun hinc => hnotMp (hinc k D j hMy)
  exact ⟨y, hty, hyp, hni⟩

/-- **Converse `OneMark S p*` criterion from eventually constant `Motion` below `d` (ZFC):**
In a gap `S < C`, if `o < p* < d` (least trap `d`) and there is `t < d` such that
`Motion o S p* y` holds for every `y ∈ (max t p*, d)`, then `OneMark S p*` holds, and
consequently `Motion o S q p* ↔ Motion o C q p*` for every `o < q < p*`. -/
theorem oneMark_of_motion_eventually_above_leastFailParam (hgap : S < C)
    {d : Ω} (hd : IsLeast {z | Trapped S (leastFailParam hreg hgap) z} d)
    (hop : o < leastFailParam hreg hgap)
    (hpd : leastFailParam hreg hgap < d)
    (hev : ∃ t < d, ∀ y, max t (leastFailParam hreg hgap) < y → y < d →
      Motion o S (leastFailParam hreg hgap) y) :
    OneMark S (leastFailParam hreg hgap) ∧
    ∀ q, o < q → q < leastFailParam hreg hgap →
      (Motion o S q (leastFailParam hreg hgap) ↔ Motion o C q (leastFailParam hreg hgap)) := by
  obtain ⟨t, ht, hall⟩ := hev
  have hOne : OneMark S (leastFailParam hreg hgap) := by
    by_contra hnot
    obtain ⟨y, hmaxy, hyd, _, hnm⟩ :=
      not_oneMark_leastFailParam_cofinal_not_includes hreg hgap hd hpd hnot t ht
    exact hnm hop (hall y hmaxy hyd)
  exact ⟨hOne, fun q hoq hqp =>
    stageOne_motion_iff_core_motion_of_oneMark_leastFailParam hreg hgap hOne hoq hqp⟩

end OneMarkCofinalObstruction

/-! ## Part 3: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 oZero
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOne
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
verifies `endpoint α < β` when `¬ intervalCheck α β` (contrapositive bound) and
component preservation `endpoint α = endpoint (endpoint α)` at `ω`, `ω²`, and `ω^ω`. -/
theorem r1calc_reachMaxE_component_and_nonreach :
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    ONote.cmp (endpoint oOmega) oOmegaPlusTwo = Ordering.lt ∧
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSqPlusOne, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = false ∧
    ONote.cmp (endpoint oOmegaSqPlusOne) oOmegaSqPlusTwo = Ordering.lt ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaWall, by decide⟩ = false ∧
    ONote.cmp (endpoint oOmegaPowOmegaPlusOne) oOmegaPowOmegaWall = Ordering.lt := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds

open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms reachMaxE_lt_of_not_reach
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms reachMaxE_eq_of_mutual_reach
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms lowerPinBelow_and_limit_trap_of_reachMaxE_eq_self
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms strict_reach_at_leastFailParam_of_not_lowerPin
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms slide_reach_cofinal_nontrivial
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms leastFailParam_cofinal_nontrivial_of_reach_lt_trap
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms not_oneMark_leastFailParam_cofinal_not_includes
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms not_oneMark_leastFailParam_cofinal_not_includes_below
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms oneMark_of_motion_eventually_above_leastFailParam
open LogicUnity.CrossRepo.JointPinsReachMaxSlideOneMarkBounds in
#print axioms r1calc_reachMaxE_component_and_nonreach
