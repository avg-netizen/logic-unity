import LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge
import LogicUnity.CrossRepo.JointPinsLastReturn
import LogicUnity.CrossRepo.JointPinsRecurrentMotion
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Refutation of `ParamDemand` Branch (a), Downward/Upward `Slide` Consequences, All-Width Prefix-Next Rows, and Strict Reach Separation at `p*`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
Every theorem in this module is unconditional in ZFC (arbitrary `OmegaRegular Ω`, no normal
measure or large-cardinal hypothesis).

## Main Results

1. **Refutation of Branch (a) of `leastFailParam_paramDemand_dichotomy` (Part 1, ZFC):**
   - `leastTopParam_rel_hardWall`: every `JointPinsCoreLocation.ParamDemand a (k + 1)` with
     `LeastTopParam q t` makes `t` a relative hard wall above `a`.
   - `exists_leastTopParam_at_leastFailParam_in_gap`: when `S < C`, Branch (a) of
     `leastFailParam_paramDemand_dichotomy` is impossible (`Core p*` fails by
     `leastFailParam_not_core`), so there ALWAYS exists `(k, q, t)` with
     `LeastTopParam q t ∧ p* ≤ t ∧ t < S`, and the greatest reachable point `H` of `p*`
     satisfies `p* ≤ H ≤ t < S`.

2. **Downward self-slide `Slide a p p` consequences (Part 2, ZFC):**
   - `not_leastTopParam_self_of_slide_self`: `Slide a p p` (`b < a`, `t₀ < p`) forbids
     `LeastTopParam q p` for every `q : ParamDemand p (k + 1)`.
   - `slide_self_prefix_next`: `Slide a p p` (`b < a`, `t₀ < p`, `p ⋖ d`) yields the
     all-width fixed-prefix next-step row `E n (update x n p) (update x n d)` for EVERY
     strictly increasing finite prefix `x 0 < … < x (n - 1) < p`.
   - `slide_self_motion_iff`: under `Slide a p p`, `Motion` at roof `p` is equivalent to
     cofinal `Motion` strictly below `p`.
   - `last_return_of_slide_self`: combines `Slide.reach` with `last_return` to produce
     interior fixed pins `At (n + 1) (update x n p⁺) y p⁺⁺ p⁺⁺`.

3. **Sharp separation at `p*` under `¬ LowerPinBelow S p*` and contrapositive (Part 3, ZFC):**
   - `leastFailParam_strict_reach_and_demand_of_not_lowerPin`: when `S < C` and
     `¬ LowerPinBelow S p*`, `p*` is a limit with immediate successor `p*⁺`, `Reach p* p*⁺`,
     all-width fixed-prefix next-step rows at `p*`, strict reach separation `p* < p*⁺ ≤ H < S`,
     and every `ParamDemand p* (k + 1)` with `LeastTopParam q t` and `p* ≤ t` (at least one
     exists!) satisfies `p*⁺ ≤ H ≤ t < S`.
   - `lowerPinBelow_of_leastTopParam_self`: conversely, if any `ParamDemand p* (k + 1)` has
     `LeastTopParam q p*`, then `LowerPinBelow S p*`, `¬ Slide S p* p*`, `¬ Recurrent p*`,
     and `H = p*` (`IsGreatest {z | Reach p* z} p*`).

4. **Upward `Slide a p d` cofinality of `ParamDemand` realizations (Part 4, ZFC):**
   - `slide_up_paramDemand_cofinal` & `leastFailParam_trap_paramDemand_cofinal`: if
     `Slide a p d` (`b < a`) and `q : ParamDemand p (k + 1)` has a realization with top in
     `[p, d)`, then realizations of `q` have tops cofinal below `d`.

5. **`R1Calculator` `< ε₀` kernel verification (`by decide`, Part 5).**

**Honest scope note:** This module does **not** settle `S_E = C_E` or `RelCut S_E`. All
results about `p*` are conditional on `S_E < C_E` and tighten the structural constraints
any hypothetical counterexample `S_E < C_E` must satisfy in ZFC.
-/

namespace LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsLeastFailParamAnatomy
open LogicUnity.CrossRepo.JointPinsOneMarkFixedParamBridge
open LogicUnity.CrossRepo.JointPinsRoom
open SubtleOmega

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Refutation of Branch (a) of `leastFailParam_paramDemand_dichotomy` (ZFC) -/

section ParamDemandInGap

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Every `JointPinsCoreLocation.ParamDemand a (k + 1)` with `LeastTopParam q t` makes `t`
a relative hard wall above `a`: no `u ∈ [a, t]` can reach strictly above `t`. -/
theorem leastTopParam_rel_hardWall {a : Ω} {k : ℕ}
    {q : JointPinsCoreLocation.ParamDemand a (k + 1)} {t : Ω}
    (ht : JointPinsCoreLocation.LeastTopParam q t) :
    ∀ u, a ≤ u → u ≤ t → ∀ c, t < c → ¬ Reach u c := by
  classical
  intro u hau hut c htc huc
  obtain ⟨v, ⟨hv, hvp⟩, hvtop⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have hmem : ∀ i : Fin (k + 1), v i ∈ F := fun i =>
    Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hlow : ∀ x ∈ F, x < c := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ((hv.1.monotone (Fin.le_last i)).trans_eq hvtop).trans_lt htc
  obtain ⟨f, rf⟩ := huc.respond F hlow
  have hreal : JointPinsCoreLocation.RealizesParam q (f ∘ v) := by
    refine ⟨hv.map hmem rf.mono rf.keep, fun i r hir => ?_⟩
    have hvi : v i = r.1 := hvp i r hir
    have hru : r.1 < u := r.2.trans_le hau
    simp only [Function.comp_apply, hvi]
    exact rf.fix r.1 (hvi ▸ hmem i) hru
  have hle : t ≤ (f ∘ v) (Fin.last k) := ht.2 (f ∘ v) hreal
  have hlt : (f ∘ v) (Fin.last k) < t := (rf.bound _ (hmem (Fin.last k))).trans_le hut
  exact (not_le_of_gt hlt) hle

/-- **Refutation of Branch (a) of `leastFailParam_paramDemand_dichotomy` (ZFC):**
Whenever `S < C`, `p* := leastFailParam hreg hgap` is not a core point, so by
`core_iff_param_demands` there ALWAYS exists a realizable `ParamDemand p* (k + 1)` whose
`LeastTopParam` `t` satisfies `p* ≤ t < S`, is a relative hard wall above `p*`, and bounds
the greatest reachable point `H` of `p*` (`p* ≤ H ≤ t < S`). -/
theorem exists_leastTopParam_at_leastFailParam_in_gap (hgap : S < C) :
    let p := leastFailParam hreg hgap
    ∃ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand p (k + 1)) (t : Ω),
      JointPinsCoreLocation.LeastTopParam q t ∧ p ≤ t ∧ t < S ∧
      (∀ u, p ≤ u → u ≤ t → ∀ c, t < c → ¬ Reach u c) ∧
      ∃ H : Ω, p ≤ H ∧ H ≤ t ∧ H < S ∧ IsGreatest {z : Ω | Reach p z} H := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p
  have hnc : ¬ Core p := leastFailParam_not_core hreg hgap
  have hnot_all : ¬ ∀ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand p (k + 1)) (t : Ω),
      JointPinsCoreLocation.LeastTopParam q t → t < p := by
    intro hall
    exact hnc (core_iff_param_demands.mpr hall)
  push Not at hnot_all
  obtain ⟨k, q, t, ht, hpt⟩ := hnot_all
  have htS : t < S := paramClosedBelow_leastFailParam hreg hgap k q t ht
  have hrel := leastTopParam_rel_hardWall ht
  obtain ⟨H, hpH, hHS, hG, _⟩ := exists_relHardWall_above_leastFailParam hreg hgap
  have hHt : H ≤ t := by
    by_contra hgt
    exact hrel p le_rfl hpt H (not_le.mp hgt) hG.1
  exact ⟨k, q, t, ht, hpt, htS, hrel, H, hpH, hHt, hHS, hG⟩

end ParamDemandInGap

/-! ## Part 2: Downward Self-Slide `Slide a p p` Consequences (ZFC) -/

section DownwardSlideConsequences

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any `PosCopy a p F f` containing the image of `v` transports a realization `v` of
`q : ParamDemand p k` to a realization `f ∘ v` of `q`. -/
theorem realizesParam_map_of_posCopy {a p : Ω} {k : ℕ}
    {q : JointPinsCoreLocation.ParamDemand p k} {v : Fin k → Ω}
    (hv : JointPinsCoreLocation.RealizesParam q v) {F : Finset Ω} {f : Ω → Ω}
    (hpos : PosCopy a p F f) (hmem : ∀ i : Fin k, v i ∈ F) :
    JointPinsCoreLocation.RealizesParam q (f ∘ v) := by
  refine ⟨hv.1.map hmem hpos.mono hpos.keep, fun i r hir => ?_⟩
  have hvi : v i = r.1 := hv.2 i r hir
  simp only [Function.comp_apply, hvi]
  exact hpos.fix r.1 (hvi ▸ hmem i) r.2

/-- Downward self-sliding `Slide a p p` (with `b < a` and `t₀ < p`) forbids `p` from being
the `LeastTopParam` of any `ParamDemand p (k + 1)`. -/
theorem not_leastTopParam_self_of_slide_self {a p b t₀ : Ω}
    (hs : Slide a p p) (hb : b < a) (ht0 : t₀ < p)
    {k : ℕ} (q : JointPinsCoreLocation.ParamDemand p (k + 1)) :
    ¬ JointPinsCoreLocation.LeastTopParam q p := by
  classical
  intro ht
  obtain ⟨v, hv, hvtop⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have hmem : ∀ i : Fin (k + 1), v i ∈ F := fun i =>
    Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hle : ∀ z ∈ F, z ≤ p := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact (hv.1.1.monotone (Fin.le_last i)).trans_eq hvtop
  obtain ⟨f, hsgn, _, _⟩ := hs.signed hb ht0 hle
  have hreal : JointPinsCoreLocation.RealizesParam q (f ∘ v) :=
    realizesParam_map_of_posCopy hv hsgn.1 hmem
  have hp_le : p ≤ (f ∘ v) (Fin.last k) := ht.2 (f ∘ v) hreal
  have hlt : (f ∘ v) (Fin.last k) < p := hsgn.1.bound _ (hmem (Fin.last k))
  exact (not_le_of_gt hlt) hp_le

/-- **All-width fixed-prefix next-step row under `Slide a p p` (ZFC):**
If `Slide a p p` holds (with `b < a`, `t₀ < p`) and `p ⋖ d`, then for EVERY `n : ℕ` and
EVERY strictly increasing prefix `x 0 < … < x (n - 1) < p`,
`E n (Function.update x n p) (Function.update x n d)` holds. -/
theorem slide_self_prefix_next {a p d b t₀ : Ω}
    (hs : Slide a p p) (hb : b < a) (ht0 : t₀ < p) (hcov : p ⋖ d)
    (n : ℕ) (x : ℕ → Ω)
    (hinc : ∀ i j, i < j → j < n → x i < x j)
    (hlt : ∀ i < n, x i < p) :
    E n (Function.update x n p) (Function.update x n d) := by
  have hshape : Shape n (Function.update x n p) (Function.update x n d) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      rw [Function.update_of_ne (Nat.ne_of_lt (hij.trans_le hj))]
      rcases hj.eq_or_lt with rfl | hjn
      · rw [Function.update_self]
        exact hlt i hij
      · rw [Function.update_of_ne hjn.ne]
        exact hinc i j hij hjn
    · intro i j hij hj
      rw [Function.update_of_ne (Nat.ne_of_lt (hij.trans_le hj))]
      rcases hj.eq_or_lt with rfl | hjn
      · rw [Function.update_self]
        exact (hlt i hij).trans hcov.lt
      · rw [Function.update_of_ne hjn.ne]
        exact hinc i j hij hjn
    · intro i hi
      rcases hi.eq_or_lt with rfl | hin
      · simp [hcov.lt.le]
      · simp [hin.ne]
  refine unfold_E.mpr ⟨hshape, fun A hA => ?_⟩
  rw [Function.update_self] at hA
  have hAle : ∀ z ∈ A, z ≤ p := fun z hz => hcov.le_of_lt (hA z hz)
  obtain ⟨f, hsgn, _, _⟩ := hs.signed hb ht0 hAle
  refine ⟨f, hsgn.1.mono, ?_, ?_, ?_, hsgn.1.keep⟩
  · intro z hz hzlt
    have hzp : z < p := by
      by_cases hn : n = 0
      · subst hn
        simpa using hzlt
      · rw [Function.update_of_ne (Ne.symm hn)] at hzlt
        exact hzlt.trans (hlt 0 (Nat.pos_of_ne_zero hn))
    exact hsgn.1.fix z hz hzp
  · intro i hi hmem
    rcases hi.eq_or_lt with rfl | hin
    · rw [Function.update_self] at hmem
      exact (lt_irrefl d (hA d hmem)).elim
    · rw [Function.update_of_ne hin.ne] at hmem ⊢
      rw [Function.update_of_ne hin.ne]
      exact hsgn.1.fix (x i) hmem (hlt i hin)
  · intro z hz
    rw [Function.update_self]
    exact hsgn.1.bound z hz

/-- Under `Slide a p p` (`b < a`, `t₀ < p`), `Motion` at roof `p` is equivalent to cofinal
`Motion` strictly below `p`. -/
theorem slide_self_motion_iff {a p b t₀ z r q : Ω}
    (hs : Slide a p p) (hb : b < a) (ht0 : t₀ < p) (hq : q < p) :
    Motion z p r q ↔ ∀ d < p, ∃ c < p, d < c ∧ Motion z c r q :=
  limit_motion_iff (slide_self_recurrent hs hb ht0) hq

/-- Combining `Slide.reach` with `last_return`: under `Slide a p p` (`b < a`, `t₀ < p`),
`p ⋖ p⁺`, and `p⁺ ⋖ p⁺⁺`, any row `E (n + 1) x y` with `x n = p` and `y n = p⁺` yields
an interior fixed pin `At (n + 1) (Function.update x n p⁺) y p⁺⁺ p⁺⁺`. -/
theorem last_return_of_slide_self {a p p1 p2 b t₀ : Ω}
    (hs : Slide a p p) (hb : b < a) (ht0 : t₀ < p)
    (hc1 : p ⋖ p1) (hc2 : p1 ⋖ p2)
    {n : ℕ} {x y : ℕ → Ω} (hE : E (n + 1) x y) (hxn : x n = p) (hyn : y n = p1) :
    At (n + 1) (Function.update x n p1) y p2 p2 := by
  have hreach : Reach (x n) (y n) := by
    rw [hxn, hyn]
    exact hs.reach hb ht0 hc1
  have hcov : y n ⋖ p2 := by
    rw [hyn]
    exact hc2
  have hret := last_return hE hreach hcov
  simpa [hyn] using hret

end DownwardSlideConsequences

/-! ## Part 3: Sharp Separation at `p*` under `¬ LowerPinBelow S p*` & Contrapositive (ZFC) -/

section LeastFailParamStrictReach

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- In any well-order with `NoMaxOrder`, every point `p` has an immediate successor `p⁺`
(`p ⋖ p⁺`). -/
theorem exists_covBy_of_noMaxOrder [NoMaxOrder Ω] (p : Ω) : ∃ p1 : Ω, p ⋖ p1 := by
  obtain ⟨u, hu⟩ := exists_gt p
  obtain ⟨p1, hp1_gt, hp1_min⟩ := (@wellFounded_lt Ω _ _).has_min {z : Ω | p < z} ⟨u, hu⟩
  refine ⟨p1, hp1_gt, fun c hpc hcp1 => hp1_min c hpc hcp1⟩

/-- **Sharp separation at `p* := leastFailParam hreg hgap` when `¬ LowerPinBelow S p*` (ZFC):**
1. `p*` is a limit (`¬ ∃ q, q ⋖ p*`);
2. `p*` has an immediate successor `p*⁺` (`p* ⋖ p*⁺`) with `Reach p* p*⁺`;
3. for EVERY strictly increasing finite prefix `x 0 < … < x (n - 1) < p*`,
   `E n (Function.update x n p*) (Function.update x n p*⁺)` holds;
4. the greatest reachable point `H` of `p*` satisfies `p* < p*⁺ ≤ H < S`;
5. there exists `(k, q, t)` with `LeastTopParam q t ∧ p*⁺ ≤ H ≤ t < S` (and EVERY
   `LeastTopParam q t` with `p* ≤ t` satisfies `p*⁺ ≤ H ≤ t < S`);
6. `Motion` at roof `p*` is equivalent to cofinal `Motion` below `p*`. -/
theorem leastFailParam_strict_reach_and_demand_of_not_lowerPin (hgap : S < C)
    (hnot_low : ¬ LowerPinBelow S (leastFailParam hreg hgap)) :
    let p := leastFailParam hreg hgap
    (¬ ∃ q : Ω, q ⋖ p) ∧
    ∃ p1 H : Ω, p ⋖ p1 ∧ Reach p p1 ∧ p1 ≤ H ∧ H < S ∧
      IsGreatest {z : Ω | Reach p z} H ∧
      (∀ (n : ℕ) (x : ℕ → Ω),
        (∀ i j, i < j → j < n → x i < x j) → (∀ i < n, x i < p) →
        E n (Function.update x n p) (Function.update x n p1)) ∧
      (∀ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand p (k + 1)) (t : Ω),
        JointPinsCoreLocation.LeastTopParam q t → p ≤ t → p1 ≤ H ∧ H ≤ t ∧ t < S) ∧
      (∃ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand p (k + 1)) (t : Ω),
        JointPinsCoreLocation.LeastTopParam q t ∧ p1 ≤ H ∧ H ≤ t ∧ t < S) ∧
      (∀ z r q, q < p → (Motion z p r q ↔ ∀ d < p, ∃ c < p, d < c ∧ Motion z c r q)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p
  obtain ⟨_, _, _, _, _, hdown⟩ := first_slide hreg hgap
  have hs : Slide S p p := hdown hnot_low
  have hb : o < S := botElem_lt_stageOne hreg
  have ht0 : o < p := botElem_lt_leastFailParam hreg hgap
  have hlim : ¬ ∃ q : Ω, q ⋖ p := slide_not_covBy hs hb
  obtain ⟨p1, hcov⟩ := exists_covBy_of_noMaxOrder p
  have hreach : Reach p p1 := hs.reach hb ht0 hcov
  obtain ⟨k0, q0, t0, ht0_least, hp_le_t0, ht0_lt_S, _, H, _, hH_le_t0, hHS, hG⟩ :=
    exists_leastTopParam_at_leastFailParam_in_gap hreg hgap
  have hp1_le_H : p1 ≤ H := hG.2 hreach
  have hall_t : ∀ (k : ℕ) (q : JointPinsCoreLocation.ParamDemand p (k + 1)) (t : Ω),
      JointPinsCoreLocation.LeastTopParam q t → p ≤ t → p1 ≤ H ∧ H ≤ t ∧ t < S := by
    intro k q t ht hpt
    have htS : t < S := paramClosedBelow_leastFailParam hreg hgap k q t ht
    have hrel := leastTopParam_rel_hardWall ht
    have hHt : H ≤ t := by
      by_contra hgt
      exact hrel p le_rfl hpt H (not_le.mp hgt) hG.1
    exact ⟨hp1_le_H, hHt, htS⟩
  refine ⟨hlim, p1, H, hcov, hreach, hp1_le_H, hHS, hG,
    fun n x hinc hlt => slide_self_prefix_next hs hb ht0 hcov n x hinc hlt,
    hall_t,
    ⟨k0, q0, t0, ht0_least, hp1_le_H, hH_le_t0, ht0_lt_S⟩,
    fun z r q hq => slide_self_motion_iff hs hb ht0 hq⟩

/-- Clean contrapositive (ZFC): if ANY `ParamDemand p* (k + 1)` has `LeastTopParam q p*`,
then `LowerPinBelow S p*` MUST hold, `¬ Slide S p* p*`, `¬ Recurrent p*`, and `p*` is its
own greatest reachable point (`IsGreatest {z | Reach p* z} p*`). -/
theorem lowerPinBelow_of_leastTopParam_self (hgap : S < C)
    {k : ℕ} {q : JointPinsCoreLocation.ParamDemand (leastFailParam hreg hgap) (k + 1)}
    (ht : JointPinsCoreLocation.LeastTopParam q (leastFailParam hreg hgap)) :
    let p := leastFailParam hreg hgap
    LowerPinBelow S p ∧ ¬ Slide S p p ∧ ¬ Recurrent p ∧ IsGreatest {z : Ω | Reach p z} p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p
  have hb : o < S := botElem_lt_stageOne hreg
  have ht0 : o < p := botElem_lt_leastFailParam hreg hgap
  have hnot_slide : ¬ Slide S p p := fun hs =>
    not_leastTopParam_self_of_slide_self hs hb ht0 q ht
  obtain ⟨_, _, _, _, _, hdown⟩ := first_slide hreg hgap
  have hlow : LowerPinBelow S p := by
    by_contra hn
    exact hnot_slide (hdown hn)
  have hrel := leastTopParam_rel_hardWall ht
  have hG : IsGreatest {z : Ω | Reach p z} p := by
    refine ⟨E.refl (by intro i j hij hj; omega), fun z hz => ?_⟩
    by_contra hgt
    exact hrel p le_rfl le_rfl z (not_le.mp hgt) hz
  have hnot_rec : ¬ Recurrent p := by
    intro hrec
    obtain ⟨p1, hcov⟩ := exists_covBy_of_noMaxOrder p
    have hreach : Reach p p1 := (next_iff hcov).mpr hrec
    exact (not_le_of_gt hcov.lt) (hG.2 hreach)
  exact ⟨hlow, hnot_slide, hnot_rec, hG⟩

end LeastFailParamStrictReach

/-! ## Part 4: Upward `Slide a p d` Cofinality of `ParamDemand` Realizations (ZFC) -/

section UpwardSlideCofinality

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- If `Slide a p d` holds (with `b < a`) and `q : ParamDemand p (k + 1)` has a realization
`v` with top `v (Fin.last k)` in `[p, d)`, then realizations of `q` have tops cofinal below `d`. -/
theorem slide_up_paramDemand_cofinal {a p d b : Ω} (hs : Slide a p d) (hb : b < a)
    {k : ℕ} {q : JointPinsCoreLocation.ParamDemand p (k + 1)} {v : Fin (k + 1) → Ω}
    (hv : JointPinsCoreLocation.RealizesParam q v)
    (hpv : p ≤ v (Fin.last k)) (hvd : v (Fin.last k) < d) :
    ∀ t < d, ∃ w : Fin (k + 1) → Ω,
      JointPinsCoreLocation.RealizesParam q w ∧ t < w (Fin.last k) ∧ w (Fin.last k) < d := by
  classical
  intro t ht
  let F : Finset Ω := Finset.univ.image v
  have hmem : ∀ i : Fin (k + 1), v i ∈ F := fun i =>
    Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨f, hpos, _, _, _, _, hband⟩ := hs F t ht b hb
  have hreal : JointPinsCoreLocation.RealizesParam q (f ∘ v) :=
    realizesParam_map_of_posCopy hv hpos hmem
  obtain ⟨htf, hfd⟩ := hband (v (Fin.last k)) (hmem (Fin.last k)) hpv hvd
  exact ⟨f ∘ v, hreal, htf, hfd⟩

/-- Specialization to the least trap `d` of `p* := leastFailParam hreg hgap`:
when `S < C` and `d` is the least trap of `p*` with `p* < d ≤ S`, every `q : ParamDemand p* (k + 1)`
with `LeastTopParam q t₀` and `p* ≤ t₀ < d` has realizations with tops cofinal in `[p*, d)`. -/
theorem leastFailParam_trap_paramDemand_cofinal (hgap : S < C)
    {d : Ω} (hd_least : IsLeast {z | Trapped S (leastFailParam hreg hgap) z} d)
    (hpd : leastFailParam hreg hgap < d)
    {k : ℕ} {q : JointPinsCoreLocation.ParamDemand (leastFailParam hreg hgap) (k + 1)} {t0 : Ω}
    (ht0 : JointPinsCoreLocation.LeastTopParam q t0)
    (hpt0 : leastFailParam hreg hgap ≤ t0) (ht0d : t0 < d) :
    ∀ t < d, ∃ w : Fin (k + 1) → Ω,
      JointPinsCoreLocation.RealizesParam q w ∧ t < w (Fin.last k) ∧ w (Fin.last k) < d := by
  have hs : Slide S (leastFailParam hreg hgap) d :=
    slide_up hreg (leastFailParam_lt_stageOne hreg hgap)
      (leastFailParam_not_fixedParam hreg hgap) hd_least hpd
  obtain ⟨v, hv, hvtop⟩ := ht0.1
  exact slide_up_paramDemand_cofinal hs (botElem_lt_stageOne hreg) hv
    (hvtop ▸ hpt0) (hvtop ▸ ht0d)

end UpwardSlideCofinality

/-! ## Part 5: `R1Calculator` `< ε₀` Verification (`by decide`) -/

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
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 (ONote.oadd oZero 3 oZero)
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 oZero
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOne
private def oOmegaPowOmegaWall : ONote := ONote.oadd oOmega 1 oOmegaPlusOne
private def oOmegaPowOmegaPlusOnePow : ONote := ONote.oadd oOmegaPlusOne 1 oZero
private def oOmegaPowOmegaPlusOneWall : ONote := ONote.oadd oOmegaPlusOne 1 oOmegaPlusTwo

/-- Concrete pure-`R₁` `< ε₀` checks via `R1Calculator` (`by decide`):
at limit landmarks (`ω`, `ω²`, `ω^ω`, `ω^(ω+1)`), the greatest reachable point `H = endpoint p`
strictly separates from `p` (`p < p⁺ ≤ H`), while at immediate successors (`ω+1`, `ω²+1`, `ω^ω+1`)
`H = endpoint p = p` (`intervalCheck` to the next point is `false`). -/
theorem r1calc_reach_separation_landmarks :
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    intervalCheck ⟨oOmegaSqPlusOne, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaWall ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaWall, by decide⟩ = true ∧
    endpoint oOmegaPowOmegaPlusOne = oOmegaPowOmegaPlusOne ∧
    endpoint oOmegaPowOmegaPlusOnePow = oOmegaPowOmegaPlusOneWall ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOnePow, by decide⟩ ⟨oOmegaPowOmegaPlusOneWall, by decide⟩ = true := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge

open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms leastTopParam_rel_hardWall
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms exists_leastTopParam_at_leastFailParam_in_gap
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms realizesParam_map_of_posCopy
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms not_leastTopParam_self_of_slide_self
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms slide_self_prefix_next
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms slide_self_motion_iff
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms last_return_of_slide_self
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms exists_covBy_of_noMaxOrder
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms leastFailParam_strict_reach_and_demand_of_not_lowerPin
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms lowerPinBelow_of_leastTopParam_self
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms slide_up_paramDemand_cofinal
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms leastFailParam_trap_paramDemand_cofinal
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge in
#print axioms r1calc_reach_separation_landmarks
