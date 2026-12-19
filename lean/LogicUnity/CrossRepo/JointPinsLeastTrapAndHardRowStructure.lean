import LogicUnity.CrossRepo.JointPinsSuccInsertInduction
import LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
import LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval
import LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): `leastTrap` → `IntervalAt` Bridge, Exact Interval Constancy (`incoming_row`, `Reach`, `w1Thresh`), and Arbitrary-Width `IsResidualQFreeHardRow` Structure

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All results are unconditional in ZFC (any well-order `Ω`, no normal measure or large-cardinal
hypothesis). This file does **not** settle `S_E = C_E` or rule out all successor candidates for
`p*`; it establishes three structural ZFC components and `R1Calculator` `< ε₀` checks:

1. **Exact `PosCopy`/`Copy` and `leastTrap` → `IntervalAt` bridge (`posCopy_iff_copy`,
   `intervalAt_of_canSlideUp`, `eq_leastTrap_of_intervalAt`,
   `intervalAt_stageOne_leastFailParam`, `intervalAt_stageOne_of_succ_leastFailParam`):**
   Under `CanSlideUp a p` (`p ≤ a`), `d := leastTrap hpa` is the unique canonical `IntervalAt a p d`
   endpoint (no `NoMaxOrder` needed for the bridge itself). At `(S_E, p*)` when `S_E < C_E` and
   `p*` is lower-pinned (e.g., any successor `q ⋖ p*`), `IntervalAt S_E p* (leastTrap ...)` holds.

2. **Exact constancy of `< p`-supported rows, `Reach`, and `w1Thresh` across `[p, leastTrap hpa]`
   plus `CanSlideUp` exclusions (`incoming_row_const_on_leastTrap_interval`,
   `reach_const_on_leastTrap_interval`, `E1_lt_p_const_on_leastTrap_interval`,
   `hasFailParam_const_on_leastTrap_interval`, `w1Thresh_const_on_leastTrap_interval`,
   `not_upperPinIn_of_canSlideUp`, `no_finiteGap_to_p_of_canSlideUp`):**
   For every `c ∈ [p, leastTrap hpa]`:
   - every `< p`-supported `E n`-row (of any width `n`) holds with roof `c` iff it holds with
     roof `p` iff it holds with roof `leastTrap hpa`;
   - every `r < p` satisfies `Reach r c ↔ Reach r p ↔ Reach r (leastTrap hpa)`;
   - every `q < p` satisfies `HasFailParam q c ↔ HasFailParam q p` and
     `w1Thresh (q, c) = w1Thresh (q, p) = w1Thresh (q, leastTrap hpa)`;
   - `p` cannot be an `UpperPinIn a a p`, and no `E n`-row can have a finite-gap source step
     `IterSucc (k + 1) (x j) (x (j + 1))` with `x (j + 1) < p`, `y j < p`, `y (j + 1) = p`.

3. **Arbitrary-width (`m ≥ 1`) structure and `covBy`-rigidity of `IsResidualQFreeHardRow`
   (`covBy_target_of_covBy_source`, `residualQFreeHardRow_pos_width`,
   `residualQFreeHardRow_q_source_moves_ge_p`,
   `residualQFreeHardRow_q_p_source_forces_covBy_target`,
   `residualQFreeHardRow_dichotomy_anyWidth`,
   `residualQFreeHardRow_moving_target_no_finiteGap_of_intervalAt`,
   `residualQFreeHardRow_moving_target_no_finiteGap_of_succ_leastFailParam`):**
   - Every `IsResidualQFreeHardRow q p m u v` has positive width `0 < m`.
   - Under `q ⋖ p`, any `q`-source coordinate `u r = q` must move to `p ≤ v r`; if in addition
     `r < m` and `u (r + 1) = p`, then `v r ⋖ v (r + 1)` (so `v (r + 1)` is a successor, never a
     limit).
   - Every `IsResidualQFreeHardRow q p m u v` (of any width `m ≥ 1`) splits into two exhaustive
     disjoint classes:
     - **Class I (moving interior):** `∃ i < m, u i < v i`;
     - **Class II (fixed interior):** `(∀ i < m, u i = v i) ∧ 2 ≤ m ∧ p < u m ∧ p < v m ∧ ∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p`.
   - Inside any `IntervalAt a p d` (and in particular at `(S_E, p*)` for any successor `q ⋖ p*`
     when `S_E < C_E`), no `IsResidualQFreeHardRow` with a moving-target `p`-pin (`0 < k < m`,
     `u k < v k = p`) can have a finite-gap source step `IterSucc (t + 1) (u (k - 1)) (u k)`.

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`):**
   Concrete `R1Calculator.endpoint` and `R1Calculator.intervalCheck` checks below `ε₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction
open LogicUnity.CrossRepo.JointPinsSuccessorInterval
open LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: `PosCopy`/`Copy` Equivalence and `leastTrap` → `IntervalAt` Bridge -/

section LeastTrapIntervalBridge

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Exact equivalence between `PosCopy` (`JointPinsSuccInsertInduction`) and `Copy`
(`JointPinsSuccessorInterval`). -/
theorem posCopy_iff_copy {a p : Ω} {F : Finset Ω} {f : Ω → Ω} :
    PosCopy a p F f ↔ Copy a p F f :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
   fun h => ⟨h.mono, h.fix, h.bound, h.keep⟩⟩

/-- **Canonical `leastTrap` → `IntervalAt` bridge (no `NoMaxOrder` needed):**
Under `CanSlideUp a p` (`p ≤ a`), `d := leastTrap hpa` satisfies `IntervalAt a p d`. -/
theorem intervalAt_of_canSlideUp {a p : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p) :
    IntervalAt a p (leastTrap hpa) := by
  obtain ⟨hp_lt_d, hda, hlim⟩ := leastTrap_gt_and_limit hpa hslide
  obtain ⟨_, _, W₀, hpW₀, hW₀⟩ := leastTrap_isTrap hpa
  refine ⟨⟨⟨W₀, hpW₀, fun f hf => hW₀ f (posCopy_iff_copy.mpr hf)⟩, ?_⟩, hp_lt_d, hda, hlim⟩
  intro z hz
  obtain ⟨W, hpW, hW⟩ := hz
  rcases le_or_gt z a with hza | haz
  · obtain ⟨f, hf, hfp⟩ := hslide W hpW
    have hpz : p ≤ z := (hfp.trans (hW f (posCopy_iff_copy.mp hf))).le
    exact leastTrap_le hpa ⟨hpz, hza, W, hpW, fun g hg => hW g (posCopy_iff_copy.mp hg)⟩
  · exact hda.trans haz.le

/-- Any `IntervalAt a p d` endpoint under `CanSlideUp a p` coincides with `leastTrap hpa`. -/
theorem eq_leastTrap_of_intervalAt {a p d : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p)
    (hInt : IntervalAt a p d) : d = leastTrap hpa :=
  le_antisymm (hInt.least.2 (intervalAt_of_canSlideUp hpa hslide).least.1)
    ((intervalAt_of_canSlideUp hpa hslide).least.2 hInt.least.1)

/-- Instantiation of `IntervalAt` at `(S_E, p*, leastTrap S_E p*)` for any lower-pinned `p*`
when `S_E < C_E`. -/
theorem intervalAt_stageOne_leastFailParam [NoMaxOrder Ω]
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hlow : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    IntervalAt (iterCore hreg 1).1 (leastFailParam hreg hgap)
      (leastTrap (leastFailParam_lt_stageOne hreg hgap).le) :=
  intervalAt_of_canSlideUp (leastFailParam_lt_stageOne hreg hgap).le
    (canSlideUp_stageOne_leastFailParam hreg hgap hlow)

/-- Successor specialization of `intervalAt_stageOne_leastFailParam`. -/
theorem intervalAt_stageOne_of_succ_leastFailParam [NoMaxOrder Ω]
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap) :
    IntervalAt (iterCore hreg 1).1 (leastFailParam hreg hgap)
      (leastTrap (leastFailParam_lt_stageOne hreg hgap).le) :=
  intervalAt_stageOne_leastFailParam hreg hgap ((lowerPin_of_covBy hqp).below _)

end LeastTrapIntervalBridge

/-! ## Part 2: Exact Constancy Across `[p, leastTrap hpa]` and `CanSlideUp` Exclusions -/

section IntervalConstancyAndExclusions

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Exact constancy of `< p`-supported rows across `[p, leastTrap hpa]`:**
Under `CanSlideUp a p`, for every `c ∈ [p, leastTrap hpa]`, every width `n : ℕ`, and every
`< p`-supported row `(x, y)`, the row holds with roof `c` iff it holds with roof `p`. -/
theorem incoming_row_const_on_leastTrap_interval {a p c : Ω} (hpa : p ≤ a)
    (hslide : CanSlideUp a p) (hpc : p ≤ c) (hcd : c ≤ leastTrap hpa)
    {n : ℕ} {x y : ℕ → Ω} (hxn : x n < p) (hy : ∀ i < n, y i < p) :
    E n x (Function.update y n c) ↔ E n x (Function.update y n p) := by
  constructor
  · intro hEc
    have hlow := JointPinsThresholdCeilingTransfer.E_lower_roof hEc
      hxn.le (by simpa [Function.update_self] using hpc)
      (fun i hi => by simpa [Function.update_of_ne hi.ne] using hy i hi)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases hi.eq_or_lt with rfl | hlt
    · simp [Function.update_self]
    · simp [Function.update_of_ne hlt.ne]
  · intro hEp
    have hEd := (incoming_row_iff_at_leastTrap hpa hslide hxn hy).mp hEp
    have hlow := JointPinsThresholdCeilingTransfer.E_lower_roof hEd
      (hxn.le.trans hpc) (by simpa [Function.update_self] using hcd)
      (fun i hi => by simpa [Function.update_of_ne hi.ne] using (hy i hi).trans_le hpc)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases hi.eq_or_lt with rfl | hlt
    · simp [Function.update_self]
    · simp [Function.update_of_ne hlt.ne]

/-- Width-0 specialization: for every `r < p` and every `c ∈ [p, leastTrap hpa]`,
`Reach r c ↔ Reach r p`. -/
theorem reach_const_on_leastTrap_interval {a p c r : Ω} (hpa : p ≤ a)
    (hslide : CanSlideUp a p) (hpc : p ≤ c) (hcd : c ≤ leastTrap hpa) (hrp : r < p) :
    Reach r c ↔ Reach r p := by
  have h := incoming_row_const_on_leastTrap_interval hpa hslide hpc hcd
    (n := 0) (x := fun _ => r) (y := fun _ => r) hrp (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hL : E 0 (fun _ => r) (Function.update (fun _ => r) 0 c) ↔ Reach r c :=
    ⟨fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp),
     fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp)⟩
  have hR : E 0 (fun _ => r) (Function.update (fun _ => r) 0 p) ↔ Reach r p :=
    ⟨fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp),
     fun h0 => h0.congr (fun _ _ => rfl) (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp)⟩
  exact hL.symm.trans (h.trans hR)

/-- Width-1 specialization: for all `r < q < p` and every `c ∈ [p, leastTrap hpa]`,
`E 1 (r, q) (r, c) ↔ E 1 (r, q) (r, p)`. -/
theorem E1_lt_p_const_on_leastTrap_interval {a p c q r : Ω} (hpa : p ≤ a)
    (hslide : CanSlideUp a p) (hpc : p ≤ c) (hcd : c ≤ leastTrap hpa)
    (hrq : r < q) (hqp : q < p) :
    E 1 (cons r (fun _ => q)) (cons r (fun _ => c)) ↔
      E 1 (cons r (fun _ => q)) (cons r (fun _ => p)) := by
  have h := incoming_row_const_on_leastTrap_interval hpa hslide hpc hcd
    (n := 1) (x := cons r (fun _ => q)) (y := cons r (fun _ => c))
    (by simpa [cons] using hqp)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [cons] using hrq.trans hqp)
  have hL : E 1 (cons r (fun _ => q)) (Function.update (cons r (fun _ => c)) 1 c) ↔
      E 1 (cons r (fun _ => q)) (cons r (fun _ => c)) := by
    constructor <;> intro hE <;> refine hE.congr (fun _ _ => rfl) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [Function.update_self, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update_of_ne, cons]
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [Function.update_self, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update_of_ne, cons]
  have hR : E 1 (cons r (fun _ => q)) (Function.update (cons r (fun _ => c)) 1 p) ↔
      E 1 (cons r (fun _ => q)) (cons r (fun _ => p)) := by
    constructor <;> intro hE <;> refine hE.congr (fun _ _ => rfl) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [Function.update_self, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update_of_ne, cons]
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [Function.update_self, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update_of_ne, cons]
  exact hL.symm.trans (h.trans hR)

/-- For every `q < p` and every `c ∈ [p, leastTrap hpa]`, `HasFailParam q c ↔ HasFailParam q p`. -/
theorem hasFailParam_const_on_leastTrap_interval {a p c q : Ω} (hpa : p ≤ a)
    (hslide : CanSlideUp a p) (hpc : p ≤ c) (hcd : c ≤ leastTrap hpa) (hqp : q < p) :
    HasFailParam q c ↔ HasFailParam q p := by
  constructor <;> rintro ⟨r, hrq, hnot⟩ <;> refine ⟨r, hrq, fun hE => hnot ?_⟩
  · exact (E1_lt_p_const_on_leastTrap_interval hpa hslide hpc hcd hrq hqp).mpr hE
  · exact (E1_lt_p_const_on_leastTrap_interval hpa hslide hpc hcd hrq hqp).mp hE

/-- **Exact constancy of `w1Thresh (q, c)` across `c ∈ [p, leastTrap hpa]`:**
for every `q < p` with `HasFailParam q p` and every `c ∈ [p, leastTrap hpa]`,
`w1Thresh (q, c) = w1Thresh (q, p)`. -/
theorem w1Thresh_const_on_leastTrap_interval {a p c q : Ω} (hpa : p ≤ a)
    (hslide : CanSlideUp a p) (hpc : p ≤ c) (hcd : c ≤ leastTrap hpa) (hqp : q < p)
    (hqc : HasFailParam q c) (hqp_fail : HasFailParam q p) :
    w1Thresh hqc = w1Thresh hqp_fail := by
  apply le_antisymm
  · by_contra hlt
    have hE := E1_of_lt_w1Thresh hqc (not_le.mp hlt)
    exact w1Thresh_not_E1 hqp_fail
      ((E1_lt_p_const_on_leastTrap_interval hpa hslide hpc hcd
        (w1Thresh_lt_left hqp_fail) hqp).mp hE)
  · by_contra hlt
    have hE := E1_of_lt_w1Thresh hqp_fail (not_le.mp hlt)
    exact w1Thresh_not_E1 hqc
      ((E1_lt_p_const_on_leastTrap_interval hpa hslide hpc hcd
        (w1Thresh_lt_left hqc) hqp).mpr hE)

/-- Under `CanSlideUp a p`, `p` cannot be an `UpperPinIn a a p` (no demand over `< p` with a
realization strictly below `a` can cap coordinate `i` at `≤ p` among realizations `< a`). -/
theorem not_upperPinIn_of_canSlideUp {a p : Ω} (hslide : CanSlideUp a p) :
    ¬ UpperPinIn a a p := by
  classical
  rintro ⟨k, Q, i, ⟨v, hv, hvi, _⟩, hmax⟩
  let W : Finset Ω := Finset.univ.image v
  have hpW : p ∈ W := hvi ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨f, hf, hfp⟩ := hslide W hpW
  have hvW : ∀ j, v j ∈ W := fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)
  have hreal : RealizesParam Q (f ∘ v) :=
    realizesParam_map hv hvW hf.1 hf.2.2.2 hf.2.1
  have hle : (f ∘ v) i ≤ p := hmax (f ∘ v) hreal (fun j => hf.2.2.1 (v j) (hvW j))
  rw [Function.comp_apply, hvi] at hle
  exact hfp.not_ge hle

/-- Direct `CanSlideUp` finite-gap exclusion (via `intervalAt_of_canSlideUp` and
`IntervalAt.no_finiteGap_to_p`): no `E n`-row can have `IterSucc (k + 1) (x j) (x (j + 1))`
with `x (j + 1) < p`, `y j < p`, `y (j + 1) = p`. -/
theorem no_finiteGap_to_p_of_canSlideUp {a p : Ω} (hpa : p ≤ a) (hslide : CanSlideUp a p)
    {n j k : ℕ} {x y : ℕ → Ω} (e : E n x y) (hj : j < n)
    (hgap : IterSucc (k + 1) (x j) (x (j + 1)))
    (hxj1 : x (j + 1) < p) (hyj : y j < p) (hyj1 : y (j + 1) = p) :
    False :=
  IntervalAt.no_finiteGap_to_p (intervalAt_of_canSlideUp hpa hslide) e hj hgap hxj1 hyj hyj1

end IntervalConstancyAndExclusions

/-! ## Part 3: Arbitrary-Width (`m ≥ 1`) Structure of `IsResidualQFreeHardRow` & `covBy`-Rigidity -/

section ArbitraryWidthHardRowStructure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Immediate-successor rigidity (`k = 0` specialization of `iterSucc_target_of_source`):
in any `E m u v` (`r < m`), `u r ⋖ u (r + 1)` forces `v r ⋖ v (r + 1)`. -/
theorem covBy_target_of_covBy_source {m r : ℕ} {u v : ℕ → Ω}
    (hE : E m u v) (hr : r < m) (hcov : u r ⋖ u (r + 1)) :
    v r ⋖ v (r + 1) := by
  obtain ⟨k', hk'le, hk'⟩ := iterSucc_target_of_source hE hr (iterSucc_one.mpr hcov)
  obtain rfl : k' = 0 := Nat.le_zero.mp hk'le
  exact iterSucc_one.mp hk'

/-- Every `IsResidualQFreeHardRow q p m u v` has positive width (`0 < m`). -/
theorem residualQFreeHardRow_pos_width {q p : Ω} {m : ℕ} {u v : ℕ → Ω}
    (hres : IsResidualQFreeHardRow q p m u v) : 0 < m :=
  hres.1.2.1

/-- In any `IsResidualQFreeHardRow q p m u v` with `q ⋖ p`, any `q`-source coordinate `u r = q`
must move to `p ≤ v r` (and if `r < m`, `p ≤ u (r + 1)`). -/
theorem residualQFreeHardRow_q_source_moves_ge_p {q p : Ω} (hqp : q ⋖ p)
    {m r : ℕ} {u v : ℕ → Ω} (hres : IsResidualQFreeHardRow q p m u v)
    (hr : r ≤ m) (hur : u r = q) :
    p ≤ v r ∧ (r < m → p ≤ u (r + 1)) := by
  have hRow : E m u v := hres.1.1.1
  have hq_lt_vr : q < v r := by
    rcases (hur ▸ hRow.shape.le r hr).eq_or_lt with hvr | hlt
    · exact absurd ⟨r, hr, hur, hvr.symm⟩ hres.1.1.2.1
    · exact hlt
  refine ⟨hqp.ge_of_gt hq_lt_vr, fun hrm => ?_⟩
  have hq_lt_ur1 : q < u (r + 1) :=
    hur ▸ hRow.shape.left r (r + 1) (Nat.lt_succ_self r) (Nat.succ_le_of_lt hrm)
  exact hqp.ge_of_gt hq_lt_ur1

/-- If `IsResidualQFreeHardRow q p m u v` (`q ⋖ p`) has `u r = q` and `u (r + 1) = p` (`r < m`),
then `p ≤ v r` and `v r ⋖ v (r + 1)` (in particular, `v (r + 1)` is a successor, never a limit). -/
theorem residualQFreeHardRow_q_p_source_forces_covBy_target {q p : Ω} (hqp : q ⋖ p)
    {m r : ℕ} {u v : ℕ → Ω} (hres : IsResidualQFreeHardRow q p m u v)
    (hr : r < m) (hur : u r = q) (hur1 : u (r + 1) = p) :
    p ≤ v r ∧ v r ⋖ v (r + 1) := by
  refine ⟨(residualQFreeHardRow_q_source_moves_ge_p hqp hres hr.le hur).1, ?_⟩
  have hcov : u r ⋖ u (r + 1) := by rwa [hur, hur1]
  exact covBy_target_of_covBy_source hres.1.1.1 hr hcov

/-- **Arbitrary-width (`m ≥ 1`) structural dichotomy for `IsResidualQFreeHardRow`:**
Every residual `q`-free hard row of any width `m` (`q ⋖ p`) either:
- **(Class I — moving interior):** has a moving coordinate strictly below the roof (`∃ i < m, u i < v i`), or
- **(Class II — fixed interior):** has `∀ i < m, u i = v i`, width `2 ≤ m`, `p < u m`, `p < v m`,
  and an interior fixed `p`-pin `∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p`. -/
theorem residualQFreeHardRow_dichotomy_anyWidth {q p : Ω} (hqp : q ⋖ p) {m : ℕ} {u v : ℕ → Ω}
    (hres : IsResidualQFreeHardRow q p m u v) :
    (∃ i < m, u i < v i) ∨
    ((∀ i < m, u i = v i) ∧ 2 ≤ m ∧ p < u m ∧ p < v m ∧
      ∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p) := by
  have hRow : E m u v := hres.1.1.1
  by_cases hmov : ∃ i < m, u i < v i
  · exact Or.inl hmov
  · right
    have hfix : ∀ i < m, u i = v i := by
      intro i hi
      rcases (hRow.shape.le i hi.le).eq_or_lt with heq | hlt
      · exact heq
      · exact absurd ⟨i, hi, hlt⟩ hmov
    obtain ⟨hm2, k, hk0, hkm, huk, hvk, hp_lt_vm⟩ :=
      residualQFreeHardRow_fixed_interior_has_interior_p hqp hres hfix
    have hp_lt_um : p < u m := huk ▸ hRow.shape.left k m hkm le_rfl
    exact ⟨hfix, hm2, hp_lt_um, hp_lt_vm, k, hk0, hkm, huk, hvk⟩

/-- **`IntervalAt` finite-gap exclusion for moving-target `p`-pins in `IsResidualQFreeHardRow`:**
Inside any `IntervalAt a p d`, no `IsResidualQFreeHardRow q p m u v` with a moving-target `p`-pin
at `k` (`0 < k < m`, `u k < p`, `v k = p`) can have `IterSucc (t + 1) (u (k - 1)) (u k)`. -/
theorem residualQFreeHardRow_moving_target_no_finiteGap_of_intervalAt
    {a q p d : Ω} (hInt : IntervalAt a p d) {m k t : ℕ} {u v : ℕ → Ω}
    (hres : IsResidualQFreeHardRow q p m u v)
    (hk0 : 0 < k) (hkm : k < m) (huk : u k < p) (hvk : v k = p)
    (hgap : IterSucc (t + 1) (u (k - 1)) (u k)) : False := by
  have hRow : E m u v := hres.1.1.1
  have hj : k - 1 < m := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  have hvk1 : v (k - 1) < p := by
    have := hRow.shape.right (k - 1) k (by omega) hkm.le
    rwa [hvk] at this
  exact IntervalAt.no_finiteGap_to_p hInt hRow hj (hk_eq.symm ▸ hgap)
    (hk_eq.symm ▸ huk) hvk1 (hk_eq.symm ▸ hvk)

/-- Direct instantiation at `(S_E, p*)` for any successor `q ⋖ p*` when `S_E < C_E`. -/
theorem residualQFreeHardRow_moving_target_no_finiteGap_of_succ_leastFailParam [NoMaxOrder Ω]
    (hreg : OmegaRegular Ω) (hgap_SC : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap_SC)
    {m k t : ℕ} {u v : ℕ → Ω}
    (hres : IsResidualQFreeHardRow q (leastFailParam hreg hgap_SC) m u v)
    (hk0 : 0 < k) (hkm : k < m)
    (huk : u k < leastFailParam hreg hgap_SC) (hvk : v k = leastFailParam hreg hgap_SC)
    (hgap : IterSucc (t + 1) (u (k - 1)) (u k)) : False :=
  residualQFreeHardRow_moving_target_no_finiteGap_of_intervalAt
    (intervalAt_stageOne_of_succ_leastFailParam hreg hgap_SC hqp)
    hres hk0 hkm huk hvk hgap

end ArbitraryWidthHardRowStructure

/-! ## Part 4: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oFour : ONote := ONote.oadd oZero 4 oZero
private def oOmegaThree : ONote := ONote.oadd oOne 3 oZero
private def oOmegaThreePlusOne : ONote := ONote.oadd oOne 3 oOne
private def oOmegaThreePlusTwo : ONote := ONote.oadd oOne 3 oTwo
private def oOmegaCube : ONote := ONote.oadd oThree 1 oZero
private def oOmegaCubePlusOne : ONote := ONote.oadd oThree 1 oOne
private def oOmegaCubePlusTwo : ONote := ONote.oadd oThree 1 oTwo
private def oOmegaCubePlusThree : ONote := ONote.oadd oThree 1 oThree
private def oOmegaCubePlusFour : ONote := ONote.oadd oThree 1 oFour

/-- Concrete `< ε₀` limit-vs-successor endpoint and interval checks via `R1Calculator` (`by decide`):
- `endpoint (ω · 3) = ω · 3 + 1`, with sharp cutoff (`+1` true, `+2` false);
- `endpoint (ω³) = ω³ + 3`, with sharp cutoff (`+3` true, `+4` false);
- `endpoint (ω³ + 1) = ω³ + 1` (successor cannot reach `ω³ + 2`). -/
theorem r1calc_omega3_and_cube_checks :
    endpoint oOmegaThree = oOmegaThreePlusOne ∧
    intervalCheck ⟨oOmegaThree, by decide⟩ ⟨oOmegaThreePlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaThree, by decide⟩ ⟨oOmegaThreePlusTwo, by decide⟩ = false ∧
    endpoint oOmegaCube = oOmegaCubePlusThree ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlusThree, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlusFour, by decide⟩ = false ∧
    endpoint oOmegaCubePlusOne = oOmegaCubePlusOne ∧
    intervalCheck ⟨oOmegaCubePlusOne, by decide⟩ ⟨oOmegaCubePlusTwo, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure

open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms posCopy_iff_copy
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms intervalAt_of_canSlideUp
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms eq_leastTrap_of_intervalAt
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms intervalAt_stageOne_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms intervalAt_stageOne_of_succ_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms incoming_row_const_on_leastTrap_interval
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms reach_const_on_leastTrap_interval
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms E1_lt_p_const_on_leastTrap_interval
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms hasFailParam_const_on_leastTrap_interval
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms w1Thresh_const_on_leastTrap_interval
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms not_upperPinIn_of_canSlideUp
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms no_finiteGap_to_p_of_canSlideUp
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms covBy_target_of_covBy_source
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_pos_width
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_q_source_moves_ge_p
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_q_p_source_forces_covBy_target
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_dichotomy_anyWidth
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_moving_target_no_finiteGap_of_intervalAt
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms residualQFreeHardRow_moving_target_no_finiteGap_of_succ_leastFailParam
open LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure in
#print axioms r1calc_omega3_and_cube_checks
