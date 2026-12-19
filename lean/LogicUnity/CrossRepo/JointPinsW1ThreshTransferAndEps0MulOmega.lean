import LogicUnity.CrossRepo.JointPinsAllRoofThreshAndWidthOne
import LogicUnity.CrossRepo.JointPinsSuccInsertInduction

/-!
# JOINTPINS (`E` side): Exact `FixedParam`/`w1Thresh` Downward Transfer,
# Complete `w1Thresh` Classification on `[0, ε₀ · ω]`, and Class II `IsResidualQFreeHardRow` Roof Strictness

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `sorry`, no `native_decide`; `[NoMaxOrder Ω]` is used only on `canSlideUp_descend_of_le_w1Thresh`).

## Main results

1. **Exact `FixedParam` / `w1Thresh` downward transfer & trap-tower descent (`Section 1`):**
   - `fixedParam_iff_E1_of_fixedParam`: for any `q < d ≤ a` with `FixedParam a q`,
     `FixedParam d q ↔ E 1 (q, d) (q, a)`.
   - `fixedParam_iff_lt_w1Thresh_of_fixedParam`: for `d ≤ a`, `hfail : HasFailParam d a`,
     and `q < d` with `FixedParam a q`, `FixedParam d q ↔ q < w1Thresh hfail`.
   - `fixedParam_of_not_hasFailParam`, `not_fixedParam_w1Thresh`,
     `forall_fixedParam_of_le_w1Thresh`: exact initial-segment transfer of `FixedParam` from `a`
     down to `d ≤ a`.
   - `posCopy_mono_right` & `leastTrap_le_of_le`: for `p ≤ d ≤ a`, `leastTrap (d, p) ≤ leastTrap (a, p)`.
   - `canSlideUp_descend_of_le_w1Thresh`: under `p < d ≤ a`, `∀ q < p, FixedParam a q`,
     `¬ FixedParam a p`, `∃ q₀, q₀ < p`, `LowerPinBelow d p`, and `∀ q < p, E 1 (q, d) (q, a)`,
     `CanSlideUp d p` holds.
   - `fixedParam_stageOne_iff_E1` & `fixedParam_stageOne_not_at_p`: at `(S_E, p*)` when `S_E < C_E`,
     for every `d` with `p* < d ≤ S_E` (including `d = leastTrap hpa`), `¬ FixedParam d p*` holds
     and for every `q < p*`, `FixedParam d q ↔ E 1 (q, d) (q, S_E)`.

2. **Complete exact ZFC classification of `E 1`, `HasFailParam`, and `w1Thresh` on `[0, ε₀ · ω]` (`Section 2`):**
   - `E1_le_eps0_mul_omega_iff`: for ALL `p < a < b ≤ ε₀ · ω`,
     `E 1 (p, a) (p, b) ↔ ∃ s, p < s ∧ s ≤ a ∧ Reach s b`.
   - **Cross-block exact law** (`hasFailParam_crossBlock_iff`, `w1Thresh_crossBlock_eq`):
     for ALL `q₁ : ℕ`, `r₁ < ε₀`, and `b ≤ ε₀ · ω` with `ε₀ · (q₁ + 1) ≤ b` (covering both
     `b = ε₀ · q₂ + r₂` with `q₁ < q₂` and `b = ε₀ · ω`),
     `HasFailParam (ε₀ · q₁ + r₁) b ↔ 0 < r₁`, and when `0 < r₁`,
     `w1Thresh (ε₀ · q₁ + r₁, b) = ε₀ · q₁` **exactly**.
   - **Same-block shift law** (`E1_sameBlock_iff`, `hasFailParam_sameBlock_iff`,
     `w1Thresh_sameBlock_eq`):
     for ALL `q : ℕ` and `0 < r₁ < r₂ < ε₀`,
     - for every `p < r₁`, `E 1 (ε₀ · q + p, ε₀ · q + r₁) (ε₀ · q + p, ε₀ · q + r₂) ↔ E 1 (p, r₁) (p, r₂)`;
     - `HasFailParam (ε₀ · q + r₁) (ε₀ · q + r₂) ↔ HasFailParam r₁ r₂`;
     - whenever `HasFailParam` holds, `w1Thresh (ε₀ · q + r₁, ε₀ · q + r₂) = ε₀ · q + w1Thresh (r₁, r₂)`.
   - **Exact `FixedParam` ceiling bound below `ε₀ · ω`** (`not_fixedParam_eps0_mul_of_pos_rem`,
     `lt_eps0_mul_of_fixedParam`):
     for every `q : ℕ` and `0 < r < ε₀`, `¬ FixedParam (ε₀ · q + r) (ε₀ · q)` and every `p` with
     `FixedParam (ε₀ · q + r) p` satisfies `p < ε₀ · q`.

3. **Class II `IsResidualQFreeHardRow` equal-roof discharge & `E 2`/`E 1` projection bounds (`Section 3`):**
   - `reset_keep_of_eq_all`: any row with `∀ i ≤ m, u i = v i` is unconditionally preserved by the
     point-reset `fun z => if z = p then p else h z`.
   - `residualQFreeHardRow_classII_projections`: any strict-roof fixed-interior Class II row
     (`∀ i < m, u i = v i`, `0 < k < m`, `u k = p = v k`, `p < u m < v m`) projects to
     `E 2 (u 0, p, u m) (u 0, p, v m)` and `E 1 (u 0, u m) (u 0, v m)`, forcing
     `¬ ∃ t, IterSucc t (u 0) (u m)` and `u 0 < w1Thresh (u m, v m)` whenever `HasFailParam (u m) (v m)`.

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`) (`Section 4`).**

## Honest scope

This module does **not** prove `S_E = C_E`, does **not** rule out all successor candidates for
`p* = leastFailParam`, and does **not** discharge strict-roof Class II (`u m < v m`) or moving-interior
Class I rows in `ResidualQFreeResetKeepLe`.
-/

namespace LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsQFreeResetReduction
open LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
open LogicUnity.CrossRepo.JointPinsAllRoofThreshAndWidthOne
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
open Ordinal
open scoped Ordinal

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

universe u

/-! ## Section 1: Exact `FixedParam` / `w1Thresh` Downward Transfer & Trap-Tower Descent -/

section FixedParamTransfer

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Exact `FixedParam` downward transfer criterion:**
if `q < d ≤ a` and `FixedParam a q` holds, then `FixedParam d q` holds iff `E 1 (q, d) (q, a)`. -/
theorem fixedParam_iff_E1_of_fixedParam {q d a : Ω}
    (hqd : q < d) (hda : d ≤ a) (hfix : FixedParam a q) :
    FixedParam d q ↔ E 1 (cons q (fun _ => d)) (cons q (fun _ => a)) := by
  constructor
  · intro hd
    exact hd a hda
  · intro hE1 b hdb
    rcases le_total b a with hba | hab
    · have hlow := JointPinsThresholdCeilingTransfer.E_lower_roof hE1
        (by simpa [cons] using hdb) (by simpa [cons] using hba)
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa [cons] using hqd.trans_le hdb)
      refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
      rcases i with _ | i
      · simp [Function.update, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update, cons]
    · exact hE1.comp (hfix b hab)

/-- **Exact `w1Thresh` characterization of downward `FixedParam` transfer:**
when `d ≤ a` has `hfail : HasFailParam d a`, any `q < d` with `FixedParam a q` satisfies
`FixedParam d q ↔ q < w1Thresh hfail`. -/
theorem fixedParam_iff_lt_w1Thresh_of_fixedParam {q d a : Ω}
    (hqd : q < d) (hda : d ≤ a) (hfix : FixedParam a q) (hfail : HasFailParam d a) :
    FixedParam d q ↔ q < w1Thresh hfail :=
  (fixedParam_iff_E1_of_fixedParam hqd hda hfix).trans (E1_iff_lt_w1Thresh hfail)

/-- When `d ≤ a` has `¬ HasFailParam d a`, every `q < d` with `FixedParam a q` transfers
downward to `FixedParam d q`. -/
theorem fixedParam_of_not_hasFailParam {q d a : Ω}
    (hqd : q < d) (hda : d ≤ a) (hfix : FixedParam a q) (hno : ¬ HasFailParam d a) :
    FixedParam d q := by
  refine (fixedParam_iff_E1_of_fixedParam hqd hda hfix).mpr ?_
  by_contra hnot
  exact hno ⟨q, hqd, hnot⟩

/-- `w1Thresh (d, a)` is never a fixed parameter of `d` (whenever `d ≤ a`). -/
theorem not_fixedParam_w1Thresh {d a : Ω} (hda : d ≤ a) (hfail : HasFailParam d a) :
    ¬ FixedParam d (w1Thresh hfail) := fun hfix =>
  w1Thresh_not_E1 hfail (hfix a hda)

/-- Initial-segment downward transfer: if `∀ q < p, FixedParam a q` and `p ≤ d ≤ a`,
then `∀ q < p, FixedParam d q` whenever either `¬ HasFailParam d a` or `p ≤ w1Thresh (d, a)`. -/
theorem forall_fixedParam_of_le_w1Thresh {p d a : Ω}
    (hpd : p ≤ d) (hda : d ≤ a) (hfix : ∀ q < p, FixedParam a q)
    (hthresh : (¬ HasFailParam d a) ∨ ∃ h : HasFailParam d a, p ≤ w1Thresh h) :
    ∀ q < p, FixedParam d q := by
  intro q hqp
  rcases hthresh with hno | ⟨hfail, hle⟩
  · exact fixedParam_of_not_hasFailParam (hqp.trans_le hpd) hda (hfix q hqp) hno
  · exact (fixedParam_iff_lt_w1Thresh_of_fixedParam (hqp.trans_le hpd) hda (hfix q hqp) hfail).mpr
      (hqp.trans_le hle)

/-- `PosCopy` is upward-monotone in the bounding ceiling `a`. -/
theorem posCopy_mono_right {d a p : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hda : d ≤ a) (hf : PosCopy d p F f) : PosCopy a p F f :=
  ⟨hf.1, hf.2.1, fun x hx => (hf.2.2.1 x hx).trans_le hda, hf.2.2.2⟩

/-- **Trap-tower monotonicity:** if `p ≤ d ≤ a`, then `leastTrap (d, p) ≤ leastTrap (a, p)`. -/
theorem leastTrap_le_of_le {p d a : Ω} (hpd : p ≤ d) (hda : d ≤ a) :
    leastTrap hpd ≤ leastTrap (hpd.trans hda) := by
  rcases le_total (leastTrap (hpd.trans hda)) d with hle | hge
  · obtain ⟨hpt, _, W, hpW, hW⟩ := leastTrap_isTrap (hpd.trans hda)
    exact leastTrap_le hpd ⟨hpt, hle, W, hpW, fun f hf => hW f (posCopy_mono_right hda hf)⟩
  · exact (leastTrap_isTrap hpd).2.1.trans hge

/-- **`CanSlideUp` descent below `w1Thresh`:**
if `p < d ≤ a`, every `q < p` is fixed at `a`, `¬ FixedParam a p`, `∃ q₀, q₀ < p`,
`LowerPinBelow d p`, and `∀ q < p, E 1 (q, d) (q, a)`, then `CanSlideUp d p` holds. -/
theorem canSlideUp_descend_of_le_w1Thresh [NoMaxOrder Ω] {p d a : Ω}
    (hpd : p < d) (hda : d ≤ a)
    (hfix : ∀ q < p, FixedParam a q) (hnot : ¬ FixedParam a p)
    (hq₀ : ∃ q₀, q₀ < p) (hlow : LowerPinBelow d p)
    (hE1 : ∀ q < p, E 1 (cons q (fun _ => d)) (cons q (fun _ => a))) :
    CanSlideUp d p := by
  refine canSlideUp_of_lowerPin_and_not_fixedParam ?_ hpd hq₀ hlow
    (not_fixedParam_of_le_of_not_fixedParam hpd hda hnot)
  intro q hqp
  exact (fixedParam_iff_E1_of_fixedParam (hqp.trans hpd) hda (hfix q hqp)).mpr (hE1 q hqp)

/-- Stage-1 `(S_E, p*)` instantiation: for every `d` with `p* < d ≤ S_E`, `¬ FixedParam d p*`
holds unconditionally in ZFC. -/
theorem fixedParam_stageOne_not_at_p (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {d : Ω} (hpd : leastFailParam hreg hgap < d) (hdS : d ≤ (iterCore hreg 1).1) :
    ¬ FixedParam d (leastFailParam hreg hgap) :=
  not_fixedParam_of_le_of_not_fixedParam hpd hdS (leastFailParam_not_fixedParam hreg hgap)

/-- Stage-1 `(S_E, p*)` instantiation: for every `d` with `p* < d ≤ S_E` (including
`d = leastTrap hpa`) and every `q < p*`, `FixedParam d q ↔ E 1 (q, d) (q, S_E)`. -/
theorem fixedParam_stageOne_iff_E1 (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {d q : Ω} (hpd : leastFailParam hreg hgap < d) (hdS : d ≤ (iterCore hreg 1).1)
    (hqp : q < leastFailParam hreg hgap) :
    FixedParam d q ↔
      E 1 (cons q (fun _ => d)) (cons q (fun _ => (iterCore hreg 1).1)) :=
  fixedParam_iff_E1_of_fixedParam (hqp.trans hpd) hdS
    (fixedParam_of_lt_leastFailParam hreg hgap hqp)

end FixedParamTransfer

/-! ## Section 2: Complete Exact ZFC Classification of `E 1`, `HasFailParam`, and `w1Thresh` on `[0, ε₀ · ω]` -/

section Eps0MulOmegaW1Thresh

/-- **Uniform `E 1` classification on the entire square `p < a < b ≤ ε₀ · ω`:**
for ALL `p < a < b ≤ ε₀ · ω` (both `b < ε₀ · ω` and `b = ε₀ · ω`),
`E 1 (p, a) (p, b) ↔ ∃ s, p < s ∧ s ≤ a ∧ Reach s b`. -/
theorem E1_le_eps0_mul_omega_iff {p a b : O}
    (hpa : p < a) (hab : a < b) (hb : b ≤ eps0 * ω) :
    E 1 (cons p (fun _ => a)) (cons p (fun _ => b)) ↔
      ∃ s : O, p < s ∧ s ≤ a ∧ Reach s b := by
  have hsh : Shape 1 (cons p (fun _ => a)) (cons p (fun _ => b)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa [cons] using hpa
    · intro i j hij hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa [cons] using hpa.trans hab
    · intro i hi
      rcases i with _ | i
      · simp [cons]
      · obtain rfl : i = 0 := by omega
        simpa [cons] using hab.le
  rcases hb.eq_or_lt with rfl | hblt
  · rw [E_succ_eps0_mul_omega_iff (k := 0) (by simp [cons])]
    simp only [cons, Nat.le_zero, forall_eq, true_and, hsh, hab.ne, false_or]
    constructor
    · rintro ⟨q, hq, hlt, hle⟩
      exact ⟨eps0 * (q : O), hlt, hle, reach_eps0_mul_omega hq⟩
    · rintro ⟨s, hps, hsa, hR⟩
      rcases (reach_eps0_mul_omega_iff).mp hR with rfl | ⟨q, hq, rfl⟩
      · exact absurd (hsa.trans_lt hab) (lt_irrefl _)
      · exact ⟨q, hq, hps, hsa⟩
  · rw [E_succ_lt_eps0_mul_omega_iff (k := 0) (by simpa [cons] using hblt)]
    simp only [cons, Nat.le_zero, forall_eq, true_and, hsh, hab.ne, false_or]

private lemma eps0_mul_succ_eq (q : ℕ) :
    eps0 * ((q + 1 : ℕ) : O) = eps0 * (q : O) + eps0 := by
  push_cast
  rw [mul_add, mul_one]

private lemma not_reach_crossBlock_of_pos_rem {q₁ : ℕ} {r b : O}
    (hr_pos : (0 : O) < r) (hr_lt : r < eps0)
    (hb_ge : eps0 * ((q₁ + 1 : ℕ) : O) ≤ b) (hb_le : b ≤ eps0 * ω) :
    ¬ Reach (eps0 * (q₁ : O) + r) b := by
  intro hR
  rcases hb_le.eq_or_lt with rfl | hblt
  · rcases reach_eps0_mul_omega_iff.mp hR with heq | ⟨q', _, heq⟩
    · exact (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hr_lt).ne heq
    · have h0 := (eps0_mul_add_eq_iff hr_lt JointPinsEps0MulOmega.eps0_pos).mp (by simpa using heq)
      exact hr_pos.ne' h0.2
  · obtain ⟨q₂, r₂, hr₂, rfl⟩ := lt_eps0_mul_omega_iff.mp hblt
    have hq12 : q₁ < q₂ := by
      by_contra! hle
      have h1 : eps0 * (q₂ : O) + r₂ < eps0 * ((q₂ + 1 : ℕ) : O) := by
        rw [eps0_mul_succ_eq]; exact add_lt_add_right hr₂ _
      have h2 : eps0 * ((q₂ + 1 : ℕ) : O) ≤ eps0 * ((q₁ + 1 : ℕ) : O) :=
        mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right hle 1)) eps0
      exact not_lt_of_ge hb_ge (h1.trans_le h2)
    rw [reach_eps0_mul_add_iff hr_lt hr₂] at hR
    rcases hR with ⟨_, hq20, _⟩ | ⟨_, hqeq, _⟩ | ⟨_, _, hr0⟩
    · omega
    · omega
    · exact hr_pos.ne' hr0

private lemma reach_eps0_mul_of_crossBlock {q₁ : ℕ} {b : O}
    (hq1 : 1 ≤ q₁) (hb_ge : eps0 * ((q₁ + 1 : ℕ) : O) ≤ b) (hb_le : b ≤ eps0 * ω) :
    Reach (eps0 * (q₁ : O)) b := by
  rcases hb_le.eq_or_lt with rfl | hblt
  · exact reach_eps0_mul_omega hq1
  · obtain ⟨q₂, r₂, hr₂, rfl⟩ := lt_eps0_mul_omega_iff.mp hblt
    have hq12 : q₁ ≤ q₂ := by
      by_contra! hlt
      have h1 : eps0 * (q₂ : O) + r₂ < eps0 * ((q₂ + 1 : ℕ) : O) := by
        rw [eps0_mul_succ_eq]; exact add_lt_add_right hr₂ _
      have h2 : eps0 * ((q₂ + 1 : ℕ) : O) ≤ eps0 * ((q₁ + 1 : ℕ) : O) :=
        mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
      exact not_lt_of_ge hb_ge (h1.trans_le h2)
    exact reach_eps0_mul_of_le hq1 hq12 hr₂

/-- **Exact cross-block `HasFailParam` characterization on `[0, ε₀ · ω]`:**
for ALL `q₁ : ℕ`, `r₁ < ε₀`, and `b ≤ ε₀ · ω` with `ε₀ · (q₁ + 1) ≤ b` (covering both
`b = ε₀ · q₂ + r₂` with `q₁ < q₂` and `b = ε₀ · ω`),
`HasFailParam (ε₀ · q₁ + r₁) b ↔ 0 < r₁`. -/
theorem hasFailParam_crossBlock_iff {q₁ : ℕ} {r₁ b : O}
    (hr₁ : r₁ < eps0) (hb_ge : eps0 * ((q₁ + 1 : ℕ) : O) ≤ b) (hb_le : b ≤ eps0 * ω) :
    HasFailParam (eps0 * (q₁ : O) + r₁) b ↔ (0 : O) < r₁ := by
  have hab : eps0 * (q₁ : O) + r₁ < b := by
    have h1 : eps0 * (q₁ : O) + r₁ < eps0 * ((q₁ + 1 : ℕ) : O) := by
      rw [eps0_mul_succ_eq]; exact add_lt_add_right hr₁ _
    exact h1.trans_le hb_ge
  constructor
  · intro ⟨p, hp, hnot⟩
    by_contra hr0
    have hr_eq : r₁ = 0 := le_antisymm (not_lt.mp hr0) zero_le
    subst hr_eq
    simp only [add_zero] at hp hnot hab
    have hq1_pos : 1 ≤ q₁ := by
      by_contra! hq0
      have hq_eq : q₁ = 0 := by omega
      subst hq_eq
      simp only [Nat.cast_zero, mul_zero] at hp
      exact not_lt_zero hp
    exact hnot ((E1_le_eps0_mul_omega_iff hp hab hb_le).mpr
      ⟨eps0 * (q₁ : O), hp, le_rfl, reach_eps0_mul_of_crossBlock hq1_pos hb_ge hb_le⟩)
  · intro hr_pos
    refine ⟨eps0 * (q₁ : O), ?_, ?_⟩
    · simpa using add_lt_add_right hr_pos (eps0 * (q₁ : O))
    · intro hE1
      obtain ⟨s, hps, hsa, hRsb⟩ :=
        (E1_le_eps0_mul_omega_iff (by simpa using add_lt_add_right hr_pos (eps0 * (q₁ : O)))
          hab hb_le).mp hE1
      set d := s - eps0 * (q₁ : O)
      have hs_eq : eps0 * (q₁ : O) + d = s := Ordinal.add_sub_cancel_of_le hps.le
      have hd_pos : (0 : O) < d := by
        rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), add_zero, hs_eq]; exact hps
      have hd_le : d ≤ r₁ := by
        rw [← add_le_add_iff_left (eps0 * (q₁ : O)), hs_eq]; exact hsa
      exact not_reach_crossBlock_of_pos_rem hd_pos (hd_le.trans_lt hr₁) hb_ge hb_le (hs_eq ▸ hRsb)

/-- **Exact cross-block `w1Thresh` value on `[0, ε₀ · ω]`:**
for ALL `q₁ : ℕ`, `0 < r₁ < ε₀`, and `b ≤ ε₀ · ω` with `ε₀ · (q₁ + 1) ≤ b`,
`w1Thresh (ε₀ · q₁ + r₁, b) = ε₀ · q₁` **exactly**. -/
theorem w1Thresh_crossBlock_eq {q₁ : ℕ} {r₁ b : O}
    (hr_pos : (0 : O) < r₁) (hr₁ : r₁ < eps0)
    (hb_ge : eps0 * ((q₁ + 1 : ℕ) : O) ≤ b) (hb_le : b ≤ eps0 * ω)
    (hfail : HasFailParam (eps0 * (q₁ : O) + r₁) b) :
    w1Thresh hfail = eps0 * (q₁ : O) := by
  have hab : eps0 * (q₁ : O) + r₁ < b := by
    have h1 : eps0 * (q₁ : O) + r₁ < eps0 * ((q₁ + 1 : ℕ) : O) := by
      rw [eps0_mul_succ_eq]; exact add_lt_add_right hr₁ _
    exact h1.trans_le hb_ge
  have hlt_a : eps0 * (q₁ : O) < eps0 * (q₁ : O) + r₁ := by
    simpa using add_lt_add_right hr_pos (eps0 * (q₁ : O))
  refine w1Thresh_eq_of_iff hfail (fun p hp => ?_) (fun hE1 => ?_)
  · have hq1_pos : 1 ≤ q₁ := by
      by_contra! hq0
      have hq_eq : q₁ = 0 := by omega
      subst hq_eq
      simp only [Nat.cast_zero, mul_zero] at hp
      exact not_lt_zero hp
    exact (E1_le_eps0_mul_omega_iff (hp.trans hlt_a) hab hb_le).mpr
      ⟨eps0 * (q₁ : O), hp, le_self_add, reach_eps0_mul_of_crossBlock hq1_pos hb_ge hb_le⟩
  · obtain ⟨s, hps, hsa, hRsb⟩ := (E1_le_eps0_mul_omega_iff hlt_a hab hb_le).mp hE1
    set d := s - eps0 * (q₁ : O)
    have hs_eq : eps0 * (q₁ : O) + d = s := Ordinal.add_sub_cancel_of_le hps.le
    have hd_pos : (0 : O) < d := by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), add_zero, hs_eq]; exact hps
    have hd_le : d ≤ r₁ := by
      rw [← add_le_add_iff_left (eps0 * (q₁ : O)), hs_eq]; exact hsa
    exact not_reach_crossBlock_of_pos_rem hd_pos (hd_le.trans_lt hr₁) hb_ge hb_le (hs_eq ▸ hRsb)

/-- **Same-block shift invariance for `E 1` on `[0, ε₀ · ω)`:**
for ALL `q : ℕ`, `p < r₁ < r₂ < ε₀`,
`E 1 (ε₀ · q + p, ε₀ · q + r₁) (ε₀ · q + p, ε₀ · q + r₂) ↔ E 1 (p, r₁) (p, r₂)`. -/
theorem E1_sameBlock_iff (q : ℕ) {p r₁ r₂ : O}
    (hpr₁ : p < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < eps0) :
    E 1 (cons (eps0 * (q : O) + p) (fun _ => eps0 * (q : O) + r₁))
        (cons (eps0 * (q : O) + p) (fun _ => eps0 * (q : O) + r₂)) ↔
    E 1 (cons p (fun _ => r₁)) (cons p (fun _ => r₂)) := by
  have hr₁ : r₁ < eps0 := hr₁₂.trans hr₂
  have hb_le : eps0 * (q : O) + r₂ ≤ eps0 * ω := (eps0_mul_nat_add_lt_eps0_mul_omega q hr₂).le
  have hr₂_le : r₂ ≤ eps0 * ω := (hr₂.trans_le (by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le)).le
  rw [E1_le_eps0_mul_omega_iff (add_lt_add_right hpr₁ _) (add_lt_add_right hr₁₂ _) hb_le,
      E1_le_eps0_mul_omega_iff hpr₁ hr₁₂ hr₂_le]
  constructor
  · rintro ⟨s, hps, hsa, hR⟩
    set s' := s - eps0 * (q : O)
    have hs_eq : eps0 * (q : O) + s' = s :=
      Ordinal.add_sub_cancel_of_le (le_self_add.trans hps.le)
    have hps' : p < s' := by
      rw [← add_lt_add_iff_left (eps0 * (q : O)), hs_eq]; exact hps
    have hs'r₁ : s' ≤ r₁ := by
      rw [← add_le_add_iff_left (eps0 * (q : O)), hs_eq]; exact hsa
    have hs'_lt : s' < eps0 := hs'r₁.trans_lt hr₁
    have hs'_pos : (0 : O) < s' := zero_le.trans_lt hps'
    have hR1 : R1Calculator.PureR1.R1 s' r₂ := by
      rw [← hs_eq, reach_eps0_mul_add_iff hs'_lt hr₂] at hR
      rcases hR with ⟨_, _, h⟩ | ⟨_, _, h0 | h⟩ | ⟨_, hlt, _⟩
      · exact h
      · exact absurd h0 hs'_pos.ne'
      · exact h
      · omega
    refine ⟨s', hps', hs'r₁, ?_⟩
    have hR0 : Reach (eps0 * ((0 : ℕ) : O) + s') (eps0 * ((0 : ℕ) : O) + r₂) := by
      rw [reach_eps0_mul_add_iff hs'_lt hr₂]
      exact Or.inl ⟨rfl, rfl, hR1⟩
    simpa using hR0
  · rintro ⟨s', hps', hs'r₁, hR⟩
    have hs'_lt : s' < eps0 := hs'r₁.trans_lt hr₁
    have hR1 : R1Calculator.PureR1.R1 s' r₂ := by
      have hR0 : Reach (eps0 * ((0 : ℕ) : O) + s') (eps0 * ((0 : ℕ) : O) + r₂) := by
        simpa using hR
      rw [reach_eps0_mul_add_iff hs'_lt hr₂] at hR0
      rcases hR0 with ⟨_, _, h⟩ | ⟨hq0, _, _⟩ | ⟨hq0, _, _⟩
      · exact h
      · omega
      · omega
    refine ⟨eps0 * (q : O) + s', add_lt_add_right hps' _, add_le_add_right hs'r₁ _, ?_⟩
    rw [reach_eps0_mul_add_iff hs'_lt hr₂]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · exact Or.inl ⟨rfl, rfl, hR1⟩
    · exact Or.inr (Or.inl ⟨hq_pos, rfl, Or.inr hR1⟩)

/-- Below `ε₀ · q` (`q ≥ 1`), every parameter works for same-block pairs `(ε₀ · q + r₁, ε₀ · q + r₂)`. -/
theorem E1_sameBlock_below_block {q : ℕ} (hq : 1 ≤ q) {x r₁ r₂ : O}
    (hx : x < eps0 * (q : O)) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < eps0) :
    E 1 (cons x (fun _ => eps0 * (q : O) + r₁))
        (cons x (fun _ => eps0 * (q : O) + r₂)) := by
  have hxa : x < eps0 * (q : O) + r₁ := hx.trans_le le_self_add
  have hab : eps0 * (q : O) + r₁ < eps0 * (q : O) + r₂ := add_lt_add_right hr₁₂ _
  have hb_le : eps0 * (q : O) + r₂ ≤ eps0 * ω := (eps0_mul_nat_add_lt_eps0_mul_omega q hr₂).le
  exact (E1_le_eps0_mul_omega_iff hxa hab hb_le).mpr
    ⟨eps0 * (q : O), hx, le_self_add, reach_eps0_mul_of_le hq le_rfl hr₂⟩

/-- **Same-block shift invariance for `HasFailParam` on `[0, ε₀ · ω)`:**
for ALL `q : ℕ` and `r₁ < r₂ < ε₀`,
`HasFailParam (ε₀ · q + r₁) (ε₀ · q + r₂) ↔ HasFailParam r₁ r₂`. -/
theorem hasFailParam_sameBlock_iff (q : ℕ) {r₁ r₂ : O} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < eps0) :
    HasFailParam (eps0 * (q : O) + r₁) (eps0 * (q : O) + r₂) ↔ HasFailParam r₁ r₂ := by
  constructor
  · rintro ⟨x, hx, hnot⟩
    rcases lt_or_ge x (eps0 * (q : O)) with hlt | hge
    · have hq_pos : 1 ≤ q := by
        by_contra! hq0
        have hq_eq : q = 0 := by omega
        subst hq_eq
        simp only [Nat.cast_zero, mul_zero] at hlt
        exact not_lt_zero hlt
      exact absurd (E1_sameBlock_below_block hq_pos hlt hr₁₂ hr₂) hnot
    · set p := x - eps0 * (q : O)
      have hx_eq : eps0 * (q : O) + p = x := Ordinal.add_sub_cancel_of_le hge
      have hpr₁ : p < r₁ := by
        rw [← add_lt_add_iff_left (eps0 * (q : O)), hx_eq]; exact hx
      exact ⟨p, hpr₁, fun hE => hnot (hx_eq ▸ (E1_sameBlock_iff q hpr₁ hr₁₂ hr₂).mpr hE)⟩
  · rintro ⟨p, hpr₁, hnot⟩
    exact ⟨eps0 * (q : O) + p, add_lt_add_right hpr₁ _,
      fun hE => hnot ((E1_sameBlock_iff q hpr₁ hr₁₂ hr₂).mp hE)⟩

/-- **Exact same-block shift law for `w1Thresh` on `[0, ε₀ · ω)`:**
for ALL `q : ℕ` and `r₁ < r₂ < ε₀`,
`w1Thresh (ε₀ · q + r₁, ε₀ · q + r₂) = ε₀ · q + w1Thresh (r₁, r₂)`. -/
theorem w1Thresh_sameBlock_eq (q : ℕ) {r₁ r₂ : O} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < eps0)
    (hfail : HasFailParam (eps0 * (q : O) + r₁) (eps0 * (q : O) + r₂))
    (hfail₀ : HasFailParam r₁ r₂) :
    w1Thresh hfail = eps0 * (q : O) + w1Thresh hfail₀ := by
  have hwt_lt : w1Thresh hfail₀ < r₁ := w1Thresh_lt_left hfail₀
  refine w1Thresh_eq_of_iff hfail (fun x hx => ?_) (fun hE => ?_)
  · rcases lt_or_ge x (eps0 * (q : O)) with hlt | hge
    · have hq_pos : 1 ≤ q := by
        by_contra! hq0
        have hq_eq : q = 0 := by omega
        subst hq_eq
        simp only [Nat.cast_zero, mul_zero] at hlt
        exact not_lt_zero hlt
      exact E1_sameBlock_below_block hq_pos hlt hr₁₂ hr₂
    · set p := x - eps0 * (q : O)
      have hx_eq : eps0 * (q : O) + p = x := Ordinal.add_sub_cancel_of_le hge
      have hp_lt : p < w1Thresh hfail₀ := by
        rw [← add_lt_add_iff_left (eps0 * (q : O)), hx_eq]; exact hx
      rw [← hx_eq, E1_sameBlock_iff q (hp_lt.trans hwt_lt) hr₁₂ hr₂]
      exact E1_of_lt_w1Thresh hfail₀ hp_lt
  · exact w1Thresh_not_E1 hfail₀ ((E1_sameBlock_iff q hwt_lt hr₁₂ hr₂).mp hE)

/-- **Exact `FixedParam` failure at `ε₀ · q` for every non-multiple `ε₀ · q + r < ε₀ · ω`:**
for every `q : ℕ` and `0 < r < ε₀`, `¬ FixedParam (ε₀ · q + r) (ε₀ · q)` unconditionally in ZFC. -/
theorem not_fixedParam_eps0_mul_of_pos_rem (q : ℕ) {r : O}
    (hr_pos : (0 : O) < r) (hr_lt : r < eps0) :
    ¬ FixedParam (eps0 * (q : O) + r) (eps0 * (q : O)) := by
  have hge : eps0 * ((q + 1 : ℕ) : O) ≤ eps0 * ω := (eps0_mul_nat_lt_eps0_mul_omega (q + 1)).le
  have hfail : HasFailParam (eps0 * (q : O) + r) (eps0 * ω) :=
    (hasFailParam_crossBlock_iff hr_lt hge le_rfl).mpr hr_pos
  have hwt : w1Thresh hfail = eps0 * (q : O) :=
    w1Thresh_crossBlock_eq hr_pos hr_lt hge le_rfl hfail
  intro hfix
  exact not_fixedParam_w1Thresh (eps0_mul_nat_add_lt_eps0_mul_omega q hr_lt).le hfail
    (hwt.symm ▸ hfix)

/-- **Exact `FixedParam` upper bound below `ε₀ · ω`:**
for every `q : ℕ` and `0 < r < ε₀`, every `p` with `FixedParam (ε₀ · q + r) p` satisfies
`p < ε₀ · q`. (In particular, for `0 < a < ε₀`, no ordinal `p` satisfies `FixedParam a p`.) -/
theorem lt_eps0_mul_of_fixedParam {q : ℕ} {r p : O}
    (hr_pos : (0 : O) < r) (hr_lt : r < eps0)
    (hfix : FixedParam (eps0 * (q : O) + r) p) :
    p < eps0 * (q : O) := by
  have hge : eps0 * ((q + 1 : ℕ) : O) ≤ eps0 * ω := (eps0_mul_nat_lt_eps0_mul_omega (q + 1)).le
  have hle : eps0 * (q : O) + r ≤ eps0 * ω := (eps0_mul_nat_add_lt_eps0_mul_omega q hr_lt).le
  have hfail : HasFailParam (eps0 * (q : O) + r) (eps0 * ω) :=
    (hasFailParam_crossBlock_iff hr_lt hge le_rfl).mpr hr_pos
  have hwt : w1Thresh hfail = eps0 * (q : O) :=
    w1Thresh_crossBlock_eq hr_pos hr_lt hge le_rfl hfail
  have hE1 := hfix (eps0 * ω) hle
  rw [← hwt]
  exact (E1_iff_lt_w1Thresh hfail).mp hE1

end Eps0MulOmegaW1Thresh

/-! ## Section 3: Class II `IsResidualQFreeHardRow` Equal-Roof Discharge & `E 2`/`E 1` Projection Bounds -/

section ClassIIHardRows

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Unconditional ZFC `reset_keep` discharge of equal-all rows (`∀ i ≤ m, u i = v i`):**
any row with `∀ i ≤ m, u i = v i` (in particular, any fixed-interior Class II row with `u m = v m`)
is unconditionally preserved by the point-reset `h' := fun z => if z = p then p else h z`. -/
theorem reset_keep_of_eq_all {q p : Ω} (hqp : q ⋖ p)
    {n : ℕ} {x y : ℕ → Ω} {j : ℕ} (hjn : j ≤ n)
    (hxj : x j = q) (hyj : y j = q)
    {F : Finset Ω} {h : Ω → Ω}
    (hqF : q ∈ F) (hpF : p ∈ F)
    (rh : Response (n + 1) x y E E F h) (hmove : p < h p)
    {m : ℕ} {u v : ℕ → Ω} (hRow : E m u v)
    (huvF : ∀ i ≤ m, u i ∈ F ∧ v i ∈ F)
    (heq : ∀ i ≤ m, u i = v i) :
    E m ((fun z => if z = p then p else h z) ∘ u)
        ((fun z => if z = p then p else h z) ∘ v) := by
  have hhq : h q = q := by
    have := rh.pin j (by omega) (by rwa [hyj])
    rwa [hyj, hxj] at this
  have hmono : ∀ a ∈ F, ∀ b ∈ F, a < b →
      (if a = p then p else h a) < (if b = p then p else h b) := by
    intro a ha b hb hab
    by_cases hap : a = p
    · have hbp : b ≠ p := (hap ▸ hab).ne'
      rw [if_pos hap, if_neg hbp]
      exact hmove.trans (rh.mono p hpF b hb (hap ▸ hab))
    · by_cases hbp : b = p
      · rw [if_neg hap, if_pos hbp]
        have haq : a ≤ q := hqp.le_of_lt (hbp ▸ hab)
        rcases haq.eq_or_lt with rfl | hlt
        · rw [hhq]; exact hqp.lt
        · exact (rh.mono a ha q hqF hlt).trans (by rw [hhq]; exact hqp.lt)
      · rw [if_neg hap, if_neg hbp]
        exact rh.mono a ha b hb hab
  have hinc : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ m →
      ((fun z => if z = p then p else h z) ∘ u) i₁ <
      ((fun z => if z = p then p else h z) ∘ u) i₂ := by
    intro i₁ i₂ hi₁₂ hi₂m
    exact hmono (u i₁) (huvF i₁ (by omega)).1 (u i₂) (huvF i₂ hi₂m).1
      (hRow.shape.left i₁ i₂ hi₁₂ hi₂m)
  refine (E.refl hinc).congr (fun _ _ => rfl) (fun i hi => ?_)
  simp only [Function.comp_apply, heq i hi]

/-- **Class II fixed-interior `E 2` & `E 1` projection and infinite-gap bounds:**
every strict-roof Class II row `E m u v` (`∀ i < m, u i = v i`, `0 < k < m`, `u k = p = v k`,
`u m < v m`) projects to `E 2 (u 0, p, u m) (u 0, p, v m)` and `E 1 (u 0, u m) (u 0, v m)`,
forcing `¬ ∃ t, IterSucc t (u 0) (u m)` and `u 0 < w1Thresh (u m, v m)` whenever
`HasFailParam (u m) (v m)`. -/
theorem residualQFreeHardRow_classII_projections {m k : ℕ} {p : Ω} {u v : ℕ → Ω}
    (hRow : E m u v) (hk0 : 0 < k) (hkm : k < m)
    (hfix : ∀ i < m, u i = v i) (huk : u k = p) (hstrict : u m < v m) :
    E 2 (cons (u 0) (cons p (fun _ => u m))) (cons (u 0) (cons p (fun _ => v m))) ∧
    E 1 (cons (u 0) (fun _ => u m)) (cons (u 0) (fun _ => v m)) ∧
    (¬ ∃ t : ℕ, IterSucc t (u 0) (u m)) ∧
    (∀ hfail : HasFailParam (u m) (v m), u 0 < w1Thresh hfail) := by
  have hvk : v k = p := (hfix k hkm).symm.trans huk
  have hu0v0 : u 0 = v 0 := hfix 0 (hk0.trans hkm)
  -- Project to `E 2 (u 0, p, u m) (u 0, p, v m)` via `φ = [0, k, m]`.
  let φ₂ : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then k else m
  have hE2_raw : E 2 (u ∘ φ₂) (v ∘ φ₂) :=
    hRow.restrict (fun i j hij hj => by
      dsimp only [φ₂]
      split_ifs <;> omega) rfl (by simp [φ₂])
  have hE2 : E 2 (cons (u 0) (cons p (fun _ => u m))) (cons (u 0) (cons p (fun _ => v m))) := by
    refine hE2_raw.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | _ | _ | i
      · simp [φ₂, cons]
      · simp [φ₂, cons, huk]
      · simp [φ₂, cons]
      · omega
    · rcases i with _ | _ | _ | i
      · simp [φ₂, cons, hu0v0]
      · simp [φ₂, cons, hvk]
      · simp [φ₂, cons]
      · omega
  -- Project to `E 1 (u 0, u m) (u 0, v m)` via `φ = [0, m]`.
  let φ₁ : ℕ → ℕ := fun i => if i = 0 then 0 else m
  have hE1_raw : E 1 (u ∘ φ₁) (v ∘ φ₁) :=
    hRow.restrict (fun i j hij hj => by
      dsimp only [φ₁]
      split_ifs <;> omega) rfl (by simp [φ₁])
  have hE1 : E 1 (cons (u 0) (fun _ => u m)) (cons (u 0) (fun _ => v m)) := by
    refine hE1_raw.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | _ | i
      · simp [φ₁, cons]
      · simp [φ₁, cons]
      · omega
    · rcases i with _ | _ | i
      · simp [φ₁, cons, hu0v0]
      · simp [φ₁, cons]
      · omega
  have hno_iter : ¬ ∃ t : ℕ, IterSucc t (u 0) (u m) :=
    not_iterSucc_of_E1 hstrict hE1
  have hlt_wt : ∀ hfail : HasFailParam (u m) (v m), u 0 < w1Thresh hfail := fun hfail =>
    (E1_iff_lt_w1Thresh hfail).mp hE1
  exact ⟨hE2, hE1, hno_iter, hlt_wt⟩

end ClassIIHardRows

/-! ## Section 4: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1Checks

private def nW : ONote := ONote.omega
private def nW2 : ONote := ONote.oadd 1 2 0        -- `ω · 2`
private def nW2p1 : ONote := ONote.oadd 1 2 1      -- `ω · 2 + 1`
private def nW2p2 : ONote := ONote.oadd 1 2 2      -- `ω · 2 + 2`
private def nWsqW : ONote := ONote.oadd 2 1 nW     -- `ω^2 + ω`
private def nWsqWp1 : ONote := ONote.oadd 2 1 (ONote.oadd 1 1 1) -- `ω^2 + ω + 1`
private def nWsqWp2 : ONote := ONote.oadd 2 1 (ONote.oadd 1 1 2) -- `ω^2 + ω + 2`

/-- Concrete `< ε₀` `R1Calculator` checks illustrating same-block `PureR1` cutoffs
(`endpoint (ω · 2) = ω · 2 + 1`, `endpoint (ω^2 + ω) = ω^2 + ω + 1`, and
`intervalCheck` cutoffs immediately past `+ 1`). -/
theorem r1calc_sameBlock_cutoff_checks :
    R1Calculator.endpoint nW2 = nW2p1 ∧
    R1Calculator.intervalCheck ⟨nW2, by decide⟩ ⟨nW2p1, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nW2, by decide⟩ ⟨nW2p2, by decide⟩ = false ∧
    R1Calculator.endpoint nWsqW = nWsqWp1 ∧
    R1Calculator.intervalCheck ⟨nWsqW, by decide⟩ ⟨nWsqWp1, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nWsqW, by decide⟩ ⟨nWsqWp2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega

#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.fixedParam_iff_E1_of_fixedParam
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.fixedParam_iff_lt_w1Thresh_of_fixedParam
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.fixedParam_of_not_hasFailParam
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.not_fixedParam_w1Thresh
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.forall_fixedParam_of_le_w1Thresh
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.posCopy_mono_right
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.leastTrap_le_of_le
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.canSlideUp_descend_of_le_w1Thresh
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.fixedParam_stageOne_not_at_p
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.fixedParam_stageOne_iff_E1
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.E1_le_eps0_mul_omega_iff
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.hasFailParam_crossBlock_iff
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.w1Thresh_crossBlock_eq
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.E1_sameBlock_iff
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.E1_sameBlock_below_block
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.hasFailParam_sameBlock_iff
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.w1Thresh_sameBlock_eq
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.not_fixedParam_eps0_mul_of_pos_rem
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.lt_eps0_mul_of_fixedParam
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.reset_keep_of_eq_all
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.residualQFreeHardRow_classII_projections
#print axioms LogicUnity.CrossRepo.JointPinsW1ThreshTransferAndEps0MulOmega.r1calc_sameBlock_cutoff_checks
