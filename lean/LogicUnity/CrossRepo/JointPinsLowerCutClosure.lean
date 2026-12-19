import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsOpusLowerToRestart
import LogicUnity.CrossRepo.JointPinsOpusRestart
import LogicUnity.CrossRepo.JointPinsEps0MulOmega

/-!
# JOINTPINS (`E`-Side): General Limit-Closure Algebra for `RelCut`/`LowerCut` and First Moving-Pin `LowerCut`/`RelCut` Above `ε₀`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side, after `A-R1604`).

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `PLAll`) and compile standalone against the unmodified repository.

## Main results

1. **General ZFC Limit-Closure Algebra (`Section 1: LimitClosureAlgebra`, any `[LinearOrder Ω] [WellFoundedLT Ω]`):**
   - `relCut_of_cofinal`: if `RelCut` cuts are cofinal below `D` (with `B ≤ D`), then `RelCut D`.
   - `noCross_of_cofinal`: if `NoCross` cuts are cofinal below `D`, then `NoCross D`.
   - `pinnedDownIn_of_cofinal`, `lowerBelow_of_cofinal`, `lowerCut_of_cofinal`: `PinnedDownIn`,
     `LowerBelow`, and `LowerCut` are closed under cofinal limits.
   - `noCross_of_pinnedDownIn`: `PinnedDownIn B → NoCross B`.
   - `stageOne_eq_coreLimit_of_cofinal_relCut_bare` and `stageOne_eq_coreLimit_of_cofinal_lowerCut`:
     cofinal `RelCut`s (or `LowerCut`s) below `S_E` — with **no** `NoCross` or `LimitOfTops`
     hypotheses on the cuts, so successor cuts like `ε₀ · ω + 3` qualify — imply `RelCut S_E`
     (resp. `LowerCut S_E`) and `S_E = C_E`.

2. **Exact ZFC Row Structure at Roofs `ε₀ · ω + 1` and `ε₀ · ω + 2` (`Section 2: BeyondEps0MulOmega`):**
   - `E_eq_of_y_le_eps0_mul_omega`: all-roof interior no-move through `y i ≤ ε₀ · ω`.
   - `shiftRow_prefix_eps0_mul_omega`: for any fixed prefix `< ε₀ · ω`,
     `E (k + 1) (p₀, …, p_{k-1}, ε₀ · ω, x_{k+1}) (p₀, …, p_{k-1}, ε₀ · ω + 1, ε₀ · ω + 2)`
     holds in ZFC for `x_{k+1} ∈ {ε₀ · ω + 1, ε₀ · ω + 2}`.
   - `eps0_mul_omega_le_x_of_y_eq_add_one`: for any `E m u v` and `i < m` with
     `v i = ε₀ · ω + 1`, necessarily `ε₀ · ω ≤ u i` (so `u i ∈ {ε₀ · ω, ε₀ · ω + 1}`).

3. **First Moving-Pin `LowerCut` and `RelCut` Strictly Above `ε₀` (`Sections 3–4`):**
   - `pinnedDownIn_eps0_mul_omega_add_three : PinnedDownIn (eps0 * ω + 3)`
   - `lowerBelow_eps0_mul_omega_add_three : LowerBelow (eps0 * ω + 3)`
   - `lowerCut_eps0_mul_omega_add_three : LowerCut (eps0 * ω + 3)`
   - `relCut_eps0_mul_omega_add_three : RelCut (eps0 * ω + 3)`
   - `lowerCut_strictly_wider_than_cutLowerData`: unconditional ZFC separation
     `∃ B : Ordinal.{0}, LowerCut B ∧ ¬ JointPinsCutPrefixLowering.CutLowerData B` at `B = ε₀ · ω + 3`.
   - `stageOne_E1_coreLimit_of_lt_eps0_mul_omega_add_three`: unconditional ZFC stage-1 parameter
     closure `∀ p < ε₀ · ω + 3, E 1 (p, S_E) (p, C_E)`, extending past the first moving-pin
     hard wall `ε₀ · ω + 2`.
-/

namespace LogicUnity.CrossRepo.JointPinsLowerCutClosure

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsOpusLowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerToRestart
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure hiding replacePrefix
open LogicUnity.CrossRepo.JointPinsEps0MulOmega hiding eps0_pos
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### Section 1: General ZFC Limit-Closure Algebra (`RelCut`, `LowerCut`, `NoCross`) -/

section LimitClosureAlgebra

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `RelCut` is closed under cofinal limits: if for every `w < D` there is a `RelCut` cut `B`
with `w < B ≤ D`, then `RelCut D` holds. -/
theorem relCut_of_cofinal {D : Ω}
    (hcof : ∀ w < D, ∃ B : Ω, w < B ∧ B ≤ D ∧ RelCut B) : RelCut D := by
  classical
  intro n x y hE s hsn hlow hys
  refine ⟨fun i hi => ?_, fun w hw hwD => ?_⟩
  · obtain ⟨B, hyiB, hBD, hB⟩ := hcof (y i) (hlow i hi)
    have hex : ∃ t : ℕ, B ≤ y t := ⟨s, hBD.trans hys⟩
    let t : ℕ := Nat.find hex
    have ht_le_s : t ≤ s := Nat.find_min' hex (hBD.trans hys)
    have ht_le_n : t ≤ n := ht_le_s.trans hsn
    have hlt_t : ∀ j < t, y j < B := fun j hj => not_le.mp (Nat.find_min hex hj)
    have hB_yt : B ≤ y t := Nat.find_spec hex
    have hit : i < t := by
      by_contra hge
      have hti : t ≤ i := not_lt.mp hge
      have hyt_le_yi : y t ≤ y i :=
        hti.eq_or_lt.elim (fun h => h ▸ le_rfl)
          (fun h => (hE.shape.right t i h (hi.le.trans hsn)).le)
      exact not_lt_of_ge (hB_yt.trans hyt_le_yi) hyiB
    exact (hB n x y hE t ht_le_n hlt_t hB_yt).1 i hit
  · obtain ⟨B, hwB, hBD, hB⟩ := hcof w hwD
    have hlowB : ∀ i < s, y i < B := fun i hi => (hw i hi).trans hwB
    have hBys : B ≤ y s := hBD.trans hys
    exact (hB n x y hE s hsn hlowB hBys).2 w hw hwB

/-- `NoCross` is closed under cofinal limits. -/
theorem noCross_of_cofinal {D : Ω}
    (hcof : ∀ w < D, ∃ B : Ω, w < B ∧ B ≤ D ∧ NoCross B) : NoCross D := by
  intro n x y hE i hi hxD
  obtain ⟨B, hxB, hBD, hB⟩ := hcof (x i) hxD
  exact (hB n x y hE i hi hxB).trans_le hBD

/-- `PinnedDownIn` is closed under cofinal limits. -/
theorem pinnedDownIn_of_cofinal {D : Ω}
    (hcof : ∀ w < D, ∃ B : Ω, w < B ∧ B ≤ D ∧ PinnedDownIn B) : PinnedDownIn D := by
  intro a haD
  obtain ⟨B, haB, hBD, hB⟩ := hcof a haD
  exact (hB a haB).mono hBD

/-- `LowerBelow` is closed under cofinal limits. -/
theorem lowerBelow_of_cofinal {D : Ω}
    (hcof : ∀ w < D, ∃ B : Ω, w < B ∧ B ≤ D ∧ LowerBelow B) : LowerBelow D := by
  intro n x y hE hynD r hr hfix q hqmono _ hqle
  obtain ⟨B, hynB, _, hB⟩ := hcof (y n) hynD
  have hqB : ∀ i < r, q i < B := by
    intro i hi
    have hle1 : q i ≤ x i := hqle i hi
    have hle2 : x i ≤ y n := by
      have hin : i ≤ n := hi.le.trans hr
      rcases hin.eq_or_lt with rfl | hlt
      · exact hE.shape.le i le_rfl
      · exact (hE.shape.le i hin).trans (hE.shape.right i n hlt le_rfl).le
    exact (hle1.trans hle2).trans_lt hynB
  exact hB n x y hE hynB r hr hfix q hqmono hqB hqle

/-- `LowerCut` is closed under cofinal limits. -/
theorem lowerCut_of_cofinal {D : Ω}
    (hcof : ∀ w < D, ∃ B : Ω, w < B ∧ B ≤ D ∧ LowerCut B) : LowerCut D :=
  LowerCut.mk'
    (pinnedDownIn_of_cofinal fun w hw => let ⟨B, hwB, hBD, hB⟩ := hcof w hw; ⟨B, hwB, hBD, hB.pinnedDownIn⟩)
    (lowerBelow_of_cofinal fun w hw => let ⟨B, hwB, hBD, hB⟩ := hcof w hw; ⟨B, hwB, hBD, hB.lowerBelow'⟩)

/-- Every `PinnedDownIn` cut satisfies `NoCross`. -/
theorem noCross_of_pinnedDownIn {B : Ω} (hpd : PinnedDownIn B) : NoCross B := by
  intro n x y hE i hi hxB
  by_contra hge
  have hByi : B ≤ y i := not_lt.mp hge
  have hByn : B ≤ y n :=
    hi.eq_or_lt.elim (fun h => h ▸ hByi) (fun h => hByi.trans (hE.shape.right i n h le_rfl).le)
  rcases hi.eq_or_lt with rfl | hilt
  · exact not_lt_of_ge (cut_le_left_top_of_pinnedDownIn hpd hE hByn) hxB
  · exact lt_irrefl (x i)
      (lt_of_pinnedBelowIn hE hilt (hxB.trans_le hByi) ((hpd (x i) hxB).mono hByn))

/-- Cofinal `RelCut`s below `S_E` (with no `NoCross` or `LimitOfTops` hypotheses) give `RelCut S_E`. -/
theorem relCut_stageOne_of_cofinal_relCut (hreg : OmegaRegular Ω)
    (hcof : ∀ w < (iterCore hreg 1).1, ∃ B : Ω, w < B ∧ B ≤ (iterCore hreg 1).1 ∧ RelCut B) :
    RelCut (iterCore hreg 1).1 :=
  relCut_of_cofinal hcof

/-- **Bare cofinal-`RelCut` criterion for `S_E = C_E`:**
if `RelCut` cuts (including successor cuts) are cofinal below `S_E`, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_cofinal_relCut_bare (hreg : OmegaRegular Ω)
    (hcof : ∀ w < (iterCore hreg 1).1, ∃ B : Ω, w < B ∧ B ≤ (iterCore hreg 1).1 ∧ RelCut B) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  stageOne_eq_coreLimit_of_relCut hreg (relCut_of_cofinal hcof)

/-- Cofinal `LowerCut`s below `S_E` give `LowerCut S_E`. -/
theorem lowerCut_stageOne_of_cofinal_lowerCut (hreg : OmegaRegular Ω)
    (hcof : ∀ w < (iterCore hreg 1).1, ∃ B : Ω, w < B ∧ B ≤ (iterCore hreg 1).1 ∧ LowerCut B) :
    LowerCut (iterCore hreg 1).1 :=
  lowerCut_of_cofinal hcof

/-- **Bare cofinal-`LowerCut` criterion for `S_E = C_E`:**
if `LowerCut` cuts are cofinal below `S_E`, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_cofinal_lowerCut (hreg : OmegaRegular Ω)
    (hcof : ∀ w < (iterCore hreg 1).1, ∃ B : Ω, w < B ∧ B ≤ (iterCore hreg 1).1 ∧ LowerCut B) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  stageOne_eq_coreLimit_of_lowerCut hreg (lowerCut_of_cofinal hcof)

end LimitClosureAlgebra

/-! ### Section 2: Exact ZFC Row Structure at Roofs `ε₀ · ω + 1` and `ε₀ · ω + 2` -/

section BeyondEps0MulOmega

private abbrev O := Ordinal.{0}

private lemma add_two_eq (a : O) : a + 2 = a + 1 + 1 := by
  rw [show (2 : O) = 1 + 1 by norm_num, add_assoc]

private lemma add_three_eq (a : O) : a + 3 = a + 2 + 1 := by
  rw [show (3 : O) = 2 + 1 by norm_num, add_assoc]

private lemma pureR1_zero_right_eq' {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

/-- Generalized multiple-pushing lemma: if `f` preserves `<` and `Reach` on `F`,
`f v_target = u_target < ε₀ · ω` with `ε₀ · q ≤ u_target`, and every `ε₀ · j` (`1 ≤ j ≤ q`)
is in `F` and reaches `v_target`, then `ε₀ · j ≤ f (ε₀ · j)` for all `1 ≤ j ≤ q`. -/
private lemma push_multiples_ge_general
    {F : Finset O} {f : O → O}
    (hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q : ℕ} (hq : 1 ≤ q) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hu_lt : u_target < eps0 * ω)
    (hu_ge : eps0 * (q : O) ≤ u_target) (hfu : f v_target = u_target)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F)
    (hR_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → Reach (eps0 * (j : O)) v_target) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
  obtain ⟨qu, ru, hru_lt, hu_eq⟩ := lt_eps0_mul_omega_iff.mp hu_lt
  have hq_le_qu : q ≤ qu := by
    have hle := hu_ge
    rw [hu_eq, ← add_zero (eps0 * (q : O))] at hle
    rcases (eps0_mul_add_le_iff eps0_pos hru_lt).mp hle with hlt | ⟨rfl, _⟩
    · exact hlt.le
    · exact le_rfl
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hRf : Reach (f (eps0 * ((1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul 1 le_rfl hq) _ hv_mem (hR_mul 1 le_rfl hq)
      have hu_ge_eps0 : eps0 ≤ u_target := by
        have h1 : eps0 * ((1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr hq) eps0
        simpa using h1.trans hu_ge
      simpa using cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRf hu_ge_eps0
    · have hprev : eps0 * (j : O) ≤ f (eps0 * (j : O)) := ihj hjpos (by omega)
      have hlt_step : f (eps0 * (j : O)) < f (eps0 * ((j + 1 : ℕ) : O)) := by
        refine hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq) ?_
        exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : eps0 * (j : O) < f (eps0 * ((j + 1 : ℕ) : O)) := hprev.trans_lt hlt_step
      have hsub_lt : f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O) < eps0 := by
        have h1 : eps0 * (j : O) + (f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)) <
            eps0 * (j : O) + eps0 := by
          rw [Ordinal.add_sub_cancel_of_le hge_j.le]
          have hmul : eps0 * (j : O) + eps0 = eps0 * ((j + 1 : ℕ) : O) := by
            push_cast; rw [mul_add, mul_one]
          rwa [hmul]
        exact (add_lt_add_iff_left _).mp h1
      set s : O := f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)
      have hs_eq : f (eps0 * ((j + 1 : ℕ) : O)) = eps0 * (j : O) + s :=
        (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : (0 : O) < s := by
        by_contra! hs0
        have hs_zero : s = 0 := le_antisymm hs0 zero_le
        rw [hs_eq, hs_zero, add_zero] at hge_j
        exact lt_irrefl _ hge_j
      have hRf_next : Reach (f (eps0 * ((j + 1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem (hR_mul (j + 1) (by omega) hjq)
      have hspec : ReachSpec (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) := by
        rw [← hs_eq, ← hu_eq]
        exact (reach_lt_eps0_mul_omega_iff hu_lt).mp hRf_next
      rcases (reachSpec_iff hsub_lt hru_lt).mp hspec with ⟨hj0, _, _⟩ | ⟨_, hjeq, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

/-- Helper: if `E m u v`, `i < m`, `u i < ε₀ · ω`, `u i < v i`, every `ε₀ · q₁ + x < v i`
(`x < ε₀`, where `u i = ε₀ · q₁ + r₁`), and `Reach (ε₀ · j) (v i)` for all `1 ≤ j ≤ q₁`,
then we derive `False`. -/
private lemma false_of_all_block_lt_target {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) {q₁ : ℕ} (hq1_pos : 1 ≤ q₁) {r₁ : O} (hr₁ : r₁ < eps0)
    (hu_eq : u i = eps0 * (q₁ : O) + r₁) (hlt_uv : u i < v i)
    (hall_lt : ∀ x < eps0, eps0 * (q₁ : O) + x < v i)
    (hR_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → Reach (eps0 * (j : O)) (v i)) : False := by
  classical
  have hr1s_lt : r₁ + 1 < eps0 := by
    rw [← omega_opow_eps0]
    exact Ordinal.isPrincipal_add_omega0_opow eps0
      (by simpa [omega_opow_eps0] using hr₁)
      (by
        have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
        simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
  let c : O := omegaTower (n + 1)
  have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
  have hr1s_c : r₁ + 1 < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
  have hend : ∀ s ≤ r₁ + 1, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
    intro s hs rn hrn
    have hs_lt : rn.repr < ω ^ omegaTower n := by
      rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
    change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
    exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
  obtain ⟨U, hUc, hr1sU, hU⟩ := exists_isominimal_below hr1s_c hc_lt hend
  let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
  let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => eps0 * (q₁ : O) + x))
  have hlowF : ∀ p ∈ F, p < v m := by
    intro p hp
    have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hvi_lt
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
        have hle : eps0 * (j : O) ≤ u i :=
          (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans (hu_eq ▸ le_self_add)
        exact (hle.trans_lt hlt_uv).trans hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
  obtain ⟨f, rf⟩ := hE.respond F hlowF
  have hviF : v i ∈ F := Finset.mem_insert_self _ _
  have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
  have hF_U : ∀ x ∈ U, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
  have hu_lt_omega : u i < eps0 * ω := hu_eq ▸ eps0_mul_nat_add_lt_eps0_mul_omega q₁ hr₁
  have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
    push_multiples_ge_general rf.mono
      (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
      hq1_pos hviF hu_lt_omega (hu_eq ▸ le_self_add) hf_vi hF_mul hR_mul q₁ hq1_pos le_rfl
  have hf_U_range : ∀ x ∈ U, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
      f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
    intro x hx
    have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
      · simpa [← h0] using hf_q1
      · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
          (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
    have hlt : f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
      rw [← hu_eq, ← hf_vi]
      exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
    exact ⟨hge, hlt⟩
  let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
  have hg_add : ∀ x ∈ U, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
    Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
  have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
    have h := (hf_U_range x hx).2
    rw [← hg_add x hx] at h
    exact (add_lt_add_iff_left _).mp h
  have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
    rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
    exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
  have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
    intro x hx y hy hRxy
    rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
    · have hy0 : y = 0 := pureR1_zero_right_eq' (hx0 ▸ hRxy)
      rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
    · have hylt : eps0 * (q₁ : O) + y < eps0 * ω :=
        eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hUc y hy).trans hc_lt)
      have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
        rw [reach_lt_eps0_mul_omega_iff hylt,
          reachSpec_iff ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt)]
        exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
      have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
        rw [hg_add x hx, hg_add y hy]
        exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
          hRxy_E (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
      have hgy_lt : eps0 * (q₁ : O) + g y < eps0 * ω :=
        eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hg_lt_r1 y hy).trans hr₁)
      have hgx_pos : (0 : O) < g x := by
        have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
          rw [hg_add x hx]
          exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
        exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
      have hspec := (reach_lt_eps0_mul_omega_iff hgy_lt).mp hRf
      rcases (reachSpec_iff ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁)).mp hspec with
        ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
      · omega
      · exact absurd hgx0 hgx_pos.ne'
      · exact hR
      · omega
  have hle := hU g hg_mono hg_keep
  have hlt := hg_lt_r1 (r₁ + 1) hr1sU
  exact not_lt_of_ge hle (hlt.trans (lt_add_one r₁))

/-- **All-roof interior no-move through `y i ≤ ε₀ · ω`:**
for ANY `E m u v` (of arbitrary roof `v m`) and any `i < m`, if `v i ≤ ε₀ · ω` then `u i = v i`. -/
theorem E_eq_of_y_le_eps0_mul_omega {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi : v i ≤ eps0 * ω) : u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hu_ge_eps0 : eps0 ≤ u i := by
    by_contra! hlt
    exact hne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
  obtain ⟨q₁, r₁, hr₁, hu_eq⟩ := lt_eps0_mul_omega_iff.mp (hlt_uv.trans_le hvi)
  have hq1_pos : 1 ≤ q₁ := by
    by_contra! hq0
    have hq_zero : q₁ = 0 := by omega
    rw [hu_eq, hq_zero] at hu_ge_eps0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hu_ge_eps0
    exact not_lt_of_ge hu_ge_eps0 hr₁
  have hR_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → Reach (eps0 * (j : O)) (v i) := by
    intro j hj1 hjq
    rcases hvi.eq_or_lt with hvi_eq | hvi_lt
    · exact hvi_eq ▸ reach_eps0_mul_omega hj1
    · obtain ⟨qv, rv, hrv, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hvi_lt
      have hq1_le_qv : q₁ ≤ qv := by
        have hle : eps0 * (q₁ : O) + r₁ ≤ eps0 * (qv : O) + rv := hu_eq ▸ hv_eq ▸ hlt_uv.le
        rcases (eps0_mul_add_le_iff hr₁ hrv).mp hle with hlt | ⟨rfl, _⟩
        · exact hlt.le
        · exact le_rfl
      exact hv_eq ▸ reach_eps0_mul_of_le hj1 (hjq.trans hq1_le_qv) hrv
  have hsplit : (∀ x < eps0, eps0 * (q₁ : O) + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = eps0 * (q₁ : O) + r₂ := by
    rcases hvi.eq_or_lt with hvi_eq | hvi_lt
    · left; intro x hx; rw [hvi_eq]; exact eps0_mul_nat_add_lt_eps0_mul_omega q₁ hx
    · obtain ⟨q₂, r₂, hr₂, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hvi_lt
      rw [hu_eq, hv_eq] at hlt_uv
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt_uv with hq_lt | ⟨rfl, hr_lt⟩
      · left; intro x hx; rw [hv_eq]; exact (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · exact false_of_all_block_lt_target hE hi hq1_pos hr₁ hu_eq hlt_uv hall_lt hR_mul
  · obtain ⟨G, hGle, hr2G, hG⟩ := not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := Mset ∪ G.image (fun x => eps0 * (q₁ : O) + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
        have hle : eps0 * (j : O) ≤ v i :=
          (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans (hv_eq ▸ le_self_add)
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact ((add_le_add_right (hGle x hx) _).trans_eq hv_eq.symm).trans_lt hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hF_G : ∀ x ∈ G, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hu_lt_omega : u i < eps0 * ω := hu_eq ▸ eps0_mul_nat_add_lt_eps0_mul_omega q₁ hr₁
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge_general rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hu_lt_omega (hu_eq ▸ le_self_add) hf_vi hF_mul hR_mul q₁ hq1_pos le_rfl
    have hf_G_range : ∀ x ∈ G, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
        f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
      intro x hx
      have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
      have hle : f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF
            (hv_eq ▸ add_lt_add_right hlt (eps0 * (q₁ : O)))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
    have hg_add : ∀ x ∈ G, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2
      rw [← hg_add x hx] at h
      exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq' (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hylt : eps0 * (q₁ : O) + y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hGle y hy).trans_lt hr₂)
        have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
          rw [reach_lt_eps0_mul_omega_iff hylt,
            reachSpec_iff ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂)]
          exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
        have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
            hRxy_E (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgy_lt : eps0 * (q₁ : O) + g y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hg_le_r1 y hy).trans_lt hr₁)
        have hgx_pos : (0 : O) < g x := by
          have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
          exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
        have hspec := (reach_lt_eps0_mul_omega_iff hgy_lt).mp hRf
        rcases (reachSpec_iff ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁)).mp hspec with
          ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd hgx0 hgx_pos.ne'
        · exact hR
        · omega
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (eps0 * (q₁ : O))).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- Lowering the roof of any `E m u v` to `c ∈ [u m, v m]` strictly above all `v i` (`i < m`). -/
private lemma E_lower_roof {m : ℕ} {u v : ℕ → O} (hE : E m u v) {c : O}
    (huc : u m ≤ c) (hcv : c ≤ v m) (hvc : ∀ i < m, v i < c) :
    E m u (fun i => if i = m then c else v i) := by
  refine unfold_E.mpr ⟨⟨hE.shape.left, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hjlt
    · simp only [if_neg hij.ne, ↓reduceIte]; exact hvc i hij
    · simp only [if_neg (hij.trans hjlt).ne, if_neg hjlt.ne]; exact hE.shape.right i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | hilt
    · simp only [↓reduceIte]; exact huc
    · simp only [if_neg hilt.ne]; exact hE.shape.le i hi
  · have hlow' : ∀ p ∈ F, p < c := by simpa using hlow
    obtain ⟨f, rf⟩ := hE.respond F (fun p hp => (hlow' p hp).trans_le hcv)
    refine ⟨f, rf.mono, rf.fix, ?_, rf.bound, rf.keep⟩
    intro i hi hmem
    have hne : i ≠ m := by
      intro h; subst h; simp only [↓reduceIte] at hmem; exact lt_irrefl c (hlow' c hmem)
    simp only [if_neg hne] at hmem ⊢
    exact rf.pin i hi hmem

/-- **Generalized moving-pin row at roof `ε₀ · ω + 2` with arbitrary fixed prefix `< ε₀ · ω`:**
for any `k` and `x, y : ℕ → O` with `Shape (k + 1) x y`, fixed prefix `< ε₀ · ω` below `k`,
`x k = ε₀ · ω`, `y k = ε₀ · ω + 1`, `ε₀ · ω + 1 ≤ x (k + 1)`, and `y (k + 1) = ε₀ · ω + 2`,
`E (k + 1) x y` holds unconditionally in ZFC. -/
theorem shiftRow_prefix_eps0_mul_omega {k : ℕ} {x y : ℕ → O}
    (hsh : Shape (k + 1) x y)
    (hfix : ∀ i < k, x i = y i) (hlow_pre : ∀ i < k, y i < eps0 * ω)
    (hxk : x k = eps0 * ω) (hyk : y k = eps0 * ω + 1)
    (hxtop : eps0 * ω + 1 ≤ x (k + 1)) (hytop : y (k + 1) = eps0 * ω + 2) :
    E (k + 1) x y := by
  classical
  have hlt01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hN : ∃ N : ℕ, 1 ≤ N ∧ ∀ p ∈ F, p < eps0 * ω → p < eps0 * (N : O) := by
    let S : Finset O := F.filter (fun p => p < eps0 * ω)
    by_cases hSne : S.Nonempty
    · have hmax : S.max' hSne < eps0 * ω := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      obtain ⟨q, r, hr, hmax_eq⟩ := lt_eps0_mul_omega_iff.mp hmax
      refine ⟨q + 1, by omega, fun p hp hplt => ?_⟩
      have hp_le : p ≤ S.max' hSne := S.le_max' p (Finset.mem_filter.mpr ⟨hp, hplt⟩)
      have hmax_lt : S.max' hSne < eps0 * ((q + 1 : ℕ) : O) := by
        rw [hmax_eq, ← add_zero (eps0 * ((q + 1 : ℕ) : O))]
        exact (eps0_mul_add_lt_iff hr eps0_pos).mpr (Or.inl (Nat.lt_succ_self q))
      exact hp_le.trans_lt hmax_lt
    · exact ⟨1, le_rfl, fun p hp hplt => (hSne ⟨p, Finset.mem_filter.mpr ⟨hp, hplt⟩⟩).elim⟩
  obtain ⟨N, hN1, hN_bound⟩ := hN
  have hN_lt_omega : eps0 * (N : O) < eps0 * ω := eps0_mul_nat_lt_eps0_mul_omega N
  let f : O → O := fun p =>
    if p < eps0 * ω then p
    else if p = eps0 * ω then eps0 * (N : O)
    else eps0 * ω
  have hf_le_omega_add1 : ∀ p ∈ F, p ≤ eps0 * ω + 1 := fun p hp => by
    have h := hlow p hp
    rw [hytop, add_two_eq] at h
    exact Order.le_of_lt_add_one h
  have hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hb1 : b < eps0 * ω
    · have ha1 : a < eps0 * ω := hab.trans hb1
      simpa [f, ha1, hb1] using hab
    · by_cases hb2 : b = eps0 * ω
      · have ha1 : a < eps0 * ω := hb2 ▸ hab
        simp only [f, if_pos ha1, if_neg hb1, if_pos hb2]
        exact hN_bound a ha ha1
      · have hb_eq : b = eps0 * ω + 1 :=
          le_antisymm (hf_le_omega_add1 b hb)
            (Order.add_one_le_of_lt ((not_lt.mp hb1).lt_of_ne' hb2))
        simp only [f, if_neg hb1, if_neg hb2]
        by_cases ha1 : a < eps0 * ω
        · simp only [if_pos ha1]; exact ha1
        · have ha2 : a = eps0 * ω := by
            have h1 : eps0 * ω ≤ a := not_lt.mp ha1
            have h2 : a < eps0 * ω + 1 := hb_eq ▸ hab
            exact le_antisymm (Order.le_of_lt_add_one h2) h1
          simp only [if_neg ha1, if_pos ha2]; exact hN_lt_omega
  have hx0_le : x 0 ≤ eps0 * ω := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hxk.le
    · exact (hfix 0 hkpos ▸ hlow_pre 0 hkpos).le
  refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
  · intro p _ hplt
    simp [f, hplt.trans_le hx0_le]
  · intro i hi hmem
    rcases (Nat.lt_or_eq_of_le hi) with hilt | rfl
    · rcases (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hilt)) with hik | rfl
      · simp [f, hlow_pre i hik, hfix i hik]
      · simp [f, hyk, hxk, if_neg (not_lt_of_ge hlt01.le)]
    · exact absurd (hlow _ hmem) (lt_irrefl _)
  · intro p _
    have hlt : f p < eps0 * ω + 1 := by
      dsimp only [f]
      split_ifs with hp1 hp2
      · exact hp1.trans hlt01
      · exact hN_lt_omega.trans hlt01
      · exact hlt01
    exact hlt.trans_le hxtop
  · intro m u v hE hin
    have hvm_le : v m ≤ eps0 * ω + 1 := hf_le_omega_add1 (v m) (hin m le_rfl).2
    have hsh_f : Shape m (f ∘ u) (f ∘ v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hj
        exact hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1 (hE.shape.left i j hij hj)
      · intro i j hij hj
        exact hf_mono _ (hin i (hij.le.trans hj)).2 _ (hin j hj).2 (hE.shape.right i j hij hj)
      · intro i hi
        rcases (hE.shape.le i hi).eq_or_lt with heq | hlt
        · simp [Function.comp, heq]
        · exact (hf_mono _ (hin i hi).1 _ (hin i hi).2 hlt).le
    by_cases hvm1 : v m < eps0 * ω
    · refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hvi_le : v i ≤ v m :=
          hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
        simp [Function.comp, f, ((hE.shape.le i hi).trans hvi_le).trans_lt hvm1]
      · have hvi_le : v i ≤ v m :=
          hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
        simp [Function.comp, f, hvi_le.trans_lt hvm1]
    · by_cases hvm2 : v m = eps0 * ω
      · have heq_lt : ∀ i < m, u i = v i := fun i hi =>
          E_eq_below_top_of_le_eps0_mul_omega hE hvm2.le i hi
        have hfu_eq_fv : ∀ i < m, (f ∘ u) i = (f ∘ v) i := fun i hi => by
          simp [Function.comp, heq_lt i hi]
        have hfvm : (f ∘ v) m = eps0 * (N : O) := by simp [Function.comp, f, hvm2]
        cases m with
        | zero =>
          have hR : Reach (u 0) (eps0 * ω) := hE.congr
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hvm2)
          rcases reach_eps0_mul_omega_iff.mp hR with hu0_eq | ⟨q, hq, hu0_eq⟩
          · exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
              obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [Function.comp, hu0_eq, hvm2])
          · have hu0_lt : u 0 < eps0 * ω := hu0_eq ▸ eps0_mul_nat_lt_eps0_mul_omega q
            have hq_lt_N : q < N := by
              have h1 := hN_bound (u 0) (hin 0 le_rfl).1 hu0_lt
              rw [hu0_eq] at h1
              exact Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp h1)
            have hfu0 : (f ∘ u) 0 = eps0 * (q : O) := by
              rw [Function.comp_apply, hu0_eq]; simp [f, eps0_mul_nat_lt_eps0_mul_omega]
            have hR_f : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
              simpa using reach_eps0_mul_of_le hq hq_lt_N.le eps0_pos
            exact hR_f.congr (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
        | succ m' =>
          obtain ⟨_, _, htop | ⟨q, hq, hvk_lt, hq_le_u⟩⟩ := (E_succ_eps0_mul_omega_iff hvm2).mp hE
          · exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · simp [Function.comp, htop, hvm2]
              · exact hfu_eq_fv i hlt)
          · have hvk_lt_omega : v m' < eps0 * ω :=
              (hE.shape.right m' (m' + 1) (Nat.lt_succ_self m') le_rfl).trans_eq hvm2
            have hfvk : (f ∘ v) m' = v m' := by simp [Function.comp, f, hvk_lt_omega]
            by_cases hu_lt : u (m' + 1) < eps0 * ω
            · have hfu_top : (f ∘ u) (m' + 1) = u (m' + 1) := by simp [Function.comp, f, hu_lt]
              have hq_lt_N : q < N := by
                have h1 := hq_le_u.trans_lt (hN_bound (u (m' + 1)) (hin (m' + 1) le_rfl).1 hu_lt)
                exact Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp h1)
              have hR_f : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
                simpa using reach_eps0_mul_of_le hq hq_lt_N.le eps0_pos
              exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
                (hfvk ▸ hvk_lt) (hfu_top ▸ hq_le_u) (hfvm ▸ hR_f)
            · have hu_eq : u (m' + 1) = eps0 * ω :=
                le_antisymm (hvm2 ▸ hE.shape.le (m' + 1) le_rfl) (not_lt.mp hu_lt)
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
                rcases hi.eq_or_lt with rfl | hlt
                · simp [Function.comp, hu_eq, hvm2]
                · exact hfu_eq_fv i hlt)
      · have hvm_eq : v m = eps0 * ω + 1 :=
          le_antisymm hvm_le (Order.add_one_le_of_lt ((not_lt.mp hvm1).lt_of_ne' hvm2))
        have hvi_le : ∀ i < m, v i ≤ eps0 * ω := fun i hi =>
          Order.le_of_lt_add_one (hvm_eq ▸ hE.shape.right i m hi le_rfl)
        have heq_lt : ∀ i < m, u i = v i := fun i hi =>
          E_eq_of_y_le_eps0_mul_omega hE hi (hvi_le i hi)
        have hfu_eq_fv : ∀ i < m, (f ∘ u) i = (f ∘ v) i := fun i hi => by
          simp [Function.comp, heq_lt i hi]
        have hfvm : (f ∘ v) m = eps0 * ω := by
          simp [Function.comp, f, hvm_eq, if_neg (not_lt_of_ge hlt01.le)]
        cases m with
        | zero =>
          by_cases hu1 : u 0 < eps0 * ω
          · have hR_orig : Reach (u 0) (eps0 * ω + 1) := hE.congr
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hvm_eq)
            have hR0 : Reach (u 0) (eps0 * ω) := Reach.lower hR_orig hu1.le hlt01.le
            rcases reach_eps0_mul_omega_iff.mp hR0 with heq | ⟨q, hq, hu0_eq⟩
            · exact absurd heq hu1.ne
            · have hfu0 : (f ∘ u) 0 = eps0 * (q : O) := by
                rw [Function.comp_apply, hu0_eq]; simp [f, eps0_mul_nat_lt_eps0_mul_omega]
              exact (reach_eps0_mul_omega hq).congr
                (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
                (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
          · by_cases hu2 : u 0 = eps0 * ω
            · have hfu0 : (f ∘ u) 0 = eps0 * (N : O) := by simp [Function.comp, f, hu2]
              exact (reach_eps0_mul_omega hN1).congr
                (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
                (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
            · have hu_eq : u 0 = eps0 * ω + 1 :=
                le_antisymm (hvm_eq ▸ hE.shape.le 0 le_rfl)
                  (Order.add_one_le_of_lt ((not_lt.mp hu1).lt_of_ne' hu2))
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
                obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [Function.comp, hu_eq, hvm_eq])
        | succ m' =>
          by_cases hu1 : u (m' + 1) < eps0 * ω
          · have hvk_lt : v m' < eps0 * ω := by
              rw [← heq_lt m' (Nat.lt_succ_self m')]
              exact (hE.shape.left m' (m' + 1) (Nat.lt_succ_self m') le_rfl).trans hu1
            have hvc : ∀ i < m' + 1, v i < eps0 * ω := fun i hi => by
              rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
              · exact hvk_lt
              · exact (hE.shape.right i m' hlt (Nat.le_succ m')).trans hvk_lt
            have hE_low : E (m' + 1) u (fun i => if i = m' + 1 then eps0 * ω else v i) :=
              E_lower_roof hE hu1.le (hvm_eq ▸ hlt01.le) hvc
            obtain ⟨_, _, htop | ⟨q, hq, hvk_q, hq_u⟩⟩ :=
              (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
            · exact absurd htop hu1.ne
            · have hvk_q' : v m' < eps0 * (q : O) := by
                simpa [show m' ≠ m' + 1 by omega] using hvk_q
              have hfvk : (f ∘ v) m' = v m' := by simp [Function.comp, f, hvk_lt]
              have hfu_top : (f ∘ u) (m' + 1) = u (m' + 1) := by simp [Function.comp, f, hu1]
              exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
                (hfvk ▸ hvk_q') (hfu_top ▸ hq_u) (hfvm ▸ reach_eps0_mul_omega hq)
          · by_cases hu2 : u (m' + 1) = eps0 * ω
            · have hvk_lt : v m' < eps0 * ω := by
                rw [← heq_lt m' (Nat.lt_succ_self m'), ← hu2]
                exact hE.shape.left m' (m' + 1) (Nat.lt_succ_self m') le_rfl
              have hfvk : (f ∘ v) m' = v m' := by simp [Function.comp, f, hvk_lt]
              have hfu_top : (f ∘ u) (m' + 1) = eps0 * (N : O) := by simp [Function.comp, f, hu2]
              have hvk_N : (f ∘ v) m' < eps0 * (N : O) := by
                rw [hfvk]; exact hN_bound (v m') (hin m' (Nat.le_succ m')).2 hvk_lt
              exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
                hvk_N hfu_top.ge (hfvm ▸ reach_eps0_mul_omega hN1)
            · have hu_eq : u (m' + 1) = eps0 * ω + 1 :=
                le_antisymm (hvm_eq ▸ hE.shape.le (m' + 1) le_rfl)
                  (Order.add_one_le_of_lt ((not_lt.mp hu1).lt_of_ne' hu2))
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
                rcases hi.eq_or_lt with rfl | hlt
                · simp [Function.comp, hu_eq, hvm_eq]
                · exact hfu_eq_fv i hlt)

/-- The canonical width-1 moving-pin row `E 1 (ε₀ · ω, ε₀ · ω + 1) (ε₀ · ω + 1, ε₀ · ω + 2)`. -/
theorem shiftRow_eps0_mul_omega :
    E 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
        (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
  have h01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine shiftRow_prefix_eps0_mul_omega (k := 0) ⟨?_, ?_, ?_⟩ (by omega) (by omega)
    (by simp) (by simp) (by simp) (by simp)
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [h01]
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [h12]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [h01.le]
    · simp [h12.le]

theorem reach_eps0_mul_omega_add_two : Reach (eps0 * ω) (eps0 * ω + 2) := by
  have hS : Shift 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
      (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  simpa using shiftRow_eps0_mul_omega.floor hS 1 le_rfl

theorem reach_eps0_mul_omega_add_one : Reach (eps0 * ω) (eps0 * ω + 1) :=
  Reach.lower reach_eps0_mul_omega_add_two (lt_add_one _).le
    ((add_two_eq _).symm ▸ (lt_add_one _).le)

theorem reach_eps0_mul_to_add_one {q : ℕ} (hq : 1 ≤ q) :
    Reach (eps0 * (q : O)) (eps0 * ω + 1) :=
  reach_trans (reach_eps0_mul_omega hq) reach_eps0_mul_omega_add_one

theorem reach_eps0_mul_to_add_two {q : ℕ} (hq : 1 ≤ q) :
    Reach (eps0 * (q : O)) (eps0 * ω + 2) :=
  reach_trans (reach_eps0_mul_omega hq) reach_eps0_mul_omega_add_two

/-- **No interior coordinate with right value `ε₀ · ω + 1` can drop below `ε₀ · ω`:**
for any `E m u v` and any `i < m`, if `v i = ε₀ · ω + 1` then `ε₀ · ω ≤ u i`
(hence `u i ∈ {ε₀ · ω, ε₀ · ω + 1}`). -/
theorem eps0_mul_omega_le_x_of_y_eq_add_one {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi : v i = eps0 * ω + 1) : eps0 * ω ≤ u i := by
  by_contra! hu_lt
  have hlt_uv : u i < v i := hu_lt.trans (hvi ▸ lt_add_one _)
  have hu_ge_eps0 : eps0 ≤ u i := by
    by_contra! hlt
    exact hlt_uv.ne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
  obtain ⟨q₁, r₁, hr₁, hu_eq⟩ := lt_eps0_mul_omega_iff.mp hu_lt
  have hq1_pos : 1 ≤ q₁ := by
    by_contra! hq0
    have hq_zero : q₁ = 0 := by omega
    rw [hu_eq, hq_zero] at hu_ge_eps0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hu_ge_eps0
    exact not_lt_of_ge hu_ge_eps0 hr₁
  exact false_of_all_block_lt_target hE hi hq1_pos hr₁ hu_eq hlt_uv
    (fun x hx => (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hx).trans (hvi ▸ lt_add_one _))
    (fun j hj1 _ => hvi ▸ reach_eps0_mul_to_add_one hj1)

/-- No fixed-prefix row with `x k = y k = ε₀ · ω` and `x (k + 1) = ε₀ · ω + 1` can reach
`y (k + 1) = ε₀ · ω + 2` (responding on `{ε₀ · ω, ε₀ · ω + 1}` forces `f (ε₀ · ω) = ε₀ · ω`
and `f (ε₀ · ω + 1) < ε₀ · ω + 1`, violating monotonicity). -/
theorem not_E_succ_add_one_of_prev_eq_omega {k : ℕ} {x y : ℕ → O}
    (hE : E (k + 1) x y) (hxk : x k = eps0 * ω) (hyk : y k = eps0 * ω)
    (hxtop : x (k + 1) = eps0 * ω + 1) (hytop : y (k + 1) = eps0 * ω + 2) : False := by
  classical
  let F : Finset O := {eps0 * ω, eps0 * ω + 1}
  have hlow : ∀ p ∈ F, p < y (k + 1) := by
    intro p hp
    rw [hytop, add_two_eq]
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact (lt_add_one _).trans (lt_add_one _)
    · rw [Finset.mem_singleton.mp hp']; exact lt_add_one _
  obtain ⟨f, rf⟩ := hE.respond F hlow
  have hf0 : f (eps0 * ω) = eps0 * ω := by
    have hpin := rf.pin k (Nat.le_succ k) (hyk ▸ Finset.mem_insert_self _ _)
    simpa [hxk, hyk] using hpin
  have hmono : f (eps0 * ω) < f (eps0 * ω + 1) :=
    rf.mono _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (lt_add_one _)
  have hbound : f (eps0 * ω + 1) < eps0 * ω + 1 := by
    simpa [hxtop] using rf.bound _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hf0] at hmono
  exact not_lt_of_ge (Order.le_of_lt_add_one hbound) hmono

/-- The canonical 3-point shift demand `E 1 (v 0, v 1) (v 1, v 2)`. -/
def shiftDemand : PosDemand 3 :=
  { ⟨⟨1, by omega⟩, (fun i : Fin 2 => ⟨i.1, by omega⟩, fun i : Fin 2 => ⟨i.1 + 1, by omega⟩)⟩ }

/-- Every realization `w` of `shiftDemand` satisfies `ε₀ · ω ≤ w 0`. -/
theorem eps0_mul_omega_le_first_of_realizes_shift {w : Fin 3 → O}
    (hw : JointPinsCoreLocation.Realizes shiftDemand w) : eps0 * ω ≤ w 0 := by
  classical
  have h01 : w 0 < w 1 := hw.1 (show (0 : Fin 3) < 1 by decide)
  have h12 : w 1 < w 2 := hw.1 (show (1 : Fin 3) < 2 by decide)
  have h02 : w 0 < w 2 := h01.trans h12
  have hE : E 1 (fun i => if i = 0 then w 0 else w 1) (fun i => if i = 0 then w 1 else w 2) := by
    have hr := hw.2 ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => ⟨i.1, by omega⟩, fun i : Fin 2 => ⟨i.1 + 1, by omega⟩)⟩
      (Finset.mem_singleton_self _)
    refine hr.congr (fun i hi => ?_) (fun i hi => ?_)
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx]
      · simp [padIdx]
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx]
      · simp [padIdx]
  by_contra! hw0_lt
  have hw2_gt : eps0 * ω < w 2 :=
    eps0_mul_omega_lt_top_of_proper_move hE (i := 0) (by omega) (by simpa using h01)
  have hS : Shift 1 (fun i => if i = 0 then w 0 else w 1)
      (fun i => if i = 0 then w 1 else w 2) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  have hR02 : Reach (w 0) (w 2) := by simpa using hE.floor hS 1 le_rfl
  have hR0_omega : Reach (w 0) (eps0 * ω) := Reach.lower hR02 hw0_lt.le hw2_gt.le
  rcases reach_eps0_mul_omega_iff.mp hR0_omega with heq | ⟨q, hq, hw0_eq⟩
  · exact hw0_lt.ne heq
  let Mset : Finset O := (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O))
  let F : Finset O := insert (w 1) Mset
  have hlowF : ∀ p ∈ F, p < w 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h12
    · rcases Finset.mem_image.mp hp' with ⟨j, hj, rfl⟩
      have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
      exact (hw0_eq ▸ mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans_lt h02
  obtain ⟨f, rf⟩ := hE.respond F hlowF
  have hw1F : w 1 ∈ F := Finset.mem_insert_self _ _
  have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
  have hfw1 : f (w 1) = eps0 * (q : O) := by
    simpa [hw0_eq] using rf.pin 0 (by omega) hw1F
  have hR01 : Reach (eps0 * (q : O)) (w 1) := hw0_eq ▸ Reach.lower hR02 h01.le h12.le
  have hf_mul_form : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      ∃ m : ℕ, 1 ≤ m ∧ m < q ∧ f (eps0 * (j : O)) = eps0 * (m : O) := by
    intro j hj1 hjq
    have hj_lt_w1 : eps0 * (j : O) < w 1 :=
      (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans_lt (hw0_eq ▸ h01)
    have hfj_lt : f (eps0 * (j : O)) < eps0 * (q : O) :=
      hfw1 ▸ rf.mono _ (hF_mul j hj1 hjq) _ hw1F hj_lt_w1
    have hRj_w1 : Reach (eps0 * (j : O)) (w 1) :=
      reach_trans (by simpa using reach_eps0_mul_of_le hj1 hjq eps0_pos) hR01
    have hRfj : Reach (f (eps0 * (j : O))) (eps0 * (q : O)) :=
      (rf.keep 0 (fun _ => eps0 * (j : O)) (fun _ => w 1) hRj_w1
        (fun _ _ => ⟨hF_mul j hj1 hjq, hw1F⟩)).congr (fun _ _ => rfl) (fun _ _ => hfw1)
    have hq_lt_omega : eps0 * (q : O) < eps0 * ω := eps0_mul_nat_lt_eps0_mul_omega q
    obtain ⟨m, r, hr, hfj_eq⟩ := lt_eps0_mul_omega_iff.mp (hfj_lt.trans hq_lt_omega)
    have hspec : ReachSpec (eps0 * (m : O) + r) (eps0 * (q : O) + 0) := by
      rw [add_zero, ← hfj_eq]
      exact (reach_lt_eps0_mul_omega_iff hq_lt_omega).mp hRfj
    have hm_lt_q : m < q := by
      rw [hfj_eq, ← add_zero (eps0 * (q : O))] at hfj_lt
      rcases (eps0_mul_add_lt_iff hr eps0_pos).mp hfj_lt with hlt | ⟨_, hlt⟩
      · exact hlt
      · exact absurd hlt not_lt_zero
    rcases (reachSpec_iff hr eps0_pos).mp hspec with ⟨hm0, _, _⟩ | ⟨_, hmq, _⟩ | ⟨hm1, _, hr0⟩
    · have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRfj
        (by simpa using mul_le_mul_right (Nat.cast_le.mpr hq) eps0)
      rw [hfj_eq, hm0] at hge
      simp only [Nat.cast_zero, mul_zero, zero_add] at hge
      exact absurd hr (not_lt_of_ge hge)
    · omega
    · exact ⟨m, hm1, hm_lt_q, by simpa [hr0] using hfj_eq⟩
  have hge_all : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
    intro j hj1 hjq
    induction j with
    | zero => omega
    | succ j ihj =>
      obtain ⟨m, hm1, _, hfm⟩ := hf_mul_form (j + 1) (by omega) hjq
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hfm]; exact mul_le_mul_right (Nat.cast_le.mpr hm1) eps0
      · have hprev := ihj hjpos (by omega)
        have hlt_step := rf.mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
          ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
        have hjm : j < m := by
          have h := (Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp
            (hfm ▸ hprev.trans_lt hlt_step)
          exact_mod_cast h
        rw [hfm]; exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
  obtain ⟨mq, _, hmq_lt, hfq_eq⟩ := hf_mul_form q hq le_rfl
  have hq_le_mq : q ≤ mq := by
    have h := (Ordinal.isNormal_mul_right eps0_pos).strictMono.le_iff_le.mp (hfq_eq ▸ hge_all q hq le_rfl)
    exact_mod_cast h
  omega

end BeyondEps0MulOmega

/-! ### Section 3: `PinnedDownIn (ε₀ · ω + 3)` Unconditionally in ZFC -/

section PinnedDownInEps0MulOmegaAddThree

private noncomputable def shiftWitness : Fin 3 → O :=
  ![eps0 * ω, eps0 * ω + 1, eps0 * ω + 2]

private lemma shiftWitness_realizes :
    JointPinsCoreLocation.Realizes shiftDemand shiftWitness := by
  have h01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exact h01
    · exact h01.trans h12
    · exact h12
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftWitness]
      · simp [padIdx, shiftWitness]
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftWitness]
      · simp [padIdx, shiftWitness]

private lemma shiftDemand_pointwiseLeast : PointwiseLeast shiftDemand shiftWitness := by
  refine ⟨shiftWitness_realizes, fun w hw i => ?_⟩
  have h0 : eps0 * ω ≤ w 0 := eps0_mul_omega_le_first_of_realizes_shift hw
  have h1 : eps0 * ω + 1 ≤ w 1 :=
    Order.add_one_le_of_lt (h0.trans_lt (hw.1 (show (0 : Fin 3) < 1 by decide)))
  have h2 : eps0 * ω + 2 ≤ w 2 := by
    rw [add_two_eq]
    exact Order.add_one_le_of_lt (h1.trans_lt (hw.1 (show (1 : Fin 3) < 2 by decide)))
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma pinnedBelowIn_eps0_mul_omega_add_three_omega :
    PinnedBelowIn (eps0 * ω + 3) (eps0 * ω) :=
  ⟨2, shiftDemand, 0,
    ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩, fun w hw => shiftDemand_pointwiseLeast.2 w hw 0⟩,
    shiftWitness, shiftWitness_realizes, rfl, (add_three_eq _).symm ▸ lt_add_one _⟩

private lemma pinnedBelowIn_eps0_mul_omega_add_three_omega_add_one :
    PinnedBelowIn (eps0 * ω + 3) (eps0 * ω + 1) :=
  ⟨2, shiftDemand, 1,
    ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩, fun w hw => shiftDemand_pointwiseLeast.2 w hw 1⟩,
    shiftWitness, shiftWitness_realizes, rfl, (add_three_eq _).symm ▸ lt_add_one _⟩

private lemma pinnedBelowIn_eps0_mul_omega_add_three_omega_add_two :
    PinnedBelowIn (eps0 * ω + 3) (eps0 * ω + 2) :=
  ⟨2, shiftDemand, 2,
    ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩, fun w hw => shiftDemand_pointwiseLeast.2 w hw 2⟩,
    shiftWitness, shiftWitness_realizes, rfl, (add_three_eq _).symm ▸ lt_add_one _⟩

/-- Chain lower-bound helper: if `w : Fin N → O` is strictly increasing, `q + 1 ≤ N`,
`topIdx : Fin N` satisfies `q ≤ topIdx.1`, `ε₀ · ω ≤ w topIdx`,
`Reach (w j) (w (j + 1))` for all `j + 1 < q`, and `Reach (w (q - 1)) (w topIdx)` (for `q ≥ 1`),
then `ε₀ · (j + 1) ≤ w j` for all `j < q`. -/
private lemma mul_chain_lower_bound {N q : ℕ} (hq : 1 ≤ q) {topIdx : Fin N}
    (htop_ge : q ≤ topIdx.1) {w : Fin N → O} (hw_mono : StrictMono w)
    (hw_top : eps0 * ω ≤ w topIdx)
    (hstep : ∀ j : ℕ, (hj : j + 1 < q) →
      Reach (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩))
    (hlast : Reach (w ⟨q - 1, by omega⟩) (w topIdx)) :
    ∀ j : ℕ, (hj : j < q) → eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := by
  have hreach_top : ∀ j : ℕ, (hj : j < q) → Reach (w ⟨j, by omega⟩) (w topIdx) := by
    intro j hj
    induction hdiff : q - 1 - j generalizing j with
    | zero =>
      have hjeq : j = q - 1 := by omega
      subst hjeq; exact hlast
    | succ d ih =>
      have hj1 : j + 1 < q := by omega
      exact reach_trans (hstep j hj1) (ih (j + 1) hj1 (by omega))
  intro j hj
  induction j with
  | zero =>
    have hR := hreach_top 0 hj
    have hle : eps0 ≤ w topIdx :=
      (by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans hw_top
    simpa using cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR hle
  | succ j ih =>
    have hprev : eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := ih (by omega)
    have hlt_w : w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩ :=
      hw_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have hgt : eps0 * ((j + 1 : ℕ) : O) < w ⟨j + 1, by omega⟩ := hprev.trans_lt hlt_w
    by_contra! hlt_next
    have hlt_omega : w ⟨j + 1, by omega⟩ < eps0 * ω :=
      hlt_next.trans (eps0_mul_nat_lt_eps0_mul_omega (j + 2))
    have hR_omega : Reach (w ⟨j + 1, by omega⟩) (eps0 * ω) :=
      Reach.lower (hreach_top (j + 1) hj) hlt_omega.le hw_top
    rcases reach_eps0_mul_omega_iff.mp hR_omega with heq | ⟨m, _, hm_eq⟩
    · exact hlt_omega.ne heq
    · rw [hm_eq] at hgt hlt_next
      have h1 : j + 1 < m := by
        have h := (Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hgt
        exact_mod_cast h
      have h2 : m < j + 2 := by
        have h := (Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hlt_next
        exact_mod_cast h
      omega

/-- Pinning every positive multiple `ε₀ · q` (`q ≥ 1`) with roof `ε₀ · ω + 2 < ε₀ · ω + 3`. -/
private lemma pinnedBelowIn_eps0_mul_omega_add_three_mul {q : ℕ} (hq : 1 ≤ q) :
    PinnedBelowIn (eps0 * ω + 3) (eps0 * (q : O)) := by
  classical
  let shiftRowQ : RowReq (q + 3) :=
    ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => (⟨q + i.1, by omega⟩ : Fin (q + 3)),
       fun i : Fin 2 => (⟨q + i.1 + 1, by omega⟩ : Fin (q + 3)))⟩
  let reachRows : Finset (RowReq (q + 3)) :=
    (Finset.range q).image (fun j =>
      if h : j < q then
        ⟨⟨0, by omega⟩,
          (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
           fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩
      else
        ⟨⟨0, by omega⟩, (fun _ => (0 : Fin (q + 3)), fun _ => (1 : Fin (q + 3)))⟩)
  let D : PosDemand (q + 3) := insert shiftRowQ reachRows
  let v : Fin (q + 3) → O := fun i =>
    if i.1 < q then eps0 * ((i.1 + 1 : ℕ) : O)
    else if i.1 = q then eps0 * ω
    else if i.1 = q + 1 then eps0 * ω + 1
    else eps0 * ω + 2
  have hv_real : JointPinsCoreLocation.Realizes D v := by
    have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
    have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hij' : i.1 < j.1 := hij
      dsimp only [v]
      split_ifs with hi1 hj1 hj2 hj3 hi2 hj4 hj5 hi3 hj6
      · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
      · exact eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)
      · exact (eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12
      · exact ((eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12).trans h23
      · omega
      · omega
      · exact h12
      · exact h12.trans h23
      · omega
      · omega
      · omega
      · exact h23
      · omega
      · omega
      · omega
      · omega
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
        · change i ≤ 1 at hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp [padIdx, shiftRowQ, v]
          · simp [padIdx, shiftRowQ, v]
        · change i ≤ 1 at hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp [padIdx, shiftRowQ, v]
          · simp [padIdx, shiftRowQ, v, show ¬ q + 1 + 1 < q by omega, show q + 1 + 1 ≠ q by omega]
      · rcases Finset.mem_image.mp hr' with ⟨j, hj, rfl⟩
        have hjq : j < q := Finset.mem_range.mp hj
        rw [dif_pos hjq]
        by_cases hj1 : j + 1 < q
        · have hR : Reach (eps0 * ((j + 1 : ℕ) : O)) (eps0 * ((j + 2 : ℕ) : O)) := by
            simpa using reach_eps0_mul_of_le (q₁ := j + 1) (q₂ := j + 2) (by omega) (by omega) eps0_pos
          exact hR.congr
            (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v, hjq])
            (fun i hi => by
              change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
              simp only [padIdx, v, hj1, ↓reduceIte]; congr 1)
        · have hjeq : j + 1 = q := by omega
          exact (reach_eps0_mul_omega (q := j + 1) (by omega)).congr
            (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v, hjq])
            (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v, hjeq])
  have hv_q : v ⟨q - 1, by omega⟩ = eps0 * (q : O) := by
    simp only [v, show q - 1 < q by omega, ↓reduceIte, Nat.sub_add_cancel hq]
  have hv_top : v (Fin.last (q + 2)) < eps0 * ω + 3 := by
    have hlast : v (Fin.last (q + 2)) = eps0 * ω + 2 := by
      simp [v, Fin.last, show ¬ q + 2 < q by omega]
    rw [hlast, add_three_eq]; exact lt_add_one _
  refine ⟨q + 2, D, ⟨q - 1, by omega⟩, ⟨⟨v, hv_real, hv_q⟩, fun w hw => ?_⟩, v, hv_real, hv_q, hv_top⟩
  let w' : Fin 3 → O := fun j => w ⟨q + j.1, by omega⟩
  have hw' : JointPinsCoreLocation.Realizes shiftDemand w' := by
    refine ⟨fun a b hab => hw.1 (Fin.mk_lt_mk.mpr (by omega)), fun r hr => ?_⟩
    rw [Finset.mem_singleton.mp hr]
    have hsh := hw.2 shiftRowQ (Finset.mem_insert_self _ _)
    refine hsh.congr (fun i hi => ?_) (fun i hi => ?_)
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRowQ, w']
      · simp [padIdx, shiftRowQ, w']
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRowQ, w']
      · simp [padIdx, shiftRowQ, w']
  have hw_top : eps0 * ω ≤ w ⟨q, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 0
  have hrow_reach : ∀ j : ℕ, (hj : j < q) →
      Reach (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) := by
    intro j hj
    have hmem : (⟨⟨0, by omega⟩,
        (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
         fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩ : RowReq (q + 3)) ∈ D := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩)
      simp [hj]
    have hR := hw.2 _ hmem
    exact hR.congr
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
  have hbound := mul_chain_lower_bound (N := q + 3) hq (topIdx := ⟨q, by omega⟩) le_rfl
    hw.1 hw_top (fun j hj => hrow_reach j (by omega))
    (by
      have h := hrow_reach (q - 1) (by omega)
      have heq : (⟨q - 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨q, by omega⟩ := by
        ext; dsimp; omega
      simpa [heq] using h)
    (q - 1) (by omega)
  simpa [Nat.sub_add_cancel hq] using hbound

/-- Pinning every `ε₀ · q + r` (`q ≥ 1`, `0 < r < ε₀`) with roof `ε₀ · ω + 2 < ε₀ · ω + 3`
by combining the `ε₀ · 1, …, ε₀ · q` chain with an isominimal `PureR1`-set `U` for `r`
(collapsing any elements of `U` pushed to `≥ ε₀ · (q + 1)` into a `towerSum` clique). -/
private lemma pinnedBelowIn_eps0_mul_omega_add_three_mul_add {q : ℕ} (hq : 1 ≤ q)
    {r : O} (hr_pos : (0 : O) < r) (hr_lt : r < eps0) :
    PinnedBelowIn (eps0 * ω + 3) (eps0 * (q : O) + r) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hr_lt (Ordinal.iSup_le hall)
  let c : O := omegaTower (n + 1)
  have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
  have hrc : r < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
  have hend : ∀ s ≤ r, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
    intro s hs rn hrn
    have hs_lt : rn.repr < ω ^ omegaTower n := by
      rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
    change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
    exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
  obtain ⟨U, hUc, hrU, hU⟩ := exists_isominimal_below hrc hc_lt hend
  let U0 : Finset O := U.filter (fun x => (0 : O) < x)
  have hrU0 : r ∈ U0 := Finset.mem_filter.mpr ⟨hrU, hr_pos⟩
  let m : ℕ := U0.card
  let e : Fin m ≃o U0 := U0.orderIsoOfFin rfl
  let a_r : Fin m := e.symm ⟨r, hrU0⟩
  have he_ar : (e a_r).1 = r := by simp [a_r]
  have he_lt_eps0 : ∀ a : Fin m, (e a).1 < eps0 := fun a =>
    (hUc _ (Finset.mem_filter.mp (e a).2).1).trans hc_lt
  have he_pos : ∀ a : Fin m, (0 : O) < (e a).1 := fun a =>
    (Finset.mem_filter.mp (e a).2).2
  let N : ℕ := q + m + 3
  let shiftRowN : RowReq N :=
    ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => (⟨q + m + i.1, by omega⟩ : Fin N),
       fun i : Fin 2 => (⟨q + m + i.1 + 1, by omega⟩ : Fin N))⟩
  let chainRows : Finset (RowReq N) :=
    (Finset.range q).image (fun j =>
      if h : j + 1 < q then
        ⟨⟨0, by omega⟩,
          (fun _ => (⟨j, by omega⟩ : Fin N),
           fun _ => (⟨j + 1, by omega⟩ : Fin N))⟩
      else if h2 : j < q then
        ⟨⟨0, by omega⟩,
          (fun _ => (⟨j, by omega⟩ : Fin N),
           fun _ => (⟨q + m, by omega⟩ : Fin N))⟩
      else
        ⟨⟨0, by omega⟩, (fun _ => (0 : Fin N), fun _ => (1 : Fin N))⟩)
  let r1Pairs : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p : Fin m × Fin m => R1Calculator.PureR1.R1 (e p.1).1 (e p.2).1)
  let r1Rows : Finset (RowReq N) :=
    r1Pairs.image (fun p =>
      ⟨⟨0, by omega⟩,
        (fun _ => (⟨q + p.1.1, by omega⟩ : Fin N),
         fun _ => (⟨q + p.2.1, by omega⟩ : Fin N))⟩)
  let D : PosDemand N := insert shiftRowN (chainRows ∪ r1Rows)
  let v : Fin N → O := fun i =>
    if h1 : i.1 < q then eps0 * ((i.1 + 1 : ℕ) : O)
    else if h2 : i.1 < q + m then eps0 * (q : O) + (e ⟨i.1 - q, by omega⟩).1
    else if i.1 = q + m then eps0 * ω
    else if i.1 = q + m + 1 then eps0 * ω + 1
    else eps0 * ω + 2
  have hv_real : JointPinsCoreLocation.Realizes D v := by
    have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
    have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hij' : i.1 < j.1 := hij
      dsimp only [v]
      split_ifs with hi1 hj1 hj2 hj3 hj4 hi2 hj5 hj6 hj7 hi3 hj8 hj9 hi4 hj10
      · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
      · have hle : eps0 * ((i.1 + 1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
        exact hle.trans_lt (by simpa using add_lt_add_right (he_pos ⟨j.1 - q, by omega⟩) (eps0 * (q : O)))
      · exact eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)
      · exact (eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12
      · exact ((eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12).trans h23
      · omega
      · exact add_lt_add_right (show (e ⟨i.1 - q, by omega⟩).1 < (e ⟨j.1 - q, by omega⟩).1 from
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))) _
      · exact eps0_mul_nat_add_lt_eps0_mul_omega q (he_lt_eps0 ⟨i.1 - q, by omega⟩)
      · exact (eps0_mul_nat_add_lt_eps0_mul_omega q (he_lt_eps0 ⟨i.1 - q, by omega⟩)).trans h12
      · exact ((eps0_mul_nat_add_lt_eps0_mul_omega q (he_lt_eps0 ⟨i.1 - q, by omega⟩)).trans h12).trans h23
      · omega
      · omega
      · omega
      · exact h12
      · exact h12.trans h23
      · omega
      · omega
      · omega
      · omega
      · exact h23
      · omega
      · omega
      · omega
      · omega
      · omega
    · intro req hreq
      rcases Finset.mem_insert.mp hreq with rfl | hreq'
      · refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
        · change i ≤ 1 at hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp [padIdx, shiftRowN, v]
          · simp [padIdx, shiftRowN, v, show ¬ q + m + 1 < q by omega, show ¬ q + m + 1 < q + m by omega]
        · change i ≤ 1 at hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp [padIdx, shiftRowN, v, show ¬ q + m + 1 < q by omega, show ¬ q + m + 1 < q + m by omega]
          · simp [padIdx, shiftRowN, v, show ¬ q + m + 1 + 1 < q by omega,
              show ¬ q + m + 1 + 1 < q + m by omega, show q + m + 1 + 1 ≠ q + m by omega]
      · rcases Finset.mem_union.mp hreq' with hch | hr1
        · rcases Finset.mem_image.mp hch with ⟨j, hj, rfl⟩
          have hjq : j < q := Finset.mem_range.mp hj
          by_cases hj1 : j + 1 < q
          · rw [dif_pos hj1]
            have hR : Reach (eps0 * ((j + 1 : ℕ) : O)) (eps0 * ((j + 2 : ℕ) : O)) := by
              simpa using reach_eps0_mul_of_le (q₁ := j + 1) (q₂ := j + 2) (by omega) (by omega) eps0_pos
            exact hR.congr
              (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v, hjq])
              (fun i hi => by
                change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
                simp only [padIdx, v, hj1, ↓reduceDIte]; congr 1)
          · rw [dif_neg hj1, dif_pos hjq]
            exact (reach_eps0_mul_omega (q := j + 1) (by omega)).congr
              (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v, hjq])
              (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, v])
        · rcases Finset.mem_image.mp hr1 with ⟨⟨a, b⟩, hab, rfl⟩
          have hR1 : R1Calculator.PureR1.R1 (e a).1 (e b).1 := (Finset.mem_filter.mp hab).2
          have hR : Reach (eps0 * (q : O) + (e a).1) (eps0 * (q : O) + (e b).1) := by
            rw [reach_eps0_mul_add_iff (he_lt_eps0 a) (he_lt_eps0 b)]
            exact Or.inr (Or.inl ⟨hq, rfl, Or.inr hR1⟩)
          exact hR.congr
            (fun i hi => by
              change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
              have h1 : ¬ q + a.1 < q := by omega
              have h2 : q + a.1 < q + m := by omega
              simp only [padIdx, v, h1, h2, ↓reduceDIte]
              congr 1; exact congrArg Subtype.val (congrArg e (Fin.ext (by dsimp; omega))))
            (fun i hi => by
              change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
              have h1 : ¬ q + b.1 < q := by omega
              have h2 : q + b.1 < q + m := by omega
              simp only [padIdx, v, h1, h2, ↓reduceDIte]
              congr 1; exact congrArg Subtype.val (congrArg e (Fin.ext (by dsimp; omega))))
  have hv_ar : v ⟨q + a_r.1, by omega⟩ = eps0 * (q : O) + r := by
    have h1 : ¬ q + a_r.1 < q := by omega
    have h2 : q + a_r.1 < q + m := by omega
    simp only [v, h1, h2, ↓reduceDIte]
    have hidx : (⟨q + a_r.1 - q, by omega⟩ : Fin m) = a_r := Fin.ext (by dsimp; omega)
    rw [hidx, he_ar]
  have hv_top : v (Fin.last (q + m + 2)) < eps0 * ω + 3 := by
    have hlast : v (Fin.last (q + m + 2)) = eps0 * ω + 2 := by
      simp [v, Fin.last, show ¬ q + m + 2 < q by omega, show ¬ q + m + 2 < q + m by omega]
    rw [hlast, add_three_eq]; exact lt_add_one _
  refine ⟨q + m + 2, D, ⟨q + a_r.1, by omega⟩, ⟨⟨v, hv_real, hv_ar⟩, fun w hw => ?_⟩,
    v, hv_real, hv_ar, hv_top⟩
  -- Step 1: `ε₀ · ω ≤ w (q + m)` and `ε₀ · q ≤ w (q - 1)`.
  let w' : Fin 3 → O := fun j => w ⟨q + m + j.1, by omega⟩
  have hw' : JointPinsCoreLocation.Realizes shiftDemand w' := by
    refine ⟨fun a b hab => hw.1 (Fin.mk_lt_mk.mpr (by omega)), fun req hreq => ?_⟩
    rw [Finset.mem_singleton.mp hreq]
    have hsh := hw.2 shiftRowN (Finset.mem_insert_self _ _)
    refine hsh.congr (fun i hi => ?_) (fun i hi => ?_)
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRowN, w']
      · simp [padIdx, shiftRowN, w']
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRowN, w']
      · simp [padIdx, shiftRowN, w']
  have hw_top : eps0 * ω ≤ w ⟨q + m, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 0
  have hchain_step : ∀ j : ℕ, (hj : j + 1 < q) →
      Reach (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) := by
    intro j hj
    have hmem : (⟨⟨0, by omega⟩,
        (fun _ => (⟨j, by omega⟩ : Fin N), fun _ => (⟨j + 1, by omega⟩ : Fin N))⟩ : RowReq N) ∈ D := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩))
      simp [hj]
    exact (hw.2 _ hmem).congr
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
  have hchain_last : Reach (w ⟨q - 1, by omega⟩) (w ⟨q + m, by omega⟩) := by
    have hmem : (⟨⟨0, by omega⟩,
        (fun _ => (⟨q - 1, by omega⟩ : Fin N), fun _ => (⟨q + m, by omega⟩ : Fin N))⟩ : RowReq N) ∈ D := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩))
      simp [show ¬ (q - 1) + 1 < q by omega, show q - 1 < q by omega]
    exact (hw.2 _ hmem).congr
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
      (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
  have hw_q_ge : eps0 * (q : O) ≤ w ⟨q - 1, by omega⟩ := by
    have h := mul_chain_lower_bound (N := N) hq (topIdx := ⟨q + m, by omega⟩) (Nat.le_add_right q m)
      hw.1 hw_top hchain_step hchain_last (q - 1) (by omega)
    simpa [Nat.sub_add_cancel hq] using h
  -- Step 2: Suppose for contradiction `w (q + a_r) < ε₀ · q + r`.
  by_contra! hw_ar_lt
  have hw_gt_q : ∀ a : Fin m, eps0 * (q : O) < w ⟨q + a.1, by omega⟩ := fun a =>
    hw_q_ge.trans_lt (hw.1 (Fin.mk_lt_mk.mpr (by omega)))
  let L : Finset (Fin m) :=
    Finset.univ.filter (fun a : Fin m => w ⟨q + a.1, by omega⟩ < eps0 * ((q + 1 : ℕ) : O))
  let H : Finset (Fin m) :=
    Finset.univ.filter (fun a : Fin m => eps0 * ((q + 1 : ℕ) : O) ≤ w ⟨q + a.1, by omega⟩)
  have hsub_lt_eps0 : ∀ a ∈ L, w ⟨q + a.1, by omega⟩ - eps0 * (q : O) < eps0 := by
    intro a ha
    have hlt : w ⟨q + a.1, by omega⟩ < eps0 * (q : O) + eps0 := by
      have h := (Finset.mem_filter.mp ha).2
      have hmul : eps0 * (q : O) + eps0 = eps0 * ((q + 1 : ℕ) : O) := by
        push_cast; rw [mul_add, mul_one]
      rwa [hmul]
    have h1 : eps0 * (q : O) + (w ⟨q + a.1, by omega⟩ - eps0 * (q : O)) < eps0 * (q : O) + eps0 := by
      rwa [Ordinal.add_sub_cancel_of_le (hw_gt_q a).le]
    exact (add_lt_add_iff_left _).mp h1
  -- Pick `M` above all low offsets `w (q + a) - ε₀ · q` (`a ∈ L`).
  have hM_ex : ∃ M : ℕ, ∀ a ∈ L, w ⟨q + a.1, by omega⟩ - eps0 * (q : O) < omegaTower (M + 1) := by
    by_cases hLne : L.Nonempty
    · let S : Finset O := L.image (fun a => w ⟨q + a.1, by omega⟩ - eps0 * (q : O))
      have hSne : S.Nonempty := hLne.image _
      obtain ⟨a0, ha0L, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
      have hmax_lt : S.max' hSne < eps0 := hmax_eq ▸ hsub_lt_eps0 a0 ha0L
      obtain ⟨M, hM⟩ : ∃ M : ℕ, S.max' hSne < omegaTower M := by
        by_contra! hall; exact not_le_of_gt hmax_lt (Ordinal.iSup_le hall)
      refine ⟨M, fun a ha => ?_⟩
      have hle : w ⟨q + a.1, by omega⟩ - eps0 * (q : O) ≤ S.max' hSne :=
        S.le_max' _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      exact (hle.trans_lt hM).trans (omegaTower_strictMono (Nat.lt_succ_self M))
    · exact ⟨0, fun a ha => (hLne ⟨a, ha⟩).elim⟩
  obtain ⟨M, hM⟩ := hM_ex
  let d : ℕ := H.card
  let eH : Fin d ≃o H := H.orderIsoOfFin rfl
  let g : O → O := fun x =>
    if hx : x ∈ U0 then
      let a := e.symm ⟨x, hx⟩
      if hL : a ∈ L then w ⟨q + a.1, by omega⟩ - eps0 * (q : O)
      else towerSum M d (eH.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        not_lt.mp (fun hlt => hL (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩))⟩⟩).1
    else 0
  have hg_pos : ∀ a : Fin m, (0 : O) < g (e a).1 := by
    intro a
    have hmem : (e a).1 ∈ U0 := (e a).2
    simp only [g, dif_pos hmem, show e.symm ⟨(e a).1, hmem⟩ = a from e.symm_apply_apply a]
    split_ifs with hL
    · by_contra! hle0
      have h0 : w ⟨q + a.1, by omega⟩ - eps0 * (q : O) = 0 := le_antisymm hle0 zero_le
      have heq : w ⟨q + a.1, by omega⟩ = eps0 * (q : O) := by
        simpa [h0] using (Ordinal.add_sub_cancel_of_le (hw_gt_q a).le).symm
      exact (hw_gt_q a).ne' heq
    · exact towerSum_pos M d _
  have hg_zero : g 0 = 0 := by
    have h0 : (0 : O) ∉ U0 := by simp [U0]
    simp [g, dif_neg h0]
  have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := by
    intro x hx y hy hxy
    rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
    · have hyU0 : y ∈ U0 := Finset.mem_filter.mpr ⟨hy, hx0.symm ▸ hxy⟩
      rw [← hx0, hg_zero]
      have hy_eq : (e (e.symm ⟨y, hyU0⟩)).1 = y := by simp
      rw [← hy_eq]; exact hg_pos _
    · have hxU0 : x ∈ U0 := Finset.mem_filter.mpr ⟨hx, hxpos⟩
      have hyU0 : y ∈ U0 := Finset.mem_filter.mpr ⟨hy, hxpos.trans hxy⟩
      let ax := e.symm ⟨x, hxU0⟩
      let ay := e.symm ⟨y, hyU0⟩
      have hax_lt_ay : ax < ay := by
        rw [← e.strictMono.lt_iff_lt]; simpa [ax, ay] using hxy
      simp only [g, dif_pos hxU0, dif_pos hyU0]
      change (if hL : ax ∈ L then _ else _) < (if hL : ay ∈ L then _ else _)
      split_ifs with hxL hyL hyL
      · rw [← add_lt_add_iff_left (eps0 * (q : O)),
          Ordinal.add_sub_cancel_of_le (hw_gt_q ax).le,
          Ordinal.add_sub_cancel_of_le (hw_gt_q ay).le]
        exact hw.1 (Fin.mk_lt_mk.mpr (by omega))
      · have h1 : w ⟨q + ax.1, by omega⟩ - eps0 * (q : O) < omegaTower (M + 1) := hM ax hxL
        have h2 : omegaTower (M + 1) < towerSum M d 0 := by
          rw [towerSum_zero]; exact omegaTower_strictMono (by omega)
        exact (h1.trans h2).trans_le (towerSum_mono M d (Nat.zero_le _))
      · exfalso
        have hwx_ge : eps0 * ((q + 1 : ℕ) : O) ≤ w ⟨q + ax.1, by omega⟩ :=
          not_lt.mp (fun hlt => hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hlt⟩))
        have hwy_lt : w ⟨q + ay.1, by omega⟩ < eps0 * ((q + 1 : ℕ) : O) :=
          (Finset.mem_filter.mp hyL).2
        exact not_lt_of_ge hwx_ge ((hw.1 (Fin.mk_lt_mk.mpr (by omega))).trans hwy_lt)
      · have hxH : ax ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ ax,
          not_lt.mp (fun hlt => hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hlt⟩))⟩
        have hyH : ay ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ ay,
          not_lt.mp (fun hlt => hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ ay, hlt⟩))⟩
        have hidx_lt : (eH.symm ⟨ax, hxH⟩).1 < (eH.symm ⟨ay, hyH⟩).1 := by
          have : eH.symm ⟨ax, hxH⟩ < eH.symm ⟨ay, hyH⟩ := by
            rw [← eH.strictMono.lt_iff_lt]; simpa using hax_lt_ay
          exact this
        have hlt := towerSum_add_lt_of_lt M d hidx_lt (Nat.le_of_lt (eH.symm ⟨ay, hyH⟩).2)
          (Ordinal.opow_pos _ Ordinal.omega0_pos)
        simpa [add_zero] using hlt
  have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
    intro x hx y hy hRxy
    rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
    · have hy0 : y = 0 := pureR1_zero_right_eq' (hx0 ▸ hRxy)
      rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
    · have hxU0 : x ∈ U0 := Finset.mem_filter.mpr ⟨hx, hxpos⟩
      have hyU0 : y ∈ U0 := Finset.mem_filter.mpr ⟨hy, hxpos.trans_le (R1Calculator.PureR1.R1_le hRxy)⟩
      let ax := e.symm ⟨x, hxU0⟩
      let ay := e.symm ⟨y, hyU0⟩
      have hax_le_ay : ax ≤ ay := by
        rw [← e.strictMono.le_iff_le]; simpa [ax, ay] using R1Calculator.PureR1.R1_le hRxy
      have hR_ab : Reach (w ⟨q + ax.1, by omega⟩) (w ⟨q + ay.1, by omega⟩) := by
        have hpair : (ax, ay) ∈ r1Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ax, ay] using hRxy⟩
        have hmem : (⟨⟨0, by omega⟩,
            (fun _ => (⟨q + ax.1, by omega⟩ : Fin N),
             fun _ => (⟨q + ay.1, by omega⟩ : Fin N))⟩ : RowReq N) ∈ D :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(ax, ay), hpair, rfl⟩))
        exact (hw.2 _ hmem).congr
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
      simp only [g, dif_pos hxU0, dif_pos hyU0]
      change R1Calculator.PureR1.R1 (if hL : ax ∈ L then _ else _) (if hL : ay ∈ L then _ else _)
      split_ifs with hxL hyL hyL
      · have hgx_lt := hsub_lt_eps0 ax hxL
        have hgy_lt := hsub_lt_eps0 ay hyL
        have hgx_pos : (0 : O) < w ⟨q + ax.1, by omega⟩ - eps0 * (q : O) := by
          have := hg_pos ax
          have hmem : (e ax).1 ∈ U0 := (e ax).2
          simp only [g, dif_pos hmem, show e.symm ⟨(e ax).1, hmem⟩ = ax from e.symm_apply_apply ax,
            dif_pos hxL] at this
          exact this
        have hR' : Reach (eps0 * (q : O) + (w ⟨q + ax.1, by omega⟩ - eps0 * (q : O)))
            (eps0 * (q : O) + (w ⟨q + ay.1, by omega⟩ - eps0 * (q : O))) := by
          rwa [Ordinal.add_sub_cancel_of_le (hw_gt_q ax).le,
               Ordinal.add_sub_cancel_of_le (hw_gt_q ay).le]
        rcases (reach_eps0_mul_add_iff hgx_lt hgy_lt).mp hR' with
          ⟨hq0, _, _⟩ | ⟨_, _, h0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd h0 hgx_pos.ne'
        · exact hR
        · omega
      · -- `ax ∈ L`, `ay ∉ L`: impossible since `Reach (ε₀ · q + s) (ε₀ · (q + 1))` fails for `s > 0`!
        exfalso
        have hwx_lt : w ⟨q + ax.1, by omega⟩ < eps0 * ((q + 1 : ℕ) : O) :=
          (Finset.mem_filter.mp hxL).2
        have hwy_ge : eps0 * ((q + 1 : ℕ) : O) ≤ w ⟨q + ay.1, by omega⟩ :=
          not_lt.mp (fun hlt => hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ ay, hlt⟩))
        have hR_cross : Reach (w ⟨q + ax.1, by omega⟩) (eps0 * ((q + 1 : ℕ) : O)) :=
          Reach.lower hR_ab hwx_lt.le hwy_ge
        have hgx_lt := hsub_lt_eps0 ax hxL
        have hgx_pos : (0 : O) < w ⟨q + ax.1, by omega⟩ - eps0 * (q : O) := by
          have := hg_pos ax
          have hmem : (e ax).1 ∈ U0 := (e ax).2
          simp only [g, dif_pos hmem, show e.symm ⟨(e ax).1, hmem⟩ = ax from e.symm_apply_apply ax,
            dif_pos hxL] at this
          exact this
        have hR' : Reach (eps0 * (q : O) + (w ⟨q + ax.1, by omega⟩ - eps0 * (q : O)))
            (eps0 * ((q + 1 : ℕ) : O) + 0) := by
          rwa [Ordinal.add_sub_cancel_of_le (hw_gt_q ax).le, add_zero]
        rcases (reach_eps0_mul_add_iff hgx_lt eps0_pos).mp hR' with
          ⟨hq0, _, _⟩ | ⟨_, hqe, _⟩ | ⟨_, _, h0⟩
        · omega
        · omega
        · exact hgx_pos.ne' h0
      · exfalso
        have hwx_ge : eps0 * ((q + 1 : ℕ) : O) ≤ w ⟨q + ax.1, by omega⟩ :=
          not_lt.mp (fun hlt => hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hlt⟩))
        have hwy_lt : w ⟨q + ay.1, by omega⟩ < eps0 * ((q + 1 : ℕ) : O) :=
          (Finset.mem_filter.mp hyL).2
        have hwx_le_wy : w ⟨q + ax.1, by omega⟩ ≤ w ⟨q + ay.1, by omega⟩ :=
          hw.1.monotone (Fin.mk_le_mk.mpr (by omega))
        exact not_lt_of_ge hwx_ge (hwx_le_wy.trans_lt hwy_lt)
      · have hxH : ax ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ ax,
          not_lt.mp (fun hlt => hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hlt⟩))⟩
        have hyH : ay ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ ay,
          not_lt.mp (fun hlt => hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ ay, hlt⟩))⟩
        have hidx_le : (eH.symm ⟨ax, hxH⟩).1 ≤ (eH.symm ⟨ay, hyH⟩).1 := by
          have : eH.symm ⟨ax, hxH⟩ ≤ eH.symm ⟨ay, hyH⟩ := by
            rw [← eH.strictMono.le_iff_le]; simpa using hax_le_ay
          exact this
        have hR1_ts := pureR1_towerSum_reach M d hidx_le (Nat.le_of_lt (eH.symm ⟨ay, hyH⟩).2)
          (Ordinal.opow_pos _ Ordinal.omega0_pos)
        simpa [add_zero] using hR1_ts
  have hle_gr : r ≤ g r := hU g hg_mono hg_keep
  have harL : a_r ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a_r, ?_⟩
    have hmul : eps0 * (q : O) + eps0 = eps0 * ((q + 1 : ℕ) : O) := by
      push_cast; rw [mul_add, mul_one]
    exact hw_ar_lt.trans (hmul ▸ add_lt_add_right hr_lt _)
  have hgr_eq : g r = w ⟨q + a_r.1, by omega⟩ - eps0 * (q : O) := by
    simp only [g, dif_pos hrU0]; change (if hL : a_r ∈ L then _ else _) = _; simp [harL]
    rfl
  have hgr_lt : g r < r := by
    rw [hgr_eq, ← add_lt_add_iff_left (eps0 * (q : O)),
      Ordinal.add_sub_cancel_of_le (hw_gt_q a_r).le]
    exact hw_ar_lt
  exact not_lt_of_ge hle_gr hgr_lt

/-- **`PinnedDownIn (ε₀ · ω + 3)` unconditionally in ZFC:**
every ordinal `< ε₀ · ω + 3` is pinned by a finite positive demand witnessed strictly below
`ε₀ · ω + 3`. -/
theorem pinnedDownIn_eps0_mul_omega_add_three : PinnedDownIn (eps0 * ω + 3) := by
  intro α hα
  have hle2 : α ≤ eps0 * ω + 2 := Order.le_of_lt_add_one ((add_three_eq _).symm ▸ hα)
  rcases lt_or_ge α (eps0 * ω) with hlt_omega | hge_omega
  · obtain ⟨q, r, hr, rfl⟩ := lt_eps0_mul_omega_iff.mp hlt_omega
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · have h1 : eps0 ≤ eps0 * ω + 3 :=
        (by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans le_self_add
      simpa using (pinnedDownIn_eps0 r hr).mono h1
    · rcases (zero_le : (0 : O) ≤ r).eq_or_lt with hr0 | hr_pos
      · simpa [← hr0] using pinnedBelowIn_eps0_mul_omega_add_three_mul hq_pos
      · exact pinnedBelowIn_eps0_mul_omega_add_three_mul_add hq_pos hr_pos hr
  · rcases hge_omega.eq_or_lt with rfl | hgt_omega
    · exact pinnedBelowIn_eps0_mul_omega_add_three_omega
    · have hge1 : eps0 * ω + 1 ≤ α := Order.add_one_le_of_lt hgt_omega
      rcases hge1.eq_or_lt with rfl | hgt1
      · exact pinnedBelowIn_eps0_mul_omega_add_three_omega_add_one
      · have hge2 : eps0 * ω + 2 ≤ α := (add_two_eq _).symm ▸ Order.add_one_le_of_lt hgt1
        have heq2 : α = eps0 * ω + 2 := le_antisymm hle2 hge2
        rw [heq2]; exact pinnedBelowIn_eps0_mul_omega_add_three_omega_add_two

end PinnedDownInEps0MulOmegaAddThree

/-! ### Section 4: `LowerCut (ε₀ · ω + 3)`, `RelCut (ε₀ · ω + 3)`, Separation from `CutLowerData`, and Stage-1 Closure Beyond `ε₀` -/

section LowerCutAndRelCutBeyondEps0

private lemma shape_replacePrefix {n r : ℕ} {x y q : ℕ → O}
    (hsh : Shape n x y) (_ : r ≤ n) (hfix : ∀ i < r, x i = y i)
    (hqmono : ∀ i j, i < j → j < r → q i < q j) (hqle : ∀ i < r, q i ≤ x i) :
    Shape n (replacePrefix x r q) (replacePrefix y r q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij jn
    dsimp only [replacePrefix]
    split_ifs with hi hj hj
    · exact hqmono i j hij hj
    · exact (hqle i hi).trans_lt (hsh.left i j hij jn)
    · omega
    · exact hsh.left i j hij jn
  · intro i j hij jn
    dsimp only [replacePrefix]
    split_ifs with hi hj hj
    · exact hqmono i j hij hj
    · exact ((hqle i hi).trans_eq (hfix i hi)).trans_lt (hsh.right i j hij jn)
    · omega
    · exact hsh.right i j hij jn
  · intro i hi
    dsimp only [replacePrefix]
    split_ifs with hir
    · exact le_rfl
    · exact hsh.le i hi

private lemma replacePrefix_le_orig {r : ℕ} {x y q : ℕ → O}
    (hfix : ∀ i < r, x i = y i) (hqle : ∀ i < r, q i ≤ x i) (i : ℕ) :
    replacePrefix y r q i ≤ y i := by
  dsimp only [replacePrefix]
  split_ifs with hi
  · exact (hqle i hi).trans_eq (hfix i hi)
  · exact le_rfl

/-- **`LowerBelow (ε₀ · ω + 3)` unconditionally in ZFC:**
fixed prefixes of every `E n x y` row with roof `y n < ε₀ · ω + 3` (including moving-pin
rows at roof `ε₀ · ω + 2`) can be lowered. -/
theorem lowerBelow_eps0_mul_omega_add_three : LowerBelow (eps0 * ω + 3) := by
  intro n x y hE hyn r hr hfix q hqmono _ hqle
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact hE.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hsh' : Shape (k + 1) (replacePrefix x r q) (replacePrefix y r q) :=
    shape_replacePrefix hE.shape hr hfix hqmono hqle
  have hyn_le2 : y (k + 1) ≤ eps0 * ω + 2 :=
    Order.le_of_lt_add_one ((add_three_eq _).symm ▸ hyn)
  have hx_top' : replacePrefix x r q (k + 1) = x (k + 1) := by
    simp [replacePrefix, not_lt.mpr hr]
  have hy_top' : replacePrefix y r q (k + 1) = y (k + 1) := by
    simp [replacePrefix, not_lt.mpr hr]
  have hyk_le : replacePrefix y r q k ≤ y k := replacePrefix_le_orig hfix hqle k
  have hfix_all_of : (∀ i ≤ k, x i = y i) → ∀ i ≤ k, replacePrefix x r q i = replacePrefix y r q i := by
    intro h i hi
    dsimp only [replacePrefix]
    split_ifs with hir
    · rfl
    · exact h i hi
  -- Split by roof `y (k + 1)`: `< ε₀ · ω`, `= ε₀ · ω`, `= ε₀ · ω + 1`, `= ε₀ · ω + 2`.
  rcases lt_or_ge (y (k + 1)) (eps0 * ω) with hlt_omega | hge_omega
  · obtain ⟨_, hfixk, htop | ⟨root, hyk_r, hr_x, hR⟩⟩ := (E_succ_lt_eps0_mul_omega_iff hlt_omega).mp hE
    · refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
      rcases hi.eq_or_lt with rfl | hlt
      · rw [hx_top', hy_top', htop]
      · exact hfix_all_of hfixk i (Nat.lt_succ_iff.mp hlt)
    · exact E_of_reach_between hsh' (hfix_all_of hfixk)
        (hyk_le.trans_lt hyk_r) (hx_top'.symm ▸ hr_x) (hy_top'.symm ▸ hR)
  · rcases hge_omega.eq_or_lt with hy_eq_omega | hgt_omega
    · obtain ⟨_, hfixk, htop | ⟨q0, hq0, hyk_q0, hq0_x⟩⟩ :=
        (E_succ_eps0_mul_omega_iff hy_eq_omega.symm).mp hE
      · refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
        rcases hi.eq_or_lt with rfl | hlt
        · rw [hx_top', hy_top', htop, hy_eq_omega]
        · exact hfix_all_of hfixk i (Nat.lt_succ_iff.mp hlt)
      · exact E_of_reach_between hsh' (hfix_all_of hfixk)
          (hyk_le.trans_lt hyk_q0) (hx_top'.symm ▸ hq0_x)
          (hy_top'.symm ▸ hy_eq_omega.symm ▸ reach_eps0_mul_omega hq0)
    · have hge1 : eps0 * ω + 1 ≤ y (k + 1) := Order.add_one_le_of_lt hgt_omega
      rcases hge1.eq_or_lt with hy_eq1 | hgt1
      · -- Roof `y (k + 1) = ε₀ · ω + 1`.
        have hy_eq1' : y (k + 1) = eps0 * ω + 1 := hy_eq1.symm
        have hfixk : ∀ i ≤ k, x i = y i := fun i hi =>
          E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_of_le hi)
            (Order.le_of_lt_add_one (hy_eq1' ▸ hE.shape.right i (k + 1) (Nat.lt_succ_of_le hi) le_rfl))
        by_cases hx_lt : x (k + 1) < eps0 * ω
        · have hvk_lt : y k < eps0 * ω := by
            rw [← hfixk k le_rfl]
            exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hx_lt
          have hvc : ∀ i < k + 1, y i < eps0 * ω := fun i hi => by
            rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
            · exact hvk_lt
            · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hvk_lt
          have hE_low := E_lower_roof hE hx_lt.le (hy_eq1' ▸ (lt_add_one _).le) hvc
          obtain ⟨_, _, htop | ⟨q0, hq0, hyk_q0, hq0_x⟩⟩ :=
            (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
          · exact absurd htop hx_lt.ne
          · have hyk_q0' : y k < eps0 * (q0 : O) := by
              simpa [show k ≠ k + 1 by omega] using hyk_q0
            exact E_of_reach_between hsh' (hfix_all_of hfixk)
              (hyk_le.trans_lt hyk_q0') (hx_top'.symm ▸ hq0_x)
              (hy_top'.symm ▸ hy_eq1'.symm ▸ reach_eps0_mul_to_add_one hq0)
        · by_cases hx_eq : x (k + 1) = eps0 * ω
          · have hyk_lt : y k < eps0 * ω := by
              rw [← hfixk k le_rfl, ← hx_eq]
              exact hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
            exact E_of_reach_between hsh' (hfix_all_of hfixk)
              (hyk_le.trans_lt hyk_lt) (hx_top'.symm ▸ hx_eq.ge)
              (hy_top'.symm ▸ hy_eq1'.symm ▸ reach_eps0_mul_omega_add_one)
          · have hx_eq1 : x (k + 1) = eps0 * ω + 1 :=
              le_antisymm (hy_eq1' ▸ hE.shape.le (k + 1) le_rfl)
                (Order.add_one_le_of_lt ((not_lt.mp hx_lt).lt_of_ne' hx_eq))
            refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
            rcases hi.eq_or_lt with rfl | hlt
            · rw [hx_top', hy_top', hx_eq1, hy_eq1']
            · exact hfix_all_of hfixk i (Nat.lt_succ_iff.mp hlt)
      · -- Roof `y (k + 1) = ε₀ · ω + 2`.
        have hy_eq2 : y (k + 1) = eps0 * ω + 2 :=
          le_antisymm hyn_le2 ((add_two_eq _).symm ▸ Order.add_one_le_of_lt hgt1)
        have hyk_le1 : y k ≤ eps0 * ω + 1 :=
          Order.le_of_lt_add_one ((add_two_eq _).symm ▸ hy_eq2 ▸
            hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl)
        rcases hyk_le1.eq_or_lt with hyk_eq1 | hyk_lt1
        · -- Subcase `y k = ε₀ · ω + 1`.
          have hxk_ge : eps0 * ω ≤ x k :=
            eps0_mul_omega_le_x_of_y_eq_add_one hE (Nat.lt_succ_self k) hyk_eq1
          have hxk_le : x k ≤ eps0 * ω + 1 := hyk_eq1 ▸ hE.shape.le k (Nat.le_succ k)
          rcases hxk_ge.eq_or_lt with hxk_eq_omega | hxk_gt_omega
          · -- Moving-pin row: `x k = ε₀ · ω`, `y k = ε₀ · ω + 1`, so `r ≤ k`!
            have hr_le_k : r ≤ k := by
              by_contra! hk_lt_r
              have hxy := hfix k hk_lt_r
              rw [← hxk_eq_omega, hyk_eq1] at hxy
              exact (lt_add_one _).ne hxy
            have hfix_lt_k : ∀ i < k, x i = y i := fun i hi =>
              E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_of_le hi.le)
                (Order.le_of_lt_add_one (hyk_eq1 ▸ hE.shape.right i k hi (Nat.le_succ k)))
            have hxk' : replacePrefix x r q k = eps0 * ω := by
              simp [replacePrefix, not_lt.mpr hr_le_k, ← hxk_eq_omega]
            have hyk' : replacePrefix y r q k = eps0 * ω + 1 := by
              simp [replacePrefix, not_lt.mpr hr_le_k, hyk_eq1]
            have hxtop_ge1 : eps0 * ω + 1 ≤ replacePrefix x r q (k + 1) := by
              rw [hx_top']
              exact Order.add_one_le_of_lt
                (hxk_eq_omega ▸ hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl)
            have hlow_pre' : ∀ i < k, replacePrefix y r q i < eps0 * ω := by
              intro i hi
              have hle := replacePrefix_le_orig hfix hqle i
              have hlt : y i < eps0 * ω := by
                rw [← hfix_lt_k i hi, hxk_eq_omega]
                exact hE.shape.left i k hi (Nat.le_succ k)
              exact hle.trans_lt hlt
            refine shiftRow_prefix_eps0_mul_omega hsh' ?_ hlow_pre' hxk' hyk' hxtop_ge1
              (hy_top'.trans hy_eq2)
            intro i hi
            dsimp only [replacePrefix]
            split_ifs with hir
            · rfl
            · exact hfix_lt_k i hi
          · -- `x k = ε₀ · ω + 1 = y k`, so `x (k + 1) = ε₀ · ω + 2 = y (k + 1)` (reflexive row!).
            have hxk_eq1 : x k = eps0 * ω + 1 :=
              le_antisymm hxk_le (Order.add_one_le_of_lt hxk_gt_omega)
            have hx_eq2 : x (k + 1) = eps0 * ω + 2 :=
              le_antisymm (hy_eq2 ▸ hE.shape.le (k + 1) le_rfl)
                ((add_two_eq _).symm ▸ Order.add_one_le_of_lt
                  (hxk_eq1 ▸ hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl))
            have hfixk : ∀ i ≤ k, x i = y i := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · rw [hxk_eq1, hyk_eq1]
              · exact E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_of_le hi)
                  (Order.le_of_lt_add_one (hyk_eq1 ▸ hE.shape.right i k hlt (Nat.le_succ k)))
            refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
            rcases hi.eq_or_lt with rfl | hlt
            · rw [hx_top', hy_top', hx_eq2, hy_eq2]
            · exact hfix_all_of hfixk i (Nat.lt_succ_iff.mp hlt)
        · -- Subcase `y k ≤ ε₀ · ω`: all coordinates `≤ k` are fixed.
          have hyk_le_omega : y k ≤ eps0 * ω := Order.le_of_lt_add_one hyk_lt1
          have hfixk : ∀ i ≤ k, x i = y i := fun i hi =>
            E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_of_le hi)
              ((hi.eq_or_lt.elim (fun h => h ▸ le_rfl)
                (fun h => (hE.shape.right i k h (Nat.le_succ k)).le)).trans hyk_le_omega)
          by_cases hx_lt : x (k + 1) < eps0 * ω
          · have hvk_lt : y k < eps0 * ω := by
              rw [← hfixk k le_rfl]
              exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hx_lt
            have hvc : ∀ i < k + 1, y i < eps0 * ω := fun i hi => by
              rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
              · exact hvk_lt
              · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hvk_lt
            have hE_low := E_lower_roof hE hx_lt.le
              (hy_eq2 ▸ ((lt_add_one _).trans ((add_two_eq _).symm ▸ lt_add_one _)).le) hvc
            obtain ⟨_, _, htop | ⟨q0, hq0, hyk_q0, hq0_x⟩⟩ :=
              (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
            · exact absurd htop hx_lt.ne
            · have hyk_q0' : y k < eps0 * (q0 : O) := by
                simpa [show k ≠ k + 1 by omega] using hyk_q0
              exact E_of_reach_between hsh' (hfix_all_of hfixk)
                (hyk_le.trans_lt hyk_q0') (hx_top'.symm ▸ hq0_x)
                (hy_top'.symm ▸ hy_eq2.symm ▸ reach_eps0_mul_to_add_two hq0)
          · by_cases hx_eq0 : x (k + 1) = eps0 * ω
            · have hyk_lt : y k < eps0 * ω := by
                rw [← hfixk k le_rfl, ← hx_eq0]
                exact hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
              exact E_of_reach_between hsh' (hfix_all_of hfixk)
                (hyk_le.trans_lt hyk_lt) (hx_top'.symm ▸ hx_eq0.ge)
                (hy_top'.symm ▸ hy_eq2.symm ▸ reach_eps0_mul_omega_add_two)
            · by_cases hx_eq1 : x (k + 1) = eps0 * ω + 1
              · rcases hyk_le_omega.eq_or_lt with hyk_eq_omega | hyk_lt_omega
                · exact (not_E_succ_add_one_of_prev_eq_omega hE
                    ((hfixk k le_rfl).trans hyk_eq_omega) hyk_eq_omega hx_eq1 hy_eq2).elim
                · exact E_of_reach_between hsh' (hfix_all_of hfixk)
                    (hyk_le.trans_lt hyk_lt_omega)
                    (hx_top'.symm ▸ hx_eq1.symm ▸ (lt_add_one _).le)
                    (hy_top'.symm ▸ hy_eq2.symm ▸ reach_eps0_mul_omega_add_two)
              · have hx_eq2 : x (k + 1) = eps0 * ω + 2 :=
                  le_antisymm (hy_eq2 ▸ hE.shape.le (k + 1) le_rfl)
                    ((add_two_eq _).symm ▸ Order.add_one_le_of_lt
                      ((Order.add_one_le_of_lt ((not_lt.mp hx_lt).lt_of_ne' hx_eq0)).lt_of_ne' hx_eq1))
                refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
                rcases hi.eq_or_lt with rfl | hlt
                · rw [hx_top', hy_top', hx_eq2, hy_eq2]
                · exact hfix_all_of hfixk i (Nat.lt_succ_iff.mp hlt)

/-- **First moving-pin `LowerCut` strictly above `ε₀` (unconditional in ZFC):**
`LowerCut (ε₀ · ω + 3)` holds in `Ordinal.{0}`. -/
theorem lowerCut_eps0_mul_omega_add_three : LowerCut (eps0 * ω + 3) :=
  LowerCut.mk' pinnedDownIn_eps0_mul_omega_add_three lowerBelow_eps0_mul_omega_add_three

/-- **First moving-pin `RelCut` strictly above `ε₀` (unconditional in ZFC):**
`RelCut (ε₀ · ω + 3)` holds in `Ordinal.{0}`. -/
theorem relCut_eps0_mul_omega_add_three : RelCut (eps0 * ω + 3) :=
  relCut_of_lowerCut lowerCut_eps0_mul_omega_add_three

/-- `NoCross (ε₀ · ω + 3)` holds unconditionally in ZFC. -/
theorem noCross_eps0_mul_omega_add_three : NoCross (eps0 * ω + 3) :=
  noCross_of_pinnedDownIn pinnedDownIn_eps0_mul_omega_add_three

/-- `CutLowerData (ε₀ · ω + 3)` FAILS unconditionally in ZFC because `shiftRow_eps0_mul_omega`
has roof `ε₀ · ω + 2 < ε₀ · ω + 3` and moves coordinate `0` from `ε₀ · ω` to `ε₀ · ω + 1`. -/
theorem not_cutLowerData_eps0_mul_omega_add_three :
    ¬ JointPinsCutPrefixLowering.CutLowerData (eps0 * ω + 3) := by
  intro hcut
  have heq := hcut.eqBelowTop 1
    (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
    (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2)
    shiftRow_eps0_mul_omega
    (by simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; rw [add_three_eq]; exact lt_add_one _)
    0 (by omega)
  simp only [↓reduceIte] at heq
  exact (lt_add_one _).ne heq

/-- **Unconditional ZFC separation of `LowerCut` from `CutLowerData`:**
`LowerCut` is strictly wider than `CutLowerData` in ZFC (`B = ε₀ · ω + 3` witnesses the gap,
with no large-cardinal or normal-measure hypothesis). -/
theorem lowerCut_strictly_wider_than_cutLowerData :
    ∃ B : O, LowerCut B ∧ ¬ JointPinsCutPrefixLowering.CutLowerData B :=
  ⟨eps0 * ω + 3, lowerCut_eps0_mul_omega_add_three, not_cutLowerData_eps0_mul_omega_add_three⟩

/-- `ε₀ · ω + 3 ≤ S_E` unconditionally in ZFC. -/
theorem eps0_mul_omega_add_three_le_stageOne :
    eps0 * ω + 3 ≤ (iterCore ordinal_omegaRegular 1).1 :=
  lowerCut_le_stageOne ordinal_omegaRegular lowerCut_eps0_mul_omega_add_three

/-- **Stage-1 parameter closure strictly beyond `ε₀` and past the first moving-pin hard wall:**
every parameter demand with parameters `< ε₀ · ω + 3` has least top `< S_E` (unconditional in ZFC). -/
theorem leastTopParam_lt_stageOne_of_lt_eps0_mul_omega_add_three {k : ℕ}
    (q : ParamDemand (eps0 * ω + 3) (k + 1)) {t : O} (ht : LeastTopParam q t) :
    t < (iterCore ordinal_omegaRegular 1).1 :=
  leastTopParam_lt_stageOne_of_lowerCut ordinal_omegaRegular lowerCut_eps0_mul_omega_add_three q ht

/-- **Stage-1 `E 1` closure strictly beyond `ε₀` and past the first moving-pin hard wall:**
for every `p < ε₀ · ω + 3`, `E 1 (p, S_E) (p, C_E)` holds unconditionally in ZFC. -/
theorem stageOne_E1_coreLimit_of_lt_eps0_mul_omega_add_three {p : O} (hp : p < eps0 * ω + 3) :
    E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
      (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_E1_coreLimit_of_lowerCut ordinal_omegaRegular lowerCut_eps0_mul_omega_add_three hp

end LowerCutAndRelCutBeyondEps0

/-! ### Section 5: Axiom Verification -/

#print axioms relCut_of_cofinal
#print axioms noCross_of_cofinal
#print axioms pinnedDownIn_of_cofinal
#print axioms lowerBelow_of_cofinal
#print axioms lowerCut_of_cofinal
#print axioms noCross_of_pinnedDownIn
#print axioms relCut_stageOne_of_cofinal_relCut
#print axioms stageOne_eq_coreLimit_of_cofinal_relCut_bare
#print axioms lowerCut_stageOne_of_cofinal_lowerCut
#print axioms stageOne_eq_coreLimit_of_cofinal_lowerCut
#print axioms E_eq_of_y_le_eps0_mul_omega
#print axioms shiftRow_prefix_eps0_mul_omega
#print axioms eps0_mul_omega_le_x_of_y_eq_add_one
#print axioms pinnedDownIn_eps0_mul_omega_add_three
#print axioms lowerBelow_eps0_mul_omega_add_three
#print axioms lowerCut_eps0_mul_omega_add_three
#print axioms relCut_eps0_mul_omega_add_three
#print axioms noCross_eps0_mul_omega_add_three
#print axioms not_cutLowerData_eps0_mul_omega_add_three
#print axioms lowerCut_strictly_wider_than_cutLowerData
#print axioms eps0_mul_omega_add_three_le_stageOne
#print axioms leastTopParam_lt_stageOne_of_lt_eps0_mul_omega_add_three
#print axioms stageOne_E1_coreLimit_of_lt_eps0_mul_omega_add_three

end LogicUnity.CrossRepo.JointPinsLowerCutClosure
