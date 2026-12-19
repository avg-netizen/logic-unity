import LogicUnity.CrossRepo.JointPinsEps0MulOmega
import LogicUnity.CrossRepo.JointPinsEps0ZFC
import LogicUnity.CrossRepo.JointPinsOpusMovingRow
import LogicUnity.CrossRepo.JointPinsOpusRestart

/-!
# JOINTPINS (`E`-Side): Exact `shiftDemand` Calibration at `(ε₀·ω, ε₀·ω+1, ε₀·ω+2)`, Unconditional ZFC Pinning of `ε₀` and `ε₀·q`, Exact Hard Wall `lh_E(ε₀) = ε₀·ω+2`, and Unconditional `¬ CutLowerData B` for All `B > ε₀`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side),
resolving the first concrete test in `A-R1604` §6.1:
*"first test: is `ε₀` the least first coordinate of `shiftDemand`."*

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `PLAll`) and compile directly against the unmodified repository.

## Main results

1. **General non-minimality of shift-row starts (`Section 1: GeneralShift`):**
   - `exists_reach_lt_of_shift`: for any `E n x y` with `1 ≤ n` and `Shift n x y`,
     `∃ r < x 0, Reach r (x 0)` (hence `¬ Min1E (x 0)`).
   - `min1E_eps0 : Min1E eps0` and `eps0_ne_first_of_realizes_shift`: `ε₀` is **never**
     the first coordinate of any realization of `shiftDemand`.

2. **All-roof interior no-move through `≤ ε₀ · ω` (`Section 2: AllRoofNoMove`):**
   - `E_eq_of_y_le_eps0_mul_omega`: for EVERY row `E m u v` of arbitrary roof `v m : O`
     and every interior index `i < m`, if `v i ≤ ε₀ · ω` then `u i = v i`.
   - `eps0_mul_omega_lt_y_of_proper_move`: any proper moving-pin row `E m u v` (`i < m`,
     `u i < v i`) satisfies `ε₀ · ω < v i` and `ε₀ · ω + 2 ≤ v m`.

3. **Exact pointwise-least realization of `shiftDemand` (`Section 3: ShiftDemandExact`):**
   - `eps0_mul_omega_le_first_of_realizes_shift`: every realization `w` of `shiftDemand`
     satisfies `ε₀ · ω ≤ w 0`, `ε₀ · ω + 1 ≤ w 1`, `ε₀ · ω + 2 ≤ w 2`.
   - `shiftRow_eps0_mul_omega`: `E 1 (ε₀ · ω, ε₀ · ω + 1) (ε₀ · ω + 1, ε₀ · ω + 2)` holds
     unconditionally in ZFC.
   - `shiftDemand_pointwiseLeast`, `shiftDemand_leastTop`, `shiftDemand_leastCoord_zero`,
     and `eps0_mul_omega_add_two_lt_stageOne : ε₀ · ω + 2 < S_E`.

4. **ZFC pinning of `ε₀` and `ε₀ · q`, exact hard wall `lh_E(ε₀) = ε₀ · ω + 2`, and
   unconditional refutation of `CutLowerData B` for all `B > ε₀` (`Section 4: PinningAndHardWall`):**
   - `eps0PinDemand_pointwiseLeast`: `(ε₀, ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2)` is the exact
     pointwise-least realization of the 4-point positive demand
     `{Reach (v 0) (v 1), E 1 (v 1, v 2) (v 2, v 3)}`.
   - `pinnedBelowIn_eps0_of_gt` & `pinnedBelowIn_stageOne_eps0`: `ε₀` IS pinned below
     `ε₀ · ω + 3` (and hence below `S_E`) unconditionally in ZFC.
   - `pinnedBelowIn_eps0_mul_nat_of_gt` & `pinnedBelowIn_stageOne_eps0_mul_nat`:
     every `ε₀ · q` (`q ≥ 1`) is pinned below `ε₀ · ω + 3` and below `S_E` in ZFC.
   - `hardWallE_eps0_mul_omega_add_two`, `lh_eps0`, `lh_eps0_mul_omega`:
     `ε₀ · ω + 2` is an exact `HardWallE` and `lh_E(ε₀) = lh_E(ε₀ · ω) = ε₀ · ω + 2`.
   - `not_cutLowerData_of_gt_eps0` & `not_cutLowerData_stageOne_zfc`:
     `CutLowerData B` fails for **every** `B > ε₀` in ZFC (in particular `¬ CutLowerData S_E`
     without any `NormalMeasure` assumption).
-/

namespace LogicUnity.CrossRepo.JointPinsEps0ShiftPinning

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (HardWallE Min1E reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration hiding Min1E eps0_pos
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open LogicUnity.CrossRepo.JointPinsEps0ZFC
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
open LogicUnity.CrossRepo.JointPinsOpusMovingRow
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

private abbrev O : Type 1 := Ordinal.{0}

private lemma add_two_eq (a : O) : a + 2 = (a + 1) + 1 := by rw [add_assoc]; norm_num
private lemma add_three_eq (a : O) : a + 3 = (a + 2) + 1 := by rw [add_assoc]; norm_num

/-! ### Section 1: General Non-Minimality of Shift-Row Starts -/

section GeneralShift

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any shift row `E n x y` with `n ≥ 1` has `x 0` strictly reached from below,
so `x 0` is never `Min1E`. -/
theorem exists_reach_lt_of_shift {n : ℕ} {x y : ℕ → Ω} (hn : 1 ≤ n)
    (hE : E n x y) (hS : Shift n x y) :
    ∃ r < x 0, Reach r (x 0) := by
  classical
  have hlt0 : x 0 < y 0 := (hE.shape.left 0 1 (by omega) hn).trans_eq (hS 0 (by omega))
  have hy0n : y 0 < y n := hE.shape.right 0 n (by omega) le_rfl
  have hx0n : x 0 < y n := hlt0.trans hy0n
  have hR0 : Reach (x 0) (y 0) := hE.floor hS 0 (Nat.zero_le _)
  let F : Finset Ω := {x 0, y 0}
  have hlow : ∀ p ∈ F, p < y n := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hx0n
    · rw [Finset.mem_singleton.mp hp']; exact hy0n
  obtain ⟨f, rf⟩ := hE.respond F hlow
  have hxF : x 0 ∈ F := Finset.mem_insert_self _ _
  have hyF : y 0 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpin : f (y 0) = x 0 := rf.pin 0 (by omega) hyF
  refine ⟨f (x 0), ?_, ?_⟩
  · have hlt := rf.mono _ hxF _ hyF hlt0
    rwa [hpin] at hlt
  · have hkeep := rf.keep 0 (fun _ => x 0) (fun _ => y 0) hR0 (fun _ _ => ⟨hxF, hyF⟩)
    exact hkeep.congr (fun _ _ => rfl) (fun _ _ => hpin)

/-- No `Min1E` point can be the first coordinate of a realization of `shiftDemand`. -/
theorem not_min1E_of_realizes_shift {w : Fin 3 → Ω}
    (hw : JointPinsCoreLocation.Realizes shiftDemand w) :
    ¬ Min1E (w 0) := by
  intro hmin
  have hE := row_of_realizes_shift hw
  have hS : Shift 1 (fun i => if i = 0 then w 0 else w 1)
      (fun i => if i = 0 then w 1 else w 2) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  obtain ⟨r, hrlt, hR⟩ := exists_reach_lt_of_shift le_rfl hE hS
  exact hmin r hrlt hR

end GeneralShift

/-- `ε₀` is `Reach`-minimal (`Min1E eps0`) unconditionally in ZFC. -/
theorem min1E_eps0 : Min1E eps0 := by
  intro u hu hR
  have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR le_rfl
  exact not_lt_of_ge hge hu

/-- **Direct negative answer to `A-R1604` §6.1's first test:**
`ε₀` is never the first coordinate of any realization of `shiftDemand`. -/
theorem eps0_ne_first_of_realizes_shift {w : Fin 3 → O}
    (hw : JointPinsCoreLocation.Realizes shiftDemand w) :
    w 0 ≠ eps0 := by
  intro h0
  exact not_min1E_of_realizes_shift hw (h0 ▸ min1E_eps0)

/-! ### Section 2: Global All-Roof Interior No-Move Through `≤ ε₀ · ω` -/

section AllRoofNoMove

private lemma pureR1_zero_right_eq' {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

/-- Generalization of `push_multiples_ge` allowing `v_target ≤ ε₀ · ω` (including equality)
whenever `u_target < v_target` and `ε₀ · q ≤ u_target`. -/
private lemma push_multiples_ge_le_omega
    {F : Finset O} {f : O → O}
    (hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q : ℕ} (hq : 1 ≤ q) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ eps0 * ω)
    (hu_lt_v : u_target < v_target) (hu_ge : eps0 * (q : O) ≤ u_target)
    (hfu : f v_target = u_target)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
  have hu_lt_omega : u_target < eps0 * ω := hu_lt_v.trans_le hv_le
  obtain ⟨qu, ru, hru_lt, hu_eq⟩ := lt_eps0_mul_omega_iff.mp hu_lt_omega
  have hq_le_qu : q ≤ qu := by
    have hle := hu_ge
    rw [hu_eq, ← add_zero (eps0 * (q : O))] at hle
    rcases (eps0_mul_add_le_iff eps0_pos hru_lt).mp hle with hlt | ⟨rfl, _⟩
    · exact hlt.le
    · exact le_rfl
  have hR_mul_v : ∀ j : ℕ, 1 ≤ j → j ≤ q → Reach (eps0 * (j : O)) v_target := by
    intro j hj1 hjq
    rcases hv_le.eq_or_lt with rfl | hv_lt
    · exact reach_eps0_mul_omega hj1
    · obtain ⟨qv, rv, hrv_lt, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hv_lt
      have hqu_le_qv : qu ≤ qv := by
        have hle := hu_lt_v.le
        rw [hu_eq, hv_eq] at hle
        rcases (eps0_mul_add_le_iff hru_lt hrv_lt).mp hle with hlt | ⟨rfl, _⟩
        · exact hlt.le
        · exact le_rfl
      rw [hv_eq]
      exact reach_eps0_mul_of_le hj1 (hjq.trans (hq_le_qu.trans hqu_le_qv)) hrv_lt
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hRf : Reach (f (eps0 * ((1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul 1 le_rfl hq) _ hv_mem (hR_mul_v 1 le_rfl hq)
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
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem (hR_mul_v (j + 1) (by omega) hjq)
      have hspec : ReachSpec (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) := by
        rw [← hs_eq, ← hu_eq]
        exact (reach_lt_eps0_mul_omega_iff hu_lt_omega).mp hRf_next
      rcases (reachSpec_iff hsub_lt hru_lt).mp hspec with ⟨hj0, _, _⟩ | ⟨_, hjeq, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

/-- **All-roof interior no-move through `≤ ε₀ · ω`:**
for EVERY row `E m u v` of **arbitrary** roof `v m : O` and every interior index `i < m`,
if `v i ≤ ε₀ · ω`, then `u i = v i`. -/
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
  -- Split into two cases: either `∀ x < ε₀, ε₀ · q₁ + x < v i` (covers `v i = ε₀ · ω` and `q₁ < q₂`),
  -- or `v i = ε₀ · q₁ + r₂` with `r₁ < r₂ < ε₀`.
  have hsplit : (∀ x < eps0, eps0 * (q₁ : O) + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = eps0 * (q₁ : O) + r₂ := by
    rcases hvi.eq_or_lt with hvi_eq | hvi_lt
    · left
      intro x hx
      rw [hvi_eq]
      exact eps0_mul_nat_add_lt_eps0_mul_omega q₁ hx
    · obtain ⟨q₂, r₂, hr₂, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hvi_lt
      rw [hu_eq, hv_eq] at hlt_uv
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt_uv with hq_lt | ⟨rfl, hr_lt⟩
      · left
        intro x hx
        rw [hv_eq]
        exact (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · -- Case 1: every `ε₀ · q₁ + x` (`x < ε₀`) lies strictly below `v i`.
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
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge_le_omega rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hvi hlt_uv (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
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
  · -- Case 2: `v i = ε₀ · q₁ + r₂` with `r₁ < r₂ < ε₀`.
    obtain ⟨G, hGle, hr2G, hG⟩ := not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := Mset ∪ G.image (fun x => eps0 * (q₁ : O) + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
        have hle : eps0 * (j : O) ≤ v i := by
          rw [hv_eq]
          exact (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans le_self_add
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        have hle : eps0 * (q₁ : O) + x ≤ v i := by
          rw [hv_eq]; exact add_le_add_right (hGle x hx) _
        exact hle.trans_lt hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hF_G : ∀ x ∈ G, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge_le_omega rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hvi hlt_uv (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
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

/-- Any proper moving-pin row `E m u v` (`i < m`, `u i < v i`) has `ε₀ · ω < v i`
and `ε₀ · ω + 2 ≤ v m`. -/
theorem eps0_mul_omega_lt_y_of_proper_move {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hmove : u i < v i) :
    eps0 * ω < v i ∧ eps0 * ω + 2 ≤ v m := by
  have hvi : eps0 * ω < v i := by
    by_contra! hle
    exact hmove.ne (E_eq_of_y_le_eps0_mul_omega hE hi hle)
  have h1 : eps0 * ω + 1 ≤ v i := Order.add_one_le_of_lt hvi
  have h2 : eps0 * ω + 1 < v m := h1.trans_lt (hE.shape.right i m hi le_rfl)
  exact ⟨hvi, (add_two_eq (eps0 * ω)).symm ▸ Order.add_one_le_of_lt h2⟩

end AllRoofNoMove

/-! ### Section 3: Exact Pointwise-Least Realization of `shiftDemand` -/

section ShiftDemandExact

/-- **Exact lower bound on `shiftDemand`:**
every realization `w : Fin 3 → O` of `shiftDemand` satisfies `ε₀ · ω ≤ w 0`
(and hence `ε₀ · ω + 1 ≤ w 1` and `ε₀ · ω + 2 ≤ w 2`). -/
theorem eps0_mul_omega_le_first_of_realizes_shift {w : Fin 3 → O}
    (hw : JointPinsCoreLocation.Realizes shiftDemand w) :
    eps0 * ω ≤ w 0 := by
  classical
  have h01 : w 0 < w 1 := hw.1 (show (0 : Fin 3) < 1 by decide)
  have h12 : w 1 < w 2 := hw.1 (show (1 : Fin 3) < 2 by decide)
  have h02 : w 0 < w 2 := h01.trans h12
  have hE := row_of_realizes_shift hw
  by_contra! hw0_lt
  have hw2_gt : eps0 * ω < w 2 :=
    eps0_mul_omega_lt_top_of_proper_move hE (i := 0) (by omega) (by simpa using h01)
  have hS : Shift 1 (fun i => if i = 0 then w 0 else w 1)
      (fun i => if i = 0 then w 1 else w 2) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hR02 : Reach (w 0) (w 2) := by
    simpa using hE.floor hS 1 le_rfl
  have hR0_omega : Reach (w 0) (eps0 * ω) :=
    Reach.lower hR02 hw0_lt.le hw2_gt.le
  rcases reach_eps0_mul_omega_iff.mp hR0_omega with heq | ⟨q, hq, hw0_eq⟩
  · exact hw0_lt.ne heq
  -- Now `w 0 = ε₀ · q` with `1 ≤ q`. Respond to `hE` on `{ε₀ · 1, …, ε₀ · q, w 1}`.
  let Mset : Finset O := (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O))
  let F : Finset O := insert (w 1) Mset
  have hlowF : ∀ p ∈ F, p < w 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h12
    · rcases Finset.mem_image.mp hp' with ⟨j, hj, rfl⟩
      have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
      have hle : eps0 * (j : O) ≤ w 0 :=
        hw0_eq ▸ mul_le_mul_right (Nat.cast_le.mpr hjq) eps0
      exact hle.trans_lt h02
  obtain ⟨f, rf⟩ := hE.respond F hlowF
  have hw1F : w 1 ∈ F := Finset.mem_insert_self _ _
  have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
  have hfw1 : f (w 1) = eps0 * (q : O) := by
    have hpin := rf.pin 0 (by omega) hw1F
    simpa [hw0_eq] using hpin
  have hR01 : Reach (eps0 * (q : O)) (w 1) :=
    hw0_eq ▸ Reach.lower hR02 h01.le h12.le
  -- Every `f (ε₀ · j)` (`1 ≤ j ≤ q`) is `< ε₀ · q` and reaches `ε₀ · q`,
  -- hence equals `ε₀ · m_j` for some `1 ≤ m_j < q`.
  have hf_mul_form : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      ∃ m : ℕ, 1 ≤ m ∧ m < q ∧ f (eps0 * (j : O)) = eps0 * (m : O) := by
    intro j hj1 hjq
    have hj_lt_w1 : eps0 * (j : O) < w 1 :=
      (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans_lt (hw0_eq ▸ h01)
    have hfj_lt : f (eps0 * (j : O)) < eps0 * (q : O) := by
      rw [← hfw1]
      exact rf.mono _ (hF_mul j hj1 hjq) _ hw1F hj_lt_w1
    have hRj_w1 : Reach (eps0 * (j : O)) (w 1) := by
      have hRjq : Reach (eps0 * (j : O)) (eps0 * (q : O)) := by
        simpa using reach_eps0_mul_of_le hj1 hjq eps0_pos
      exact reach_trans hRjq hR01
    have hRfj : Reach (f (eps0 * (j : O))) (eps0 * (q : O)) := by
      have hkeep := rf.keep 0 (fun _ => eps0 * (j : O)) (fun _ => w 1) hRj_w1
        (fun _ _ => ⟨hF_mul j hj1 hjq, hw1F⟩)
      exact hkeep.congr (fun _ _ => rfl) (fun _ _ => hfw1)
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
    · have h0 : r = 0 := by
        rcases (eps0_mul_add_lt_iff hr eps0_pos).mp (by simpa [hfj_eq] using hfj_lt) with _ | ⟨_, hlt⟩
        · have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRfj
            (by simpa using mul_le_mul_right (Nat.cast_le.mpr hq) eps0)
          rw [hfj_eq, hm0] at hge
          simp only [Nat.cast_zero, mul_zero, zero_add] at hge
          exact absurd hr (not_lt_of_ge hge)
        · exact absurd hlt not_lt_zero
      omega
    · omega
    · exact ⟨m, hm1, hm_lt_q, by simpa [hr0] using hfj_eq⟩
  -- By induction on `1 ≤ j ≤ q`, `ε₀ · j ≤ f (ε₀ · j)`.
  have hge_all : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
    intro j hj1 hjq
    induction j with
    | zero => omega
    | succ j ihj =>
      obtain ⟨m, hm1, _, hfm⟩ := hf_mul_form (j + 1) (by omega) hjq
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hfm]
        exact mul_le_mul_right (Nat.cast_le.mpr hm1) eps0
      · have hprev : eps0 * (j : O) ≤ f (eps0 * (j : O)) := ihj hjpos (by omega)
        have hlt_step : f (eps0 * (j : O)) < f (eps0 * ((j + 1 : ℕ) : O)) :=
          rf.mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
            ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
        have hlt_jm : eps0 * (j : O) < eps0 * (m : O) := hfm ▸ hprev.trans_lt hlt_step
        have hjm : j < m := by
          have := (Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hlt_jm
          exact Nat.cast_lt.mp this
        rw [hfm]
        exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
  obtain ⟨mq, _, hmq_lt, hfq_eq⟩ := hf_mul_form q hq le_rfl
  have hq_le : eps0 * (q : O) ≤ eps0 * (mq : O) := hfq_eq ▸ hge_all q hq le_rfl
  have hq_le_mq : q ≤ mq :=
    Nat.cast_le.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.le_iff_le.mp hq_le)
  omega

/-- Lowering the roof of any `E m u v` to `c ∈ [u m, v m]` strictly above all `v i` (`i < m`). -/
private lemma E_lower_roof {m : ℕ} {u v : ℕ → O} (hE : E m u v) {c : O}
    (huc : u m ≤ c) (hcv : c ≤ v m) (hvc : ∀ i < m, v i < c) :
    E m u (fun i => if i = m then c else v i) := by
  refine unfold_E.mpr ⟨⟨hE.shape.left, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hjlt
    · simp only [if_neg hij.ne, ↓reduceIte]
      exact hvc i hij
    · simp only [if_neg (hij.trans hjlt).ne, if_neg hjlt.ne]
      exact hE.shape.right i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | hilt
    · simp only [↓reduceIte]; exact huc
    · simp only [if_neg hilt.ne]; exact hE.shape.le i hi
  · have hlow' : ∀ p ∈ F, p < c := by simpa using hlow
    obtain ⟨f, rf⟩ := hE.respond F (fun p hp => (hlow' p hp).trans_le hcv)
    refine ⟨f, rf.mono, rf.fix, ?_, rf.bound, rf.keep⟩
    intro i hi hmem
    have hne : i ≠ m := by
      intro h; subst h
      simp only [↓reduceIte] at hmem
      exact lt_irrefl c (hlow' c hmem)
    simp only [if_neg hne] at hmem ⊢
    exact rf.pin i hi hmem

/-- **Unconditional ZFC realization of `shiftDemand` at `(ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2)`:**
`E 1 (ε₀ · ω, ε₀ · ω + 1) (ε₀ · ω + 1, ε₀ · ω + 2)` holds in `Ordinal.{0}`. -/
theorem shiftRow_eps0_mul_omega :
    E 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
        (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
  classical
  have hlt01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have hlt12 : eps0 * ω + 1 < eps0 * ω + 2 := by
    rw [add_two_eq]; exact lt_add_one _
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [hlt01]
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [hlt12]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [hlt01.le]
    · simp [hlt12.le]
  -- Choose `N ≥ 1` above all `< ε₀ · ω` elements of `F`.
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
    · refine ⟨1, le_rfl, fun p hp hplt => ?_⟩
      exact (hSne ⟨p, Finset.mem_filter.mpr ⟨hp, hplt⟩⟩).elim
  obtain ⟨N, hN1, hN_bound⟩ := hN
  have hN_lt_omega : eps0 * (N : O) < eps0 * ω := eps0_mul_nat_lt_eps0_mul_omega N
  let f : O → O := fun p =>
    if p < eps0 * ω then p
    else if p = eps0 * ω then eps0 * (N : O)
    else eps0 * ω
  have hf_le_omega_add1 : ∀ p ∈ F, p ≤ eps0 * ω + 1 := fun p hp => by
    have h := hlow p hp
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h
    rw [add_two_eq] at h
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
  have hf_fix : ∀ p ∈ F, p < eps0 * ω → f p = p := fun p _ hplt => by
    simp [f, hplt]
  have hf_pin : ∀ i ≤ 1, (if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) ∈ F →
      f (if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) =
        (if i = 0 then eps0 * ω else eps0 * ω + 1) := by
    intro i hi hmem
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [↓reduceIte, f, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
    · exact absurd (hlow _ hmem) (lt_irrefl _)
  have hf_bound : ∀ p ∈ F, f p < eps0 * ω + 1 := by
    intro p hp
    by_cases hp1 : p < eps0 * ω
    · simp only [f, if_pos hp1]; exact hp1.trans hlt01
    · by_cases hp2 : p = eps0 * ω
      · simp only [f, if_neg hp1, if_pos hp2]; exact hN_lt_omega.trans hlt01
      · simp only [f, if_neg hp1, if_neg hp2]; exact hlt01
  refine ⟨f, hf_mono, ?_, hf_pin, ?_, ?_⟩
  · intro p hp hplt; exact hf_fix p hp (by simpa using hplt)
  · intro p hp; simpa using hf_bound p hp
  -- `keep`: preserve every `E m u v` on `F`.
  intro m u v hE hin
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
  · -- Subcase 1: `v m < ε₀ · ω` (`f` is identity on `u, v`).
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hvi_le : v i ≤ v m :=
        hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
      have hlt : u i < eps0 * ω := ((hE.shape.le i hi).trans hvi_le).trans_lt hvm1
      simp [Function.comp, f, hlt]
    · have hvi_le : v i ≤ v m :=
        hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
      have hlt : v i < eps0 * ω := hvi_le.trans_lt hvm1
      simp [Function.comp, f, hlt]
  · by_cases hvm2 : v m = eps0 * ω
    · -- Subcase 2: `v m = ε₀ · ω`.
      have heq_lt : ∀ i < m, u i = v i := fun i hi =>
        E_eq_below_top_of_le_eps0_mul_omega hE hvm2.le i hi
      have hfu_eq_fv : ∀ i < m, (f ∘ u) i = (f ∘ v) i := fun i hi => by
        simp [Function.comp, heq_lt i hi]
      have hfvm : (f ∘ v) m = eps0 * (N : O) := by
        simp [Function.comp, f, hvm2]
      cases m with
      | zero =>
        have hR : Reach (u 0) (eps0 * ω) := hE.congr
          (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
          (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hvm2)
        rcases reach_eps0_mul_omega_iff.mp hR with hu0_eq | ⟨q, hq, hu0_eq⟩
        · have heq0 : (f ∘ u) 0 = (f ∘ v) 0 := by simp [Function.comp, hu0_eq, hvm2]
          exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
            obtain rfl : i = 0 := Nat.le_zero.mp hi; exact heq0)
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
      | succ k =>
        obtain ⟨_, _, htop | ⟨q, hq, hvk_lt, hq_le_u⟩⟩ := (E_succ_eps0_mul_omega_iff hvm2).mp hE
        · have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
            rcases hi.eq_or_lt with rfl | hlt
            · simp [Function.comp, htop, hvm2]
            · exact hfu_eq_fv i hlt
          exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all
        · have hvk_lt_omega : v k < eps0 * ω :=
            (hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl).trans_eq hvm2
          have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt_omega]
          by_cases hu_lt : u (k + 1) < eps0 * ω
          · have hfu_top : (f ∘ u) (k + 1) = u (k + 1) := by simp [Function.comp, f, hu_lt]
            have hq_lt_N : q < N := by
              have h1 := hq_le_u.trans_lt (hN_bound (u (k + 1)) (hin (k + 1) le_rfl).1 hu_lt)
              exact Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp h1)
            have hR_f : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
              simpa using reach_eps0_mul_of_le hq hq_lt_N.le eps0_pos
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              (hfvk ▸ hvk_lt) (hfu_top ▸ hq_le_u) (hfvm ▸ hR_f)
          · have hu_eq : u (k + 1) = eps0 * ω :=
              le_antisymm (hvm2 ▸ hE.shape.le (k + 1) le_rfl) (not_lt.mp hu_lt)
            have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · simp [Function.comp, hu_eq, hvm2]
              · exact hfu_eq_fv i hlt
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all
    · -- Subcase 3: `v m = ε₀ · ω + 1`.
      have hvm_eq : v m = eps0 * ω + 1 :=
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
          have hR0 : Reach (u 0) (eps0 * ω) :=
            Reach.lower hR_orig hu1.le hlt01.le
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
            have heq0 : (f ∘ u) 0 = (f ∘ v) 0 := by simp [Function.comp, hu_eq, hvm_eq]
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
              obtain rfl : i = 0 := Nat.le_zero.mp hi; exact heq0)
      | succ k =>
        by_cases hu1 : u (k + 1) < eps0 * ω
        · have hvk_lt : v k < eps0 * ω := by
            rw [← heq_lt k (Nat.lt_succ_self k)]
            exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hu1
          have hvc : ∀ i < k + 1, v i < eps0 * ω := fun i hi => by
            rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
            · exact hvk_lt
            · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hvk_lt
          have hE_low : E (k + 1) u (fun i => if i = k + 1 then eps0 * ω else v i) :=
            E_lower_roof hE hu1.le (hvm_eq ▸ hlt01.le) hvc
          obtain ⟨_, _, htop | ⟨q, hq, hvk_q, hq_u⟩⟩ :=
            (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
          · exact absurd htop hu1.ne
          · have hvk_q' : v k < eps0 * (q : O) := by
              simpa [show k ≠ k + 1 by omega] using hvk_q
            have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt]
            have hfu_top : (f ∘ u) (k + 1) = u (k + 1) := by simp [Function.comp, f, hu1]
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              (hfvk ▸ hvk_q') (hfu_top ▸ hq_u) (hfvm ▸ reach_eps0_mul_omega hq)
        · by_cases hu2 : u (k + 1) = eps0 * ω
          · have hvk_lt : v k < eps0 * ω := by
              rw [← heq_lt k (Nat.lt_succ_self k), ← hu2]
              exact hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
            have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt]
            have hfu_top : (f ∘ u) (k + 1) = eps0 * (N : O) := by simp [Function.comp, f, hu2]
            have hvk_N : (f ∘ v) k < eps0 * (N : O) := by
              rw [hfvk]; exact hN_bound (v k) (hin k (Nat.le_succ k)).2 hvk_lt
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              hvk_N hfu_top.ge (hfvm ▸ reach_eps0_mul_omega hN1)
          · have hu_eq : u (k + 1) = eps0 * ω + 1 :=
              le_antisymm (hvm_eq ▸ hE.shape.le (k + 1) le_rfl)
                (Order.add_one_le_of_lt ((not_lt.mp hu1).lt_of_ne' hu2))
            have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · simp [Function.comp, hu_eq, hvm_eq]
              · exact hfu_eq_fv i hlt
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all

/-- Canonical witness vector `(ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2)` for `shiftDemand`. -/
noncomputable def shiftWitness : Fin 3 → O := ![eps0 * ω, eps0 * ω + 1, eps0 * ω + 2]

theorem shiftWitness_realizes : JointPinsCoreLocation.Realizes shiftDemand shiftWitness := by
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
      · simp [padIdx, shiftRow, shiftWitness]
      · simp [padIdx, shiftRow, shiftWitness]
    · change i ≤ 1 at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRow, shiftWitness]
      · simp [padIdx, shiftRow, shiftWitness]

/-- **Pointwise-least calibration of `shiftDemand` in ZFC:**
`(ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2)` is the exact pointwise-least realization of `shiftDemand`. -/
theorem shiftDemand_pointwiseLeast : PointwiseLeast shiftDemand shiftWitness := by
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

theorem shiftDemand_leastCoord_zero : LeastCoord shiftDemand 0 (eps0 * ω) :=
  ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩,
    fun w hw => shiftDemand_pointwiseLeast.2 w hw 0⟩

theorem shiftDemand_leastTop : LeastTop shiftDemand (eps0 * ω + 2) :=
  ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩,
    fun w hw => shiftDemand_pointwiseLeast.2 w hw 2⟩

/-- `ε₀ · ω + 2 < S_E` unconditionally in ZFC. -/
theorem eps0_mul_omega_add_two_lt_stageOne :
    eps0 * ω + 2 < (iterCore ordinal_omegaRegular 1).1 := by
  have hmem : eps0 * ω + 2 ∈ Set.Iio (iterCore ordinal_omegaRegular 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
    exact Set.mem_iUnion.mpr ⟨⟨2, shiftDemand⟩, eps0 * ω + 2, shiftDemand_leastTop, le_rfl⟩
  exact hmem

end ShiftDemandExact

/-! ### Section 4: Pinning `ε₀` and `ε₀ · q`, Exact Hard Wall `lh_E(ε₀) = ε₀ · ω + 2`, and Unconditional `¬ CutLowerData B` for All `B > ε₀` -/

section PinningAndHardWall

/-- 4-point positive demand `{Reach (v 0) (v 1), E 1 (v 1, v 2) (v 2, v 3)}` that pins `ε₀`
at coordinate `0` with roof `ε₀ · ω + 2`. -/
def eps0PinDemand : PosDemand 4 :=
  { ⟨⟨0, by omega⟩, (fun _ => (0 : Fin 4), fun _ => (1 : Fin 4))⟩,
    ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => (⟨i.1 + 1, by omega⟩ : Fin 4),
       fun i : Fin 2 => (⟨i.1 + 2, by omega⟩ : Fin 4))⟩ }

noncomputable def eps0PinWitness : Fin 4 → O := ![eps0, eps0 * ω, eps0 * ω + 1, eps0 * ω + 2]

theorem eps0PinWitness_realizes : JointPinsCoreLocation.Realizes eps0PinDemand eps0PinWitness := by
  have h01 : eps0 < eps0 * ω := by simpa using eps0_mul_nat_lt_eps0_mul_omega 1
  have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact h12
    · exact h12.trans h23
    · exact h23
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact reach_eps0_to_eps0_mul_omega.congr
        (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0PinWitness])
        (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0PinWitness])
    · rw [Finset.mem_singleton.mp hr']
      refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
      · change i ≤ 1 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [padIdx, eps0PinWitness]
        · simp [padIdx, eps0PinWitness]
      · change i ≤ 1 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [padIdx, eps0PinWitness]
        · simp [padIdx, eps0PinWitness]

/-- `(ε₀, ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2)` is the exact pointwise-least realization of `eps0PinDemand`. -/
theorem eps0PinDemand_pointwiseLeast : PointwiseLeast eps0PinDemand eps0PinWitness := by
  refine ⟨eps0PinWitness_realizes, fun w hw i => ?_⟩
  let w' : Fin 3 → O := fun j => w ⟨j.1 + 1, by omega⟩
  have hw' : JointPinsCoreLocation.Realizes shiftDemand w' := by
    refine ⟨fun a b hab => hw.1 (show (⟨a.1 + 1, by omega⟩ : Fin 4) < ⟨b.1 + 1, by omega⟩ by
      exact Fin.mk_lt_mk.mpr (by omega)), fun r hr => ?_⟩
    rw [Finset.mem_singleton.mp hr]
    have hshift := hw.2 ⟨⟨1, by omega⟩,
      (fun j : Fin 2 => (⟨j.1 + 1, by omega⟩ : Fin 4),
       fun j : Fin 2 => (⟨j.1 + 2, by omega⟩ : Fin 4))⟩
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine hshift.congr (fun j hj => ?_) (fun j hj => ?_)
    · change j ≤ 1 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
    · change j ≤ 1 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
  have h1 : eps0 * ω ≤ w 1 := shiftDemand_pointwiseLeast.2 w' hw' 0
  have h2 : eps0 * ω + 1 ≤ w 2 := shiftDemand_pointwiseLeast.2 w' hw' 1
  have h3 : eps0 * ω + 2 ≤ w 3 := shiftDemand_pointwiseLeast.2 w' hw' 2
  have hR01 : Reach (w 0) (w 1) := by
    have h := hw.2 ⟨⟨0, by omega⟩, (fun _ => (0 : Fin 4), fun _ => (1 : Fin 4))⟩
      (Finset.mem_insert_self _ _)
    exact h.congr
      (fun j hj => by change j ≤ 0 at hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [padIdx])
      (fun j hj => by change j ≤ 0 at hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [padIdx])
  have h0 : eps0 ≤ w 0 :=
    cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR01
      ((by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans h1)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **`ε₀` IS pinned in ZFC** below any `B > ε₀ · ω + 2` (in particular below `ε₀ · ω + 3`). -/
theorem pinnedBelowIn_eps0_of_gt {B : O} (hB : eps0 * ω + 2 < B) : PinnedBelowIn B eps0 :=
  ⟨3, eps0PinDemand, 0,
    ⟨⟨eps0PinWitness, eps0PinWitness_realizes, rfl⟩,
      fun w hw => eps0PinDemand_pointwiseLeast.2 w hw 0⟩,
    eps0PinWitness, eps0PinWitness_realizes, rfl, hB⟩

theorem pinnedBelowIn_stageOne_eps0 :
    PinnedBelowIn (iterCore ordinal_omegaRegular 1).1 eps0 :=
  pinnedBelowIn_eps0_of_gt eps0_mul_omega_add_two_lt_stageOne

/-- `ε₀ · ω` IS pinned in ZFC below any `B > ε₀ · ω + 2`. -/
theorem pinnedBelowIn_eps0_mul_omega_of_gt {B : O} (hB : eps0 * ω + 2 < B) :
    PinnedBelowIn B (eps0 * ω) :=
  ⟨2, shiftDemand, 0, shiftDemand_leastCoord_zero,
    shiftWitness, shiftWitness_realizes, rfl, hB⟩

/-- `(q + 3)`-point chain demand pinning `ε₀ · 1, …, ε₀ · q, ε₀ · ω, ε₀ · ω + 1, ε₀ · ω + 2`. -/
def eps0MulPinDemand (q : ℕ) : PosDemand (q + 3) :=
  let reachRows : Finset (RowReq (q + 3)) :=
    (Finset.range q).image (fun j =>
      if h : j < q then
        ⟨⟨0, by omega⟩,
          (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
           fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩
      else
        ⟨⟨0, by omega⟩, (fun _ => (0 : Fin (q + 3)), fun _ => (1 : Fin (q + 3)))⟩)
  let shiftRowQ : RowReq (q + 3) :=
    ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => (⟨q + i.1, by omega⟩ : Fin (q + 3)),
       fun i : Fin 2 => (⟨q + i.1 + 1, by omega⟩ : Fin (q + 3)))⟩
  insert shiftRowQ reachRows

noncomputable def eps0MulPinWitness (q : ℕ) : Fin (q + 3) → O := fun i =>
  if i.1 < q then eps0 * ((i.1 + 1 : ℕ) : O)
  else if i.1 = q then eps0 * ω
  else if i.1 = q + 1 then eps0 * ω + 1
  else eps0 * ω + 2

theorem eps0MulPinWitness_realizes (q : ℕ) :
    JointPinsCoreLocation.Realizes (eps0MulPinDemand q) (eps0MulPinWitness q) := by
  have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [eps0MulPinWitness]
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
        · simp [padIdx, eps0MulPinWitness]
        · simp [padIdx, eps0MulPinWitness]
      · change i ≤ 1 at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [padIdx, eps0MulPinWitness]
        · simp [padIdx, eps0MulPinWitness, show ¬ q + 1 + 1 < q by omega,
            show q + 1 + 1 ≠ q by omega]
    · rcases Finset.mem_image.mp hr' with ⟨j, hj, rfl⟩
      have hjq : j < q := Finset.mem_range.mp hj
      rw [dif_pos hjq]
      by_cases hj1 : j + 1 < q
      · have hR : Reach (eps0 * ((j + 1 : ℕ) : O)) (eps0 * ((j + 2 : ℕ) : O)) := by
          simpa using reach_eps0_mul_of_le (q₁ := j + 1) (q₂ := j + 2) (by omega) (by omega) eps0_pos
        exact hR.congr
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0MulPinWitness, hjq])
          (fun i hi => by
            change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
            simp only [padIdx, eps0MulPinWitness, hj1, ↓reduceIte]
            congr 1)
      · have hjeq : j + 1 = q := by omega
        exact (reach_eps0_mul_omega (q := j + 1) (by omega)).congr
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0MulPinWitness, hjq])
          (fun i hi => by
            change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
            simp [padIdx, eps0MulPinWitness, hjeq])

/-- Pointwise-least calibration of `eps0MulPinDemand q`:
every `ε₀ · m` (`1 ≤ m ≤ q`) is pinned at coordinate `m - 1` with roof `ε₀ · ω + 2`. -/
theorem eps0MulPinDemand_pointwiseLeast (q : ℕ) :
    PointwiseLeast (eps0MulPinDemand q) (eps0MulPinWitness q) := by
  refine ⟨eps0MulPinWitness_realizes q, fun w hw => ?_⟩
  let w' : Fin 3 → O := fun j => w ⟨q + j.1, by omega⟩
  have hw' : JointPinsCoreLocation.Realizes shiftDemand w' := by
    refine ⟨fun a b hab => hw.1 (Fin.mk_lt_mk.mpr (by omega)), fun r hr => ?_⟩
    rw [Finset.mem_singleton.mp hr]
    have hshift := hw.2
      ⟨⟨1, by omega⟩,
        (fun i : Fin 2 => (⟨q + i.1, by omega⟩ : Fin (q + 3)),
         fun i : Fin 2 => (⟨q + i.1 + 1, by omega⟩ : Fin (q + 3)))⟩
      (Finset.mem_insert_self _ _)
    refine hshift.congr (fun j hj => ?_) (fun j hj => ?_)
    · change j ≤ 1 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
    · change j ≤ 1 at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
  have hq0 : eps0 * ω ≤ w ⟨q, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 0
  have hq1 : eps0 * ω + 1 ≤ w ⟨q + 1, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 1
  have hq2 : eps0 * ω + 2 ≤ w ⟨q + 2, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 2
  -- Step reach along the chain: `∀ j ≤ q, Reach (w j) (w q)`.
  have hR_to_q : ∀ j : ℕ, (hj : j ≤ q) → Reach (w ⟨j, by omega⟩) (w ⟨q, by omega⟩) := by
    intro j hj
    induction hdiff : q - j generalizing j with
    | zero =>
      have : j = q := by omega
      subst this
      exact reach_refl _
    | succ d ih =>
      have hjq : j < q := by omega
      have hstep_mem :
          (⟨⟨0, by omega⟩,
            (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
             fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩ : RowReq (q + 3)) ∈
          eps0MulPinDemand q := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjq, ?_⟩)
        simp [dif_pos hjq]
      have hstep : Reach (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) :=
        (hw.2 _ hstep_mem).congr
          (fun k hk => by change k ≤ 0 at hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [padIdx])
          (fun k hk => by change k ≤ 0 at hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [padIdx])
      exact reach_trans hstep (ih (j + 1) (by omega) (by omega))
  -- Lower bound on `j < q`: `eps0 * (j + 1) ≤ w j`.
  have hlt_q_bound : ∀ j : ℕ, (hj : j < q) → eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hR := hR_to_q 0 (by omega)
      have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR
        ((by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans hq0)
      simpa using hge
    | succ j ih =>
      intro hj
      have hprev : eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := ih (by omega)
      have hgt : eps0 * ((j + 1 : ℕ) : O) < w ⟨j + 1, by omega⟩ :=
        hprev.trans_lt (hw.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
      by_contra! hlt_next
      have hw_lt_omega : w ⟨j + 1, by omega⟩ < eps0 * ω :=
        hlt_next.trans (eps0_mul_nat_lt_eps0_mul_omega (j + 2))
      have hR_omega : Reach (w ⟨j + 1, by omega⟩) (eps0 * ω) :=
        Reach.lower (hR_to_q (j + 1) (by omega)) hw_lt_omega.le hq0
      rcases reach_eps0_mul_omega_iff.mp hR_omega with heq | ⟨m, _, hwm⟩
      · exact hw_lt_omega.ne heq
      · rw [hwm] at hgt hlt_next
        have h1 : j + 1 < m :=
          Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hgt)
        have h2 : m < j + 2 :=
          Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hlt_next)
        omega
  intro i
  simp only [eps0MulPinWitness]
  split_ifs with hi1 hi2 hi3
  · exact hlt_q_bound i.1 hi1
  · have : i = ⟨q, by omega⟩ := Fin.ext hi2; rwa [this]
  · have : i = ⟨q + 1, by omega⟩ := Fin.ext hi3; rwa [this]
  · have hi_lt : i.1 < q + 3 := i.2
    have : i = ⟨q + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [this]

/-- Every positive multiple `ε₀ · q` (`q ≥ 1`) is pinned below `B` for all `B > ε₀ · ω + 2`
(in particular below `ε₀ · ω + 3` and below `S_E`) unconditionally in ZFC. -/
theorem pinnedBelowIn_eps0_mul_nat_of_gt {q : ℕ} (hq : 1 ≤ q) {B : O} (hB : eps0 * ω + 2 < B) :
    PinnedBelowIn B (eps0 * (q : O)) := by
  let idx : Fin (q + 3) := ⟨q - 1, by omega⟩
  have hval : eps0MulPinWitness q idx = eps0 * (q : O) := by
    simp [eps0MulPinWitness, idx, show q - 1 < q by omega, show q - 1 + 1 = q by omega]
  have htop : eps0MulPinWitness q (Fin.last (q + 2)) = eps0 * ω + 2 := by
    simp [eps0MulPinWitness, Fin.last]
  refine ⟨q + 2, eps0MulPinDemand q, idx,
    ⟨⟨eps0MulPinWitness q, eps0MulPinWitness_realizes q, hval⟩,
      fun w hw => hval ▸ (eps0MulPinDemand_pointwiseLeast q).2 w hw idx⟩,
    eps0MulPinWitness q, eps0MulPinWitness_realizes q, hval, htop.symm ▸ hB⟩

theorem pinnedBelowIn_stageOne_eps0_mul_nat {q : ℕ} (hq : 1 ≤ q) :
    PinnedBelowIn (iterCore ordinal_omegaRegular 1).1 (eps0 * (q : O)) :=
  pinnedBelowIn_eps0_mul_nat_of_gt hq eps0_mul_omega_add_two_lt_stageOne

/-! #### Exact Hard Wall `lh_E(ε₀) = lh_E(ε₀ · ω) = ε₀ · ω + 2` -/

theorem reach_eps0_mul_omega_add_two : Reach (eps0 * ω) (eps0 * ω + 2) := by
  have hS : Shift 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
      (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  simpa using shiftRow_eps0_mul_omega.floor hS 1 le_rfl

theorem reach_eps0_to_eps0_mul_omega_add_two : Reach eps0 (eps0 * ω + 2) :=
  reach_trans reach_eps0_to_eps0_mul_omega reach_eps0_mul_omega_add_two

/-- **`ε₀ · ω + 2` is an exact `HardWallE` unconditionally in ZFC.** -/
theorem hardWallE_eps0_mul_omega_add_two : HardWallE (eps0 * ω + 2) := by
  intro u hu c hc hR
  have hlt12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  have hlt23 : eps0 * ω + 2 < eps0 * ω + 3 := by rw [add_three_eq]; exact lt_add_one _
  have h3c : eps0 * ω + 3 ≤ c := by
    rw [add_three_eq]; exact Order.add_one_le_of_lt hc
  have hR3 : Reach u (eps0 * ω + 3) := Reach.lower hR (hu.trans hlt23.le) h3c
  by_cases hu_le : u ≤ eps0 * ω
  · have hpin : PinnedBelowIn (eps0 * ω + 3) (eps0 * ω) :=
      pinnedBelowIn_eps0_mul_omega_of_gt hlt23
    have hlt := lt_left_top_of_pinnedBelowIn hR3 hpin
    exact not_lt_of_ge hu_le hlt
  · have hu_gt : eps0 * ω < u := not_le.mp hu_le
    have h1_le : eps0 * ω + 1 ≤ u := Order.add_one_le_of_lt hu_gt
    rcases h1_le.eq_or_lt with rfl | h1_lt
    · exact lt_irrefl _ (reach_succ_lt (hlt12.trans hlt23) hR3 (eps0 * ω) (lt_add_one _))
    · have hu_eq : u = eps0 * ω + 2 :=
        le_antisymm hu ((add_two_eq (eps0 * ω)).symm ▸ Order.add_one_le_of_lt h1_lt)
      rw [hu_eq] at hR3
      have hbad := reach_succ_lt hlt23 hR3 (eps0 * ω + 1) hlt12
      rw [← add_two_eq] at hbad
      exact lt_irrefl _ hbad

/-- Exact `lh_E(ε₀) = ε₀ · ω + 2` in ZFC. -/
theorem lh_eps0 : IsGreatest {z : O | Reach eps0 z} (eps0 * ω + 2) := by
  refine ⟨reach_eps0_to_eps0_mul_omega_add_two, fun z hz => ?_⟩
  by_contra! hgt
  have hle : eps0 ≤ eps0 * ω + 2 :=
    ((by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans
      (le_self_add))
  exact hardWallE_eps0_mul_omega_add_two eps0 hle z hgt hz

/-- Exact `lh_E(ε₀ · ω) = ε₀ · ω + 2` in ZFC. -/
theorem lh_eps0_mul_omega : IsGreatest {z : O | Reach (eps0 * ω) z} (eps0 * ω + 2) := by
  refine ⟨reach_eps0_mul_omega_add_two, fun z hz => ?_⟩
  by_contra! hgt
  exact hardWallE_eps0_mul_omega_add_two (eps0 * ω) le_self_add z hgt hz

/-! #### Complete Unconditional ZFC Refutation of `CutLowerData B` for All `B > ε₀` -/

/-- **`CutLowerData B` fails for EVERY `B > ε₀` unconditionally in ZFC:**
- on `(ε₀, ε₀ · ω + 2]`, `Reach ε₀ B` holds so `¬ PinnedBelowIn B ε₀`;
- on `(ε₀ · ω + 2, ∞)`, `shiftRow_eps0_mul_omega` moves an interior pin below `B`,
  refuting `eqBelowTop`. -/
theorem not_cutLowerData_of_gt_eps0 {B : O} (hB : eps0 < B) : ¬ CutLowerData B := by
  intro hcut
  by_cases hle : B ≤ eps0 * ω + 2
  · have hR : Reach eps0 B :=
      Reach.lower reach_eps0_to_eps0_mul_omega_add_two hB.le hle
    exact not_pinnedBelowIn_of_reach hR hB (hcut.pinnedDownIn eps0 hB)
  · have hgt : eps0 * ω + 2 < B := not_le.mp hle
    have heq := hcut.eqBelowTop 1 _ _ shiftRow_eps0_mul_omega (by simpa using hgt) 0 (by omega)
    simp at heq

/-- **Unconditional ZFC refutation of `CutLowerData S_E`**
(removes the `NormalMeasure` assumption from `JointPinsOpusMovingRow.not_cutLowerData_stageOne`). -/
theorem not_cutLowerData_stageOne_zfc :
    ¬ CutLowerData (iterCore ordinal_omegaRegular 1).1 := by
  have hgt : eps0 < (iterCore ordinal_omegaRegular 1).1 :=
    ((by simpa using eps0_mul_nat_lt_eps0_mul_omega 1 : eps0 < eps0 * ω).trans_le
      le_self_add).trans eps0_mul_omega_add_two_lt_stageOne
  exact not_cutLowerData_of_gt_eps0 hgt

end PinningAndHardWall

#print axioms exists_reach_lt_of_shift
#print axioms not_min1E_of_realizes_shift
#print axioms min1E_eps0
#print axioms eps0_ne_first_of_realizes_shift
#print axioms E_eq_of_y_le_eps0_mul_omega
#print axioms eps0_mul_omega_lt_y_of_proper_move
#print axioms eps0_mul_omega_le_first_of_realizes_shift
#print axioms shiftRow_eps0_mul_omega
#print axioms shiftDemand_pointwiseLeast
#print axioms shiftDemand_leastCoord_zero
#print axioms shiftDemand_leastTop
#print axioms eps0_mul_omega_add_two_lt_stageOne
#print axioms eps0PinDemand_pointwiseLeast
#print axioms pinnedBelowIn_eps0_of_gt
#print axioms pinnedBelowIn_stageOne_eps0
#print axioms pinnedBelowIn_eps0_mul_nat_of_gt
#print axioms pinnedBelowIn_stageOne_eps0_mul_nat
#print axioms hardWallE_eps0_mul_omega_add_two
#print axioms lh_eps0
#print axioms lh_eps0_mul_omega
#print axioms not_cutLowerData_of_gt_eps0
#print axioms not_cutLowerData_stageOne_zfc

end LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
