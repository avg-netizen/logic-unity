import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.JointPinsPointwiseLeast
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`E`-Side): `CoordMinimal` Hard-Wall Closure, Unpinned-Parameter Equivalence for `S_min = C_E`, and All-Width `Min1E` No-Start-Move Law

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side
`S_top ≤ S_min ≤ C_E`), unconditionally in ZFC (no normal measure or large-cardinal hypothesis).

## Main results

1. **`CoordMinimal` hard-wall closure & structure of `S_min := coordMinBound hreg`:**
   - `coordMinimal_top_is_hardWallE`: every `CoordMinimal` copy of a finite positive `E`-demand
     has a `HardWallE` top.
   - `coordMinBound_closed_under_reach`, `min1E_coordMinBound`, `coordMinBound_closed_under_lh`:
     `S_min` is closed under `Reach` and `lh_E`, and satisfies `Min1E S_min`.
   - `coordMinimal_snoc_nextSucc`, `nextSucc_lt_coordMinBound`, `coordMinBound_not_covBy`:
     `S_min` is closed under `nextSucc` and is a limit point (with `IsSuccLimit` and
     `Ordinal.cof S_min = ℵ₀` in `Ordinal.{0}`).
   - `coordMinBound_eq_coreLimit_iff_core`, `coordMinBound_eq_coreLimit_iff_stepCore`,
     `coordMinBound_eq_coreLimit_iff_param_closed`, `lh_coordMinBound_lt_stepCore`:
     `S_min = C_E ↔ Core S_min ↔ (stepCore S_min).1 = S_min`, and if `S_min < C_E` then
     `lh_E S_min` exists, is a `HardWallE`, and satisfies `S_min ≤ lh_E S_min < (stepCore S_min).1`.

2. **Per-demand `PinnedBelow` elimination & exact unpinned-parameter equivalence for `S_min = C_E`:**
   - `CoordMinimalParam`, `exists_coordMinimalParam_le`, `coordMinimalParam_lt_core`:
     parameterized coordinatewise-minimal copies exist in ZFC below any realization and lie
     strictly below any core point above the parameter cut.
   - `coordMinimalParam_lt_coordMinBound_of_pinned`, `leastTopParam_lt_coordMinBound_of_pinned`:
     any realizable `ParamDemand S_min` whose parameters are all `PinnedBelow` has every
     `CoordMinimalParam` copy and its `LeastTopParam` strictly below `S_min`.
   - `exists_unpinned_param_of_coordMinBound_lt_coreLimit`: any counterexample to `S_min = C_E`
     must use at least one parameter `p < S_min` with `¬ PinnedBelow p`.
   - `coordMinBound_eq_coreLimit_iff_unpinned_params`: exact iff characterization of `S_min = C_E`
     via `CoordMinimalParam` copies of demands using ONLY unpinned parameters (`¬ PinnedBelow p`).
   - `leastTopParam_lt_coordMinBound_of_lt_omega_mul_two`: unconditional ZFC `< ω * 2` parameter
     closure on `Ordinal.{0}`.

3. **Incomparable-`CoordMinimal` separation for `S_top < S_min`:**
   - `exists_incomparable_coordMinimal_of_stageOne_lt_coordMinBound`: if `S_top < S_min`, some
     finite positive demand `D` admits two coordinatewise-incomparable `CoordMinimal` copies
     `w₁, w₂` with `w₁ (last k) < S_top ≤ w₂ (last k)` and no `PointwiseLeast` copy (`¬ PLAll`).

4. **All-width `Min1E` and `CovBy` no-start-move laws:**
   - `E_restrict_zero`, `not_move_zero_of_min1E`, `not_move_zero_of_covBy`,
     `not_move_zero_at_coordMinBound`, `not_move_zero_at_coreLimit`: for every width `m + 1 ≥ 1`,
     no `E (m + 1)` row starting at a `Min1E` point (including `S_min` and `C_E`) or at a
     successor (`x ⋖ u 0`) can move its 0-th coordinate.

5. **`R1Calculator` checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.JointPinsCoordMinClosure

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### 1. `CoordMinimal` hard-wall closure and structure of `S_min` -/

section CoordMinStructure
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Every `CoordMinimal` copy of a finite positive `E`-demand has a `HardWallE` top.** -/
theorem coordMinimal_top_is_hardWallE {k : ℕ} {D : PosDemand (k + 1)} {w : Fin (k + 1) → Ω}
    (hw : CoordMinimal D w) : JointPinsCoreHardWalls.HardWallE (w (Fin.last k)) := by
  classical
  intro a ha c hc hreach
  let F : Finset Ω := Finset.univ.image w
  have sub (i : Fin (k + 1)) : w i ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ i)
  have low : ∀ p ∈ F, p < c := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hw.1.1.monotone (Fin.le_last i)).trans_lt hc
  obtain ⟨h, rh⟩ := hreach.respond F low
  have hreal : Realizes D (h ∘ w) := hw.1.map sub rh.mono rh.keep
  have hle : ∀ i, (h ∘ w) i ≤ w i := by
    intro i
    by_cases hlt : w i < a
    · simp only [Function.comp_apply, rh.fix (w i) (sub i) hlt, le_rfl]
    · exact ((rh.bound (w i) (sub i)).trans_le (not_lt.mp hlt)).le
  have heq : h ∘ w = w := hw.2 (h ∘ w) hreal hle
  have hlast : h (w (Fin.last k)) = w (Fin.last k) := congrFun heq (Fin.last k)
  have hlt_a : h (w (Fin.last k)) < a := rh.bound _ (sub (Fin.last k))
  rw [hlast] at hlt_a
  exact (not_lt_of_ge ha) hlt_a

/-- **`S_min` is closed under `Reach` (`E 0`).** -/
theorem coordMinBound_closed_under_reach (hreg : OmegaRegular Ω) {a y : Ω}
    (ha : a < coordMinBound hreg) (hreach : Reach a y) : y < coordMinBound hreg := by
  have hmem : a ∈ Set.Iio (coordMinBound hreg) := ha
  rw [Iio_coordMinBound_eq hreg] at hmem
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, w, hw, haw⟩ := hmem
  have hwall : JointPinsCoreHardWalls.HardWallE (w (Fin.last k)) :=
    coordMinimal_top_is_hardWallE hw
  have hyw : y ≤ w (Fin.last k) := by
    by_contra! hlt
    exact hwall a haw y hlt hreach
  have hy_mem : y ∈ coordMinSet := Set.mem_iUnion.mpr ⟨⟨k, D⟩, w, hw, hyw⟩
  rw [← Iio_coordMinBound_eq hreg] at hy_mem
  exact hy_mem

/-- **`S_min` is `Reach`-minimal (`Min1E S_min`).** -/
theorem min1E_coordMinBound (hreg : OmegaRegular Ω) :
    JointPinsCoreHardWalls.Min1E (coordMinBound hreg) := by
  intro a ha hreach
  exact lt_irrefl _ (coordMinBound_closed_under_reach hreg ha hreach)

/-- **`S_min` is closed under `lh_E`.** -/
theorem coordMinBound_closed_under_lh (hreg : OmegaRegular Ω) {a y : Ω}
    (ha : a < coordMinBound hreg) (hy : IsGreatest {z : Ω | Reach a z} y) :
    y < coordMinBound hreg :=
  coordMinBound_closed_under_reach hreg ha hy.1

/-- Lifting a `RowReq (k + 1)` into `RowReq (k + 2)` by leaving the last slot unconstrained. -/
private def liftRowReqOne {k : ℕ} (r : RowReq (k + 1)) : RowReq (k + 2) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

/-- Appending one unconstrained trailing point at `nextSucc (w (Fin.last k))` preserves
`CoordMinimal`. -/
theorem coordMinimal_snoc_nextSucc [NoMaxOrder Ω] {k : ℕ} {D : PosDemand (k + 1)}
    {w : Fin (k + 1) → Ω} (hw : CoordMinimal D w) :
    ∃ (D' : PosDemand (k + 2)) (w' : Fin (k + 2) → Ω),
      CoordMinimal D' w' ∧ w' (Fin.last (k + 1)) = nextSucc (w (Fin.last k)) := by
  classical
  let D' : PosDemand (k + 2) := D.image liftRowReqOne
  let w' : Fin (k + 2) → Ω := fun i =>
    if h : i.1 < k + 1 then w ⟨i.1, h⟩ else nextSucc (w (Fin.last k))
  have hw'_left (i : Fin (k + 1)) : w' ⟨i.1, by omega⟩ = w i := by
    simp only [w', dif_pos i.2]
  have hw'_last : w' (Fin.last (k + 1)) = nextSucc (w (Fin.last k)) := by
    have hnot : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
    simp only [w', dif_neg hnot]
  have hw'_mono : StrictMono w' := by
    intro i j hij
    change i.1 < j.1 at hij
    by_cases hi : i.1 < k + 1 <;> by_cases hj : j.1 < k + 1
    · simp only [w', dif_pos hi, dif_pos hj]
      exact hw.1.1 hij
    · simp only [w', dif_pos hi, dif_neg hj]
      exact (hw.1.1.monotone (Fin.le_last ⟨i.1, hi⟩)).trans_lt (lt_nextSucc (w (Fin.last k)))
    · omega
    · omega
  have hw'_real : Realizes D' w' := by
    refine ⟨hw'_mono, fun r' hr' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    refine (hw.1.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowReqOne, padIdx, dif_pos hi', hw'_left]
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowReqOne, padIdx, dif_pos hi', hw'_left]
  refine ⟨D', w', ⟨hw'_real, fun u hu hule => ?_⟩, hw'_last⟩
  let u₀ : Fin (k + 1) → Ω := fun i => u ⟨i.1, by omega⟩
  have hu₀_real : Realizes D u₀ := by
    refine ⟨fun i j ij => hu.1 (by simpa using ij), fun r hr => ?_⟩
    have hr' : liftRowReqOne r ∈ D' := Finset.mem_image_of_mem liftRowReqOne hr
    refine (hu.2 _ hr').congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowReqOne, padIdx, dif_pos hi', u₀]
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowReqOne, padIdx, dif_pos hi', u₀]
  have hu₀_le : ∀ i, u₀ i ≤ w i := fun i => by
    simpa only [u₀, hw'_left] using hule ⟨i.1, by omega⟩
  have hu₀_eq : u₀ = w := hw.2 u₀ hu₀_real hu₀_le
  funext i
  by_cases hi : i.1 < k + 1
  · have h1 : u₀ ⟨i.1, hi⟩ = w ⟨i.1, hi⟩ := congrFun hu₀_eq ⟨i.1, hi⟩
    simpa only [u₀, w', dif_pos hi] using h1
  · have hlast_eq : i = Fin.last (k + 1) := by ext; simp only [Fin.val_last]; omega
    subst hlast_eq
    have hlt_u : w (Fin.last k) < u (Fin.last (k + 1)) := by
      have hk : u ⟨k, by omega⟩ = w (Fin.last k) := congrFun hu₀_eq (Fin.last k)
      rw [← hk]
      exact hu.1 (show (⟨k, by omega⟩ : Fin (k + 2)).1 < (Fin.last (k + 1)).1 by simp)
    have hge : nextSucc (w (Fin.last k)) ≤ u (Fin.last (k + 1)) := nextSucc_le_of_lt hlt_u
    exact le_antisymm (hw'_last ▸ hule (Fin.last (k + 1))) (hw'_last.symm ▸ hge)

/-- **`S_min` is closed under `nextSucc`.** -/
theorem nextSucc_lt_coordMinBound (hreg : OmegaRegular Ω) {x : Ω}
    (hx : x < coordMinBound hreg) :
    letI : NoMaxOrder Ω := hreg.noMaxOrder
    nextSucc x < coordMinBound hreg := by
  letI : NoMaxOrder Ω := hreg.noMaxOrder
  have hmem : x ∈ Set.Iio (coordMinBound hreg) := hx
  rw [Iio_coordMinBound_eq hreg] at hmem
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, w, hw, hxw⟩ := hmem
  obtain ⟨D', w', hw', hlast⟩ := coordMinimal_snoc_nextSucc hw
  have hnx : nextSucc x ≤ nextSucc (w (Fin.last k)) :=
    nextSucc_le_of_lt (hxw.trans_lt (lt_nextSucc (w (Fin.last k))))
  have hin : nextSucc x ∈ coordMinSet :=
    Set.mem_iUnion.mpr ⟨⟨k + 1, D'⟩, w', hw', hlast.symm ▸ hnx⟩
  rw [← Iio_coordMinBound_eq hreg] at hin
  exact hin

/-- **`S_min` is a limit point (no immediate predecessor).** -/
theorem coordMinBound_not_covBy (hreg : OmegaRegular Ω) {x : Ω} :
    ¬ (x ⋖ coordMinBound hreg) := by
  letI : NoMaxOrder Ω := hreg.noMaxOrder
  intro hcov
  have hlt := nextSucc_lt_coordMinBound hreg hcov.lt
  exact hcov.2 (lt_nextSucc x) hlt

theorem coordMinBound_countable (hreg : OmegaRegular Ω) :
    (Set.Iio (coordMinBound hreg)).Countable := by
  rw [Iio_coordMinBound_eq hreg]
  exact coordMinSet_countable hreg

theorem coordMinBound_eq_coreLimit_iff_core (hreg : OmegaRegular Ω) :
    coordMinBound hreg = coreLimit hreg ↔ Core (coordMinBound hreg) := by
  constructor
  · intro h; rw [h]; exact coreLimit_isCore hreg
  · intro hc
    exact le_antisymm (coordMinBound_le_coreLimit hreg) (coreLimit_least hreg hc)

theorem coordMinBound_eq_coreLimit_iff_stepCore (hreg : OmegaRegular Ω) :
    coordMinBound hreg = coreLimit hreg ↔
      (stepCore hreg (coordMinBound hreg) (coordMinBound_countable hreg)).1 =
        coordMinBound hreg := by
  rw [coordMinBound_eq_coreLimit_iff_core hreg]
  exact core_iff_stepCore_eq hreg (coordMinBound_countable hreg)

theorem coordMinBound_eq_coreLimit_iff_param_closed (hreg : OmegaRegular Ω) :
    coordMinBound hreg = coreLimit hreg ↔
      ∀ k (q : ParamDemand (coordMinBound hreg) (k + 1)) t,
        LeastTopParam q t → t < coordMinBound hreg := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rw [coordMinBound_eq_coreLimit_iff_core hreg, core_iff_param_demands]

/-- If `S_min < C_E`, then `lh_E S_min` exists, is a `HardWallE`, and lies strictly below
`stepCore S_min`. -/
theorem lh_coordMinBound_lt_stepCore (hreg : OmegaRegular Ω)
    (hlt : coordMinBound hreg < coreLimit hreg) :
    ∃ H : Ω,
      IsGreatest {z : Ω | Reach (coordMinBound hreg) z} H ∧
      JointPinsCoreHardWalls.HardWallE H ∧
      coordMinBound hreg ≤ H ∧
      H < (stepCore hreg (coordMinBound hreg) (coordMinBound_countable hreg)).1 := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  set s := coordMinBound hreg
  have hs_cnt : (Set.Iio s).Countable := coordMinBound_countable hreg
  have hnc : ¬ Core s := fun hc => hlt.not_ge (coreLimit_least hreg hc)
  obtain ⟨H, hH⟩ := (JointPinsCoreHardWalls.not_core_iff_exists_lh s).mp hnc
  have hwall : JointPinsCoreHardWalls.HardWallE H :=
    (JointPinsCoreHardWalls.hardWallE_iff_lh_min1E H).mpr ⟨s, min1E_coordMinBound hreg, hH⟩
  have hsH : s ≤ H := JointPinsCoreHardWalls.reach_le hH.1
  have hstep_ne : (stepCore hreg s hs_cnt).1 ≠ s := fun heq =>
    hnc ((core_iff_stepCore_eq hreg hs_cnt).mpr heq)
  have hs_lt_step : s < (stepCore hreg s hs_cnt).1 :=
    lt_of_le_of_ne (le_stepCore hreg s hs_cnt) hstep_ne.symm
  have hs_in : s ∈ stepCoreSet s := by
    haveI : Uncountable Ω := hreg.uncountable
    have hIio : Set.Iio (stepCore hreg s hs_cnt).1 = stepCoreSet s :=
      Iio_leastStrictBound_eq hreg (stepCoreSet_countable hs_cnt)
        (fun hx yx => stepCoreSet_downward hx yx)
    rw [← hIio]
    exact hs_lt_step
  rcases hs_in with h_abs | h_param
  · exact absurd h_abs (lt_irrefl s)
  · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hst⟩ := h_param
    have hHt : H ≤ t := by
      by_contra! htH
      obtain ⟨v, hv, hvt⟩ := ht.1
      let F : Finset Ω := Finset.univ.image v
      have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
      have low : ∀ p ∈ F, p < H := by
        intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact (hv.1.1.monotone (Fin.le_last i)).trans_lt (hvt.symm ▸ htH)
      obtain ⟨h, rh⟩ := hH.1.respond F low
      have hv' : RealizesParam q (h ∘ v) := by
        refine ⟨hv.1.map sub rh.mono rh.keep, fun i p hp => ?_⟩
        have eq := hv.2 i p hp
        change h (v i) = p.1
        rw [eq]
        exact rh.fix p.1 (eq ▸ sub i) p.2
      have hge : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
      have hlt_s : h (v (Fin.last k)) < s := rh.bound _ (sub (Fin.last k))
      exact (not_lt_of_ge (hst.trans hge)) hlt_s
    haveI : Uncountable Ω := hreg.uncountable
    have ht_lt_step : t < (stepCore hreg s hs_cnt).1 :=
      leastStrictBound_gt hreg (stepCoreSet_countable hs_cnt) t
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
    exact ⟨H, hH, hwall, hsH, hHt.trans_lt ht_lt_step⟩

end CoordMinStructure

/-- In `Ordinal.{0}`, `S_min := coordMinBound ordinal_omegaRegular` is a nonzero limit ordinal
with cofinality `ℵ₀`. -/
theorem coordMinBound_isSuccLimit_ordinal :
    Order.IsSuccLimit (coordMinBound ordinal_omegaRegular) := by
  set s : Ordinal.{0} := coordMinBound ordinal_omegaRegular
  have hbot : botElem ordinal_omegaRegular = 0 :=
    le_antisymm (botElem_le ordinal_omegaRegular 0) zero_le
  have h0_lt : (0 : Ordinal.{0}) < s :=
    (pinnedBelow_lt_stageOne ordinal_omegaRegular (pinnedBelow_nat 0)).trans_le
      (stageOne_le_coordMinBound ordinal_omegaRegular)
  rw [Order.isSuccLimit_iff]
  exact ⟨not_isMin_iff.mpr ⟨0, h0_lt⟩, fun x hxs => coordMinBound_not_covBy ordinal_omegaRegular hxs⟩

set_option linter.deprecated false in
theorem coordMinBound_cof_eq_aleph0 :
    Ordinal.cof (coordMinBound ordinal_omegaRegular) = Cardinal.aleph0 := by
  set s : Ordinal.{0} := coordMinBound ordinal_omegaRegular
  have hge : Cardinal.aleph0 ≤ s.cof :=
    Ordinal.aleph0_le_cof.mpr coordMinBound_isSuccLimit_ordinal
  have hs_lt : s < (Cardinal.aleph 1).ord :=
    lt_omega1_of_countable_Iio (coordMinBound_countable ordinal_omegaRegular)
  have hcard : s.card ≤ Cardinal.aleph0 := by
    have hlt1 : s.card < Cardinal.aleph 1 := (Cardinal.lt_ord).mp hs_lt
    have hsucc : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
    rw [← hsucc] at hlt1
    exact Order.le_of_lt_succ hlt1
  exact le_antisymm ((Ordinal.cof_le_card s).trans hcard) hge


/-! ### 2. `CoordMinimalParam`, per-demand `PinnedBelow` elimination, and exact unpinned-parameter iff for `S_min = C_E` -/

section CoordMinParamSection
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `w` is a coordinatewise-minimal realization of the parameterized positive demand `q`:
no realization `u` of `q` is coordinatewise `≤ w` without equaling `w`. -/
def CoordMinimalParam {a : Ω} {k : ℕ} (q : ParamDemand a k) (w : Fin k → Ω) : Prop :=
  RealizesParam q w ∧ ∀ u, RealizesParam q u → (∀ i, u i ≤ w i) → u = w

/-- Every realizable parameterized demand has a `CoordMinimalParam` copy coordinatewise `≤ v`
(unconditional in ZFC via `coordLt_wf`). -/
theorem exists_coordMinimalParam_le {a : Ω} {k : ℕ} {q : ParamDemand a k} {v : Fin k → Ω}
    (hv : RealizesParam q v) :
    ∃ w : Fin k → Ω, CoordMinimalParam q w ∧ ∀ i, w i ≤ v i := by
  let S : Set (Fin k → Ω) := {u | RealizesParam q u ∧ ∀ i, u i ≤ v i}
  obtain ⟨w, ⟨hw, hwv⟩, hmin⟩ := (coordLt_wf (Ω := Ω) k).has_min S ⟨v, hv, fun _ => le_rfl⟩
  refine ⟨w, ⟨hw, fun u hu huw => ?_⟩, hwv⟩
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact hmin u ⟨hu, fun j => (huw j).trans (hwv j)⟩ ⟨huw, i, lt_of_le_of_ne (huw i) hi⟩

/-- Every `CoordMinimalParam` copy of a demand with parameters `< a ≤ c` lies strictly below
any core point `c`. -/
theorem coordMinimalParam_lt_core [NoMaxOrder Ω] {a c : Ω} {k : ℕ}
    {q : ParamDemand a (k + 1)} {w : Fin (k + 1) → Ω}
    (hc : Core c) (hac : a ≤ c) (hw : CoordMinimalParam q w) :
    w (Fin.last k) < c := by
  classical
  by_contra! hle
  obtain ⟨b, hwb⟩ := exists_gt (w (Fin.last k))
  have hcb : c < b := hle.trans_lt hwb
  let F : Finset Ω := Finset.univ.image w
  have sub (i : Fin (k + 1)) : w i ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ i)
  have low : ∀ p ∈ F, p < b := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hw.1.1.1.monotone (Fin.le_last i)).trans_lt hwb
  obtain ⟨h, rh⟩ := (hc b hcb).respond F low
  have hreal : RealizesParam q (h ∘ w) := by
    refine ⟨hw.1.1.map sub rh.mono rh.keep, fun i p hp => ?_⟩
    have eq := hw.1.2 i p hp
    change h (w i) = p.1
    rw [eq]
    exact rh.fix p.1 (eq ▸ sub i) (p.2.trans_le hac)
  have hule : ∀ i, (h ∘ w) i ≤ w i := by
    intro i
    by_cases hlt : w i < c
    · simp only [Function.comp_apply, rh.fix (w i) (sub i) hlt, le_rfl]
    · exact ((rh.bound (w i) (sub i)).trans_le (not_lt.mp hlt)).le
  have heq : h ∘ w = w := hw.2 (h ∘ w) hreal hule
  have hlast : h (w (Fin.last k)) = w (Fin.last k) := congrFun heq (Fin.last k)
  have hlt_c : h (w (Fin.last k)) < c := rh.bound _ (sub (Fin.last k))
  rw [hlast] at hlt_c
  exact (not_lt_of_ge hle) hlt_c

/-- Every `LeastTopParam` is attained by a `CoordMinimalParam` copy. -/
theorem leastTopParam_exists_coordMinimalParam {a : Ω} {k : ℕ} {q : ParamDemand a (k + 1)}
    {t : Ω} (ht : LeastTopParam q t) :
    ∃ w : Fin (k + 1) → Ω, CoordMinimalParam q w ∧ w (Fin.last k) = t := by
  obtain ⟨v, hv, hvt⟩ := ht.1
  obtain ⟨w, hw, hwv⟩ := exists_coordMinimalParam_le hv
  refine ⟨w, hw, le_antisymm ((hwv (Fin.last k)).trans hvt.le) (ht.2 w hw.1)⟩

/-- **Core per-demand `PinnedBelow` elimination lemma:** given any `CoordMinimalParam` copy `w`
of a demand `q : ParamDemand a (k + 1)` (possibly mixing pinned and unpinned parameters),
there exists a parameterized demand `q' : ParamDemand a (m + 1)` using **only** the unpinned
(`¬ PinnedBelow`) parameters of `q` and a `CoordMinimalParam q' u` copy with
`w (Fin.last k) ≤ u (Fin.last m)`. -/
theorem coordMinimalParam_eliminate_pinned {a : Ω} {k : ℕ}
    {q : ParamDemand a (k + 1)} {w : Fin (k + 1) → Ω}
    (hw : CoordMinimalParam q w) :
    ∃ (m : ℕ) (q' : ParamDemand a (m + 1)) (u : Fin (m + 1) → Ω),
      (∀ j p, q'.1 j = some p → ¬ PinnedBelow p.1) ∧
      CoordMinimalParam q' u ∧
      w (Fin.last k) ≤ u (Fin.last m) := by
  classical
  -- Collect all pinned parameters appearing in `q`
  let PinnedIdx : Finset (Fin (k + 1)) :=
    Finset.univ.filter (fun i => ∃ p, q.1 i = some p ∧ PinnedBelow p.1)
  have hpin_wit (i : {i : Fin (k + 1) // i ∈ PinnedIdx}) :
      ∃ (kp : ℕ) (Dp : PosDemand (kp + 1)) (ip : Fin (kp + 1)) (vp : Fin (kp + 1) → Ω),
        Realizes Dp vp ∧ vp ip = w i.1 ∧ ∀ z, Realizes Dp z → w i.1 ≤ z ip := by
    obtain ⟨p, hp, hpb⟩ := (Finset.mem_filter.mp i.2).2
    obtain ⟨kp, Dp, ip, ⟨vp, hvp, hvp_eq⟩, hmin⟩ := hpb
    have hwi : w i.1 = p.1 := hw.1.2 i.1 p hp
    exact ⟨kp, Dp, ip, vp, hvp, hvp_eq.trans hwi.symm, fun z hz => hwi ▸ hmin z hz⟩
  choose kp Dp ip vp hRp heqp hminp using hpin_wit
  -- Form the finite union `G` of `w`'s image and all pinned-parameter witness images
  let G : Finset Ω :=
    (Finset.univ.image w) ∪
      PinnedIdx.attach.biUnion (fun i => Finset.univ.image (vp i))
  have w_sub_G (i : Fin (k + 1)) : w i ∈ G :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have vp_sub_G (i : {i : Fin (k + 1) // i ∈ PinnedIdx}) (j : Fin (kp i + 1)) :
      vp i j ∈ G :=
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨w (Fin.last k), w_sub_G (Fin.last k)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hG_pos.ne'
  let e : Fin (m + 1) ≃o G := G.orderIsoOfFin hm
  let ev : Fin (m + 1) → Ω := fun j => (e j).1
  have surjG : ∀ x ∈ G, ∃ j : Fin (m + 1), ev j = x := by
    intro x hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  -- Complete positive `E`-diagram of `ev`
  let DG : PosDemand (m + 1) := Finset.univ.filter (fun r =>
    E r.1.1 (padIdx ev (ev 0) r.2.1) (padIdx ev (ev 0) r.2.2))
  have hev_real : Realizes DG ev :=
    ⟨fun i j ij => e.strictMono ij, fun r hr => (Finset.mem_filter.mp hr).2⟩
  -- Keep ONLY unpinned parameters of `q` in `q'`
  let param' : Fin (m + 1) → Option (Set.Iio a) := fun j =>
    if h : ∃ i p, q.1 i = some p ∧ p.1 = ev j ∧ ¬ PinnedBelow p.1 then
      some ⟨ev j, by
        obtain ⟨_, p, _, hp_eq, _⟩ := h
        exact hp_eq ▸ p.2⟩
    else none
  let q' : ParamDemand a (m + 1) := (param', DG)
  have hq'_unpinned : ∀ j p, q'.1 j = some p → ¬ PinnedBelow p.1 := by
    intro j p hp
    change param' j = some p at hp
    by_cases h : ∃ i p₀, q.1 i = some p₀ ∧ p₀.1 = ev j ∧ ¬ PinnedBelow p₀.1
    · simp only [param', dif_pos h, Option.some.injEq] at hp
      obtain ⟨_, p₀, _, hp₀_eq, hnp⟩ := h
      have hval : p.1 = p₀.1 := by rw [← hp]; exact hp₀_eq.symm
      exact hval ▸ hnp
    · simp only [param', dif_neg h] at hp
      exact absurd hp (by simp)
  have hev_real_q' : RealizesParam q' ev := by
    refine ⟨hev_real, fun j p hp => ?_⟩
    change param' j = some p at hp
    by_cases h : ∃ i p₀, q.1 i = some p₀ ∧ p₀.1 = ev j ∧ ¬ PinnedBelow p₀.1
    · simp only [param', dif_pos h, Option.some.injEq] at hp
      rw [← hp]
    · simp only [param', dif_neg h] at hp
      exact absurd hp (by simp)
  obtain ⟨u, huMin, hule⟩ := exists_coordMinimalParam_le hev_real_q'
  -- Build the induced map `h : Ω → Ω` sending `ev j ↦ u j` on `G`
  let h : Ω → Ω := fun x =>
    if hx : x ∈ G then u (e.symm ⟨x, hx⟩) else x
  have he (j : Fin (m + 1)) : h (ev j) = u j := by
    have hj : ev j ∈ G := (e j).2
    simp only [h, dif_pos hj]
    have hsym : e.symm ⟨ev j, hj⟩ = j := by
      have : (⟨ev j, hj⟩ : G) = e j := Subtype.ext rfl
      rw [this, e.symm_apply_apply]
    rw [hsym]
  have hleG : ∀ x ∈ G, h x ≤ x := by
    intro x hx
    obtain ⟨j, rfl⟩ := surjG x hx
    rw [he j]
    exact hule j
  have hmonoG : ∀ x ∈ G, ∀ y ∈ G, x < y → h x < h y := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := surjG x hx
    obtain ⟨j, rfl⟩ := surjG y hy
    rw [he i, he j]
    exact huMin.1.1.1 (e.strictMono.lt_iff_lt.mp hxy)
  have hkeepG : ∀ n s₁ s₂, E n s₁ s₂ → (∀ t ≤ n, s₁ t ∈ G ∧ s₂ t ∈ G) →
      E n (h ∘ s₁) (h ∘ s₂) := by
    intro n s₁ s₂ hE inG
    have nm : n < m + 1 := by
      let g : Fin (n + 1) → Fin (m + 1) :=
        fun t => (surjG (s₁ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).1).choose
      have ginj : Function.Injective g := by
        intro i j hij
        have eq1 := (surjG (s₁ i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
        have eq2 := (surjG (s₁ j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
        have ueq : s₁ i.1 = s₁ j.1 := by rw [← eq1, ← eq2]; exact congrArg ev hij
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
        · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
        · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
      simpa using Fintype.card_le_of_injective g ginj
    let φ : Fin (n + 1) → Fin (m + 1) :=
      fun t => (surjG (s₁ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).1).choose
    let ψ : Fin (n + 1) → Fin (m + 1) :=
      fun t => (surjG (s₂ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).2).choose
    have eφ (t : ℕ) (ht : t ≤ n) : ev (φ ⟨t, Nat.lt_succ_of_le ht⟩) = s₁ t :=
      (surjG (s₁ t) (inG t ht).1).choose_spec
    have eψ (t : ℕ) (ht : t ≤ n) : ev (ψ ⟨t, Nat.lt_succ_of_le ht⟩) = s₂ t :=
      (surjG (s₂ t) (inG t ht).2).choose_spec
    let r : RowReq (m + 1) := ⟨⟨n, nm⟩, (φ, ψ)⟩
    have hr : r ∈ DG := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      refine hE.congr (fun t ht => ?_) (fun t ht => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht)]; exact (eφ t ht).symm
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht)]; exact (eψ t ht).symm
    refine (huMin.1.1.2 r hr).congr (fun t ht => ?_) (fun t ht => ?_)
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht), Function.comp_apply]
      rw [← eφ t ht, he]
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht), Function.comp_apply]
      rw [← eψ t ht, he]
  -- Show `h ∘ w` realizes `q`
  have hw_real : RealizesParam q (h ∘ w) := by
    refine ⟨hw.1.1.map w_sub_G hmonoG hkeepG, fun i p hp => ?_⟩
    have hwi : w i = p.1 := hw.1.2 i p hp
    change h (w i) = p.1
    by_cases hpb : PinnedBelow p.1
    · have hi_mem : i ∈ PinnedIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, hp, hpb⟩
      let idx : {i : Fin (k + 1) // i ∈ PinnedIdx} := ⟨i, hi_mem⟩
      have hreal_vp : Realizes (Dp idx) (h ∘ vp idx) :=
        (hRp idx).map (vp_sub_G idx) hmonoG hkeepG
      have hge : w i ≤ h (w i) := by
        have := hminp idx (h ∘ vp idx) hreal_vp
        simpa [Function.comp_apply, heqp idx] using this
      rw [le_antisymm (hleG (w i) (w_sub_G i)) hge, hwi]
    · obtain ⟨j, hj⟩ := surjG (w i) (w_sub_G i)
      have hex : ∃ i₀ p₀, q.1 i₀ = some p₀ ∧ p₀.1 = ev j ∧ ¬ PinnedBelow p₀.1 :=
        ⟨i, p, hp, hwi.symm.trans hj.symm, hpb⟩
      have hparam_j : q'.1 j = some ⟨ev j, by rw [hj, hwi]; exact p.2⟩ := by
        change param' j = _
        simp only [param', dif_pos hex]
      have huj : u j = ev j := huMin.1.2 j _ hparam_j
      rw [← hj, he j, huj, hj, hwi]
  have hw_le : ∀ i, (h ∘ w) i ≤ w i := fun i => hleG (w i) (w_sub_G i)
  have hw_eq : h ∘ w = w := hw.2 (h ∘ w) hw_real hw_le
  obtain ⟨j_last, hj_last⟩ := surjG (w (Fin.last k)) (w_sub_G (Fin.last k))
  have hlast_eq : w (Fin.last k) = u j_last := by
    calc w (Fin.last k) = h (w (Fin.last k)) := (congrFun hw_eq (Fin.last k)).symm
      _ = h (ev j_last) := by rw [hj_last]
      _ = u j_last := he j_last
  exact ⟨m, q', u, hq'_unpinned, huMin, hlast_eq ▸ huMin.1.1.1.monotone (Fin.le_last j_last)⟩

/-- **Per-demand `PinnedBelow` elimination:** if every parameter of `q : ParamDemand S_min (k + 1)`
satisfies `PinnedBelow`, then every `CoordMinimalParam q w` has top strictly below `S_min`
(unconditional in ZFC; no global `PinnedDown S_min` or `PLAll` assumption needed). -/
theorem coordMinimalParam_lt_coordMinBound_of_pinned (hreg : OmegaRegular Ω) {k : ℕ}
    {q : ParamDemand (coordMinBound hreg) (k + 1)} {w : Fin (k + 1) → Ω}
    (hw : CoordMinimalParam q w)
    (hpin : ∀ i p, q.1 i = some p → PinnedBelow p.1) :
    w (Fin.last k) < coordMinBound hreg := by
  classical
  -- Eliminate all pinned parameters via `coordMinimalParam_eliminate_pinned`
  -- Wait: if all parameters of `q` are `PinnedBelow`, `q'` has NO parameters at all!
  let PinnedIdx : Finset (Fin (k + 1)) :=
    Finset.univ.filter (fun i => ∃ p, q.1 i = some p)
  have hpin_wit (i : {i : Fin (k + 1) // i ∈ PinnedIdx}) :
      ∃ (kp : ℕ) (Dp : PosDemand (kp + 1)) (ip : Fin (kp + 1)) (vp : Fin (kp + 1) → Ω),
        Realizes Dp vp ∧ vp ip = w i.1 ∧ ∀ z, Realizes Dp z → w i.1 ≤ z ip := by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp i.2).2
    obtain ⟨kp, Dp, ip, ⟨vp, hvp, hvp_eq⟩, hmin⟩ := hpin i.1 p hp
    have hwi : w i.1 = p.1 := hw.1.2 i.1 p hp
    exact ⟨kp, Dp, ip, vp, hvp, hvp_eq.trans hwi.symm, fun z hz => hwi ▸ hmin z hz⟩
  choose kp Dp ip vp hRp heqp hminp using hpin_wit
  let G : Finset Ω :=
    (Finset.univ.image w) ∪
      PinnedIdx.attach.biUnion (fun i => Finset.univ.image (vp i))
  have w_sub_G (i : Fin (k + 1)) : w i ∈ G :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have vp_sub_G (i : {i : Fin (k + 1) // i ∈ PinnedIdx}) (j : Fin (kp i + 1)) :
      vp i j ∈ G :=
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨w (Fin.last k), w_sub_G (Fin.last k)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hG_pos.ne'
  let e : Fin (m + 1) ≃o G := G.orderIsoOfFin hm
  let ev : Fin (m + 1) → Ω := fun j => (e j).1
  have surjG : ∀ x ∈ G, ∃ j : Fin (m + 1), ev j = x := by
    intro x hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  let DG : PosDemand (m + 1) := Finset.univ.filter (fun r =>
    E r.1.1 (padIdx ev (ev 0) r.2.1) (padIdx ev (ev 0) r.2.2))
  have hev_real : Realizes DG ev :=
    ⟨fun i j ij => e.strictMono ij, fun r hr => (Finset.mem_filter.mp hr).2⟩
  obtain ⟨u, huMin, hule⟩ := exists_coordMinimal_le hev_real
  let h : Ω → Ω := fun x =>
    if hx : x ∈ G then u (e.symm ⟨x, hx⟩) else x
  have he (j : Fin (m + 1)) : h (ev j) = u j := by
    have hj : ev j ∈ G := (e j).2
    simp only [h, dif_pos hj]
    have hsym : e.symm ⟨ev j, hj⟩ = j := by
      have : (⟨ev j, hj⟩ : G) = e j := Subtype.ext rfl
      rw [this, e.symm_apply_apply]
    rw [hsym]
  have hleG : ∀ x ∈ G, h x ≤ x := by
    intro x hx
    obtain ⟨j, rfl⟩ := surjG x hx
    rw [he j]
    exact hule j
  have hmonoG : ∀ x ∈ G, ∀ y ∈ G, x < y → h x < h y := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := surjG x hx
    obtain ⟨j, rfl⟩ := surjG y hy
    rw [he i, he j]
    exact huMin.1.1 (e.strictMono.lt_iff_lt.mp hxy)
  have hkeepG : ∀ n s₁ s₂, E n s₁ s₂ → (∀ t ≤ n, s₁ t ∈ G ∧ s₂ t ∈ G) →
      E n (h ∘ s₁) (h ∘ s₂) := by
    intro n s₁ s₂ hE inG
    have nm : n < m + 1 := by
      let g : Fin (n + 1) → Fin (m + 1) :=
        fun t => (surjG (s₁ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).1).choose
      have ginj : Function.Injective g := by
        intro i j hij
        have eq1 := (surjG (s₁ i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
        have eq2 := (surjG (s₁ j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
        have ueq : s₁ i.1 = s₁ j.1 := by rw [← eq1, ← eq2]; exact congrArg ev hij
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
        · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
        · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
      simpa using Fintype.card_le_of_injective g ginj
    let φ : Fin (n + 1) → Fin (m + 1) :=
      fun t => (surjG (s₁ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).1).choose
    let ψ : Fin (n + 1) → Fin (m + 1) :=
      fun t => (surjG (s₂ t.1) (inG t.1 (Nat.le_of_lt_succ t.2)).2).choose
    have eφ (t : ℕ) (ht : t ≤ n) : ev (φ ⟨t, Nat.lt_succ_of_le ht⟩) = s₁ t :=
      (surjG (s₁ t) (inG t ht).1).choose_spec
    have eψ (t : ℕ) (ht : t ≤ n) : ev (ψ ⟨t, Nat.lt_succ_of_le ht⟩) = s₂ t :=
      (surjG (s₂ t) (inG t ht).2).choose_spec
    let r : RowReq (m + 1) := ⟨⟨n, nm⟩, (φ, ψ)⟩
    have hr : r ∈ DG := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      refine hE.congr (fun t ht => ?_) (fun t ht => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht)]; exact (eφ t ht).symm
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht)]; exact (eψ t ht).symm
    refine (huMin.1.2 r hr).congr (fun t ht => ?_) (fun t ht => ?_)
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht), Function.comp_apply]
      rw [← eφ t ht, he]
    · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le ht), Function.comp_apply]
      rw [← eψ t ht, he]
  have hw_real : RealizesParam q (h ∘ w) := by
    refine ⟨hw.1.1.map w_sub_G hmonoG hkeepG, fun i p hp => ?_⟩
    have hwi : w i = p.1 := hw.1.2 i p hp
    have hi_mem : i ∈ PinnedIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, p, hp⟩
    let idx : {i : Fin (k + 1) // i ∈ PinnedIdx} := ⟨i, hi_mem⟩
    have hreal_vp : Realizes (Dp idx) (h ∘ vp idx) :=
      (hRp idx).map (vp_sub_G idx) hmonoG hkeepG
    have hge : w i ≤ h (w i) := by
      have := hminp idx (h ∘ vp idx) hreal_vp
      simpa [Function.comp_apply, heqp idx] using this
    change h (w i) = p.1
    rw [le_antisymm (hleG (w i) (w_sub_G i)) hge, hwi]
  have hw_eq : h ∘ w = w := hw.2 (h ∘ w) hw_real (fun i => hleG (w i) (w_sub_G i))
  obtain ⟨j_last, hj_last⟩ := surjG (w (Fin.last k)) (w_sub_G (Fin.last k))
  have hlast_eq : w (Fin.last k) = u j_last := by
    calc w (Fin.last k) = h (w (Fin.last k)) := (congrFun hw_eq (Fin.last k)).symm
      _ = h (ev j_last) := by rw [hj_last]
      _ = u j_last := he j_last
  have hmem : w (Fin.last k) ∈ coordMinSet :=
    Set.mem_iUnion.mpr ⟨⟨m, DG⟩, u, huMin, hlast_eq ▸ huMin.1.1.monotone (Fin.le_last j_last)⟩
  rw [← Iio_coordMinBound_eq hreg] at hmem
  exact hmem

/-- **Per-demand `PinnedBelow` elimination for `LeastTopParam`:** if every parameter of
`q : ParamDemand S_min (k + 1)` satisfies `PinnedBelow`, then `LeastTopParam q t → t < S_min`. -/
theorem leastTopParam_lt_coordMinBound_of_pinned (hreg : OmegaRegular Ω) {k : ℕ}
    {q : ParamDemand (coordMinBound hreg) (k + 1)} {t : Ω}
    (ht : LeastTopParam q t)
    (hpin : ∀ i p, q.1 i = some p → PinnedBelow p.1) :
    t < coordMinBound hreg := by
  obtain ⟨w, hw, hwt⟩ := leastTopParam_exists_coordMinimalParam ht
  exact hwt ▸ coordMinimalParam_lt_coordMinBound_of_pinned hreg hw hpin

/-- **Unpinned-parameter obstruction:** if `S_min < C_E`, then some realizable demand
`q : ParamDemand S_min (k + 1)` with `LeastTopParam q t` and `S_min ≤ t` must use at least
one parameter `p < S_min` with `¬ PinnedBelow p`. -/
theorem exists_unpinned_param_of_coordMinBound_lt_coreLimit (hreg : OmegaRegular Ω)
    (hlt : coordMinBound hreg < coreLimit hreg) :
    ∃ (k : ℕ) (q : ParamDemand (coordMinBound hreg) (k + 1)) (t : Ω)
      (i : Fin (k + 1)) (p : Set.Iio (coordMinBound hreg)),
      LeastTopParam q t ∧ coordMinBound hreg ≤ t ∧ q.1 i = some p ∧ ¬ PinnedBelow p.1 := by
  have hnot_closed :
      ¬ ∀ k (q : ParamDemand (coordMinBound hreg) (k + 1)) t,
          LeastTopParam q t → t < coordMinBound hreg := by
    intro hall
    exact hlt.ne ((coordMinBound_eq_coreLimit_iff_param_closed hreg).mpr hall)
  push Not at hnot_closed
  obtain ⟨k, q, t, ht, hst⟩ := hnot_closed
  have hnot_all_pin : ¬ ∀ i p, q.1 i = some p → PinnedBelow p.1 := fun hpin =>
    (not_lt_of_ge hst) (leastTopParam_lt_coordMinBound_of_pinned hreg ht hpin)
  push Not at hnot_all_pin
  obtain ⟨i, p, hp, hnp⟩ := hnot_all_pin
  exact ⟨k, q, t, i, p, ht, hst, hp, hnp⟩

/-- **Exact unpinned-parameter iff characterization of `S_min = C_E`:**
`S_min = C_E` holds iff every `CoordMinimalParam` copy of every demand below `S_min` whose
parameters are ALL unpinned (`¬ PinnedBelow`) has top strictly below `S_min`. -/
theorem coordMinBound_eq_coreLimit_iff_unpinned_params (hreg : OmegaRegular Ω) :
    coordMinBound hreg = coreLimit hreg ↔
      ∀ (k : ℕ) (q : ParamDemand (coordMinBound hreg) (k + 1)) (w : Fin (k + 1) → Ω),
        (∀ i p, q.1 i = some p → ¬ PinnedBelow p.1) →
        CoordMinimalParam q w → w (Fin.last k) < coordMinBound hreg := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro heq k q w _ hw
    rw [heq]
    exact coordMinimalParam_lt_core (coreLimit_isCore hreg) heq.le hw
  · intro hall
    rw [coordMinBound_eq_coreLimit_iff_param_closed hreg]
    intro k q t ht
    obtain ⟨w, hw, hwt⟩ := leastTopParam_exists_coordMinimalParam ht
    obtain ⟨m, q', u, hq'_unp, hu, hwu⟩ := coordMinimalParam_eliminate_pinned hw
    exact (hwt ▸ hwu).trans_lt (hall m q' u hq'_unp hu)

/-- If every parameter of `q` lies below a `PinnedDown` cut `a ≤ S_min`, then
`LeastTopParam q t → t < S_min`. -/
theorem leastTopParam_lt_coordMinBound_of_pinnedDown (hreg : OmegaRegular Ω) {a : Ω}
    (ha : a ≤ coordMinBound hreg) (hpd : PinnedDown a) {k : ℕ}
    {q : ParamDemand a (k + 1)} {t : Ω} (ht : LeastTopParam q t) :
    t < coordMinBound hreg := by
  let q' : ParamDemand (coordMinBound hreg) (k + 1) :=
    (fun i => (q.1 i).map (fun p => ⟨p.1, p.2.trans_le ha⟩), q.2)
  have hreal_iff (v : Fin (k + 1) → Ω) : RealizesParam q' v ↔ RealizesParam q v := by
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨h1, fun i p hp => h2 i ⟨p.1, p.2.trans_le ha⟩ (by simp [q', hp])⟩
    · intro ⟨h1, h2⟩
      refine ⟨h1, fun i p' hp' => ?_⟩
      rcases hqi : q.1 i with _ | p
      · simp [q', hqi] at hp'
      · simp only [q', hqi, Option.map_some, Option.some.injEq] at hp'
        subst hp'
        exact h2 i p hqi
  have ht' : LeastTopParam q' t :=
    ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal_iff v).mpr hv, hvt⟩,
     fun v hv => ht.2 v ((hreal_iff v).mp hv)⟩
  refine leastTopParam_lt_coordMinBound_of_pinned hreg ht' fun i p' hp' => ?_
  rcases hqi : q.1 i with _ | p
  · simp [q', hqi] at hp'
  · simp only [q', hqi, Option.map_some, Option.some.injEq] at hp'
    subst hp'
    exact hpd p.1 p.2

end CoordMinParamSection

/-- **Concrete ZFC `< ω * 2` parameter closure on `Ordinal.{0}`:** every realizable demand
with parameters `< ω * 2` has its `LeastTopParam` strictly below `S_min`. -/
theorem leastTopParam_lt_coordMinBound_of_lt_omega_mul_two {k : ℕ}
    {q : ParamDemand (ω * 2 : Ordinal.{0}) (k + 1)} {t : Ordinal.{0}}
    (ht : LeastTopParam q t) :
    t < coordMinBound ordinal_omegaRegular := by
  have hle : (ω * 2 : Ordinal.{0}) ≤ coordMinBound ordinal_omegaRegular := by
    by_contra! hlt
    have hp : PinnedBelow (coordMinBound ordinal_omegaRegular) :=
      pinnedDown_omega_mul_two _ hlt
    exact (lt_irrefl _) ((pinnedBelow_lt_stageOne ordinal_omegaRegular hp).trans_le
      (stageOne_le_coordMinBound ordinal_omegaRegular))
  exact leastTopParam_lt_coordMinBound_of_pinnedDown ordinal_omegaRegular hle
    pinnedDown_omega_mul_two ht


/-! ### 3. Incomparable-`CoordMinimal` separation for `S_top < S_min` -/

section IncomparableSeparation
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Incomparable-`CoordMinimal` separation:** if `S_top < S_min`, then some finite positive
demand `D` admits two coordinatewise-incomparable `CoordMinimal` copies `w₁, w₂` with
`w₁ (Fin.last k) < S_top ≤ w₂ (Fin.last k)`, and `D` has no `PointwiseLeast` realization
(witnessing `¬ PLAll`). -/
theorem exists_incomparable_coordMinimal_of_stageOne_lt_coordMinBound (hreg : OmegaRegular Ω)
    (hlt : (iterCore hreg 1).1 < coordMinBound hreg) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (w₁ w₂ : Fin (k + 1) → Ω),
      CoordMinimal D w₁ ∧
      CoordMinimal D w₂ ∧
      w₁ (Fin.last k) < (iterCore hreg 1).1 ∧
      (iterCore hreg 1).1 ≤ w₂ (Fin.last k) ∧
      (∃ i : Fin (k + 1), w₂ i < w₁ i) ∧
      (∃ j : Fin (k + 1), w₁ j < w₂ j) ∧
      ¬ ∃ v : Fin (k + 1) → Ω, PointwiseLeast D v := by
  obtain ⟨k, D, w₂, hw₂, hw₂_ge⟩ := (stageOne_lt_coordMinBound_iff hreg).mp hlt
  obtain ⟨t, ht⟩ := exists_leastTop ⟨w₂, hw₂.1⟩
  obtain ⟨w₁, hw₁, hw₁_last⟩ := leastTop_exists_coordMinimal ht
  have hw₁_lt : w₁ (Fin.last k) < (iterCore hreg 1).1 := by
    have hmem : t ∈ Set.Iio (iterCore hreg 1).1 := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, le_rfl⟩
    exact hw₁_last.symm ▸ hmem
  have hne : w₁ ≠ w₂ := fun heq =>
    (not_lt_of_ge hw₂_ge) (heq ▸ hw₁_lt)
  have hnot_le_12 : ¬ ∀ i, w₁ i ≤ w₂ i := fun hle =>
    hne (hw₂.2 w₁ hw₁.1 hle)
  have h12 : ∃ i, w₂ i < w₁ i := by
    push Not at hnot_le_12
    exact hnot_le_12
  have h21 : ∃ j, w₁ j < w₂ j :=
    ⟨Fin.last k, hw₁_lt.trans_le hw₂_ge⟩
  have hno_pl : ¬ ∃ v : Fin (k + 1) → Ω, PointwiseLeast D v := by
    rintro ⟨v, hv⟩
    have h1 : v = w₁ := hw₁.2 v hv.1 (fun i => hv.2 w₁ hw₁.1 i)
    have h2 : v = w₂ := hw₂.2 v hv.1 (fun i => hv.2 w₂ hw₂.1 i)
    exact hne (h1.symm.trans h2)
  exact ⟨k, D, w₁, w₂, hw₁, hw₂, hw₁_lt, hw₂_ge, h12, h21, hno_pl⟩

end IncomparableSeparation

/-! ### 4. All-width `Min1E`, `HardWallE`, and `CovBy` no-start-move laws -/

section AllWidthLaws
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every `E m u v` row restricts to a width-0 `Reach (u 0) (v 0)` relation at coordinate `0`. -/
theorem E_restrict_zero {m : ℕ} {u v : ℕ → Ω} (h : E m u v) : Reach (u 0) (v 0) :=
  h.restrict (φ := fun _ => 0) (fun i j ij jm => by omega) rfl (Nat.zero_le m)

/-- **All-width `Min1E` no-landing law:** no `E m u v` row (for any width `m`) can strictly
increase coordinate `0` into a `Min1E` point. -/
theorem eq_zero_of_min1E_target {m : ℕ} {u v : ℕ → Ω}
    (hmin : JointPinsCoreHardWalls.Min1E (v 0)) (h : E m u v) : u 0 = v 0 := by
  have hle : u 0 ≤ v 0 := h.shape.le 0 (Nat.zero_le m)
  exact le_antisymm hle (not_lt.mp fun hlt => hmin (u 0) hlt (E_restrict_zero h))

/-- **All-width `HardWallE` no-crossing law:** no `E m u v` row (for any width `m`) can move
coordinate `0` from `≤ H` to `> H` across a `HardWallE` point `H`. -/
theorem le_hardWallE_of_le_zero {m : ℕ} {u v : ℕ → Ω} {H : Ω}
    (hwall : JointPinsCoreHardWalls.HardWallE H) (hu : u 0 ≤ H) (h : E m u v) : v 0 ≤ H :=
  not_lt.mp fun hlt => hwall (u 0) hu (v 0) hlt (E_restrict_zero h)

/-- **All-width `HardWallE` no-start-move law:** no `E m u v` row starting at a `HardWallE`
point `u 0` (including any `CoordMinimal` top or `lh_E κ`) can move coordinate `0`. -/
theorem eq_zero_of_hardWallE_source {m : ℕ} {u v : ℕ → Ω}
    (hwall : JointPinsCoreHardWalls.HardWallE (u 0)) (h : E m u v) : u 0 = v 0 :=
  le_antisymm (h.shape.le 0 (Nat.zero_le m)) (le_hardWallE_of_le_zero hwall le_rfl h)

/-- **All-width successor (`CovBy`) no-start-move law:** no `E m u v` row starting at a
successor point `x ⋖ u 0` can move coordinate `0`. -/
theorem eq_zero_of_covBy_source {m : ℕ} {u v : ℕ → Ω} {x : Ω}
    (hcov : x ⋖ u 0) (h : E m u v) : u 0 = v 0 := by
  have hle : u 0 ≤ v 0 := h.shape.le 0 (Nat.zero_le m)
  exact le_antisymm hle (not_lt.mp fun hlt =>
    not_covBy_of_proper_reach (E_restrict_zero h) hlt hcov)

/-- No `E m u v` row can strictly increase coordinate `0` into `S_min`. -/
theorem eq_zero_of_target_coordMinBound (hreg : OmegaRegular Ω) {m : ℕ} {u v : ℕ → Ω}
    (hv : v 0 = coordMinBound hreg) (h : E m u v) : u 0 = v 0 :=
  eq_zero_of_min1E_target (hv ▸ min1E_coordMinBound hreg) h

/-- No `E m u v` row can strictly increase coordinate `0` into `C_E`. -/
theorem eq_zero_of_target_coreLimit (hreg : OmegaRegular Ω) {m : ℕ} {u v : ℕ → Ω}
    (hv : v 0 = coreLimit hreg) (h : E m u v) : u 0 = v 0 :=
  eq_zero_of_min1E_target
    (hv ▸ JointPinsCoreHardWalls.min1E_of_least_core (coreLimit_isCore hreg)
      (fun _ ha => coreLimit_least hreg ha)) h

end AllWidthLaws

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := .oadd .zero 1 .zero
private def oTwo : ONote := .oadd .zero 2 .zero
private def oThree : ONote := .oadd .zero 3 .zero
private def oOmega : ONote := .oadd oOne 1 .zero
private def oOmega2 : ONote := .oadd oOne 2 .zero
private def oOmegaSq : ONote := .oadd oTwo 1 .zero

/-- Below `ε₀`, `endpoint` and `intervalCheck` corroborate the `HardWallE` / `lh` and `CovBy`
boundaries at `ω`, `ω + 1`, `ω · 2`, and `ω^2`:
- `lh(ω) = ω + 1` (`ω ≤₁ ω + 1`, `¬ (ω ≤₁ ω + 2)`, `¬ (ω + 1 ≤₁ ω + 2)`),
- `lh(ω · 2) = ω · 2 + 1` (`ω · 2 ≤₁ ω · 2 + 1`, `¬ (ω · 2 ≤₁ ω · 2 + 2)`),
- `lh(ω^2) = ω^2 + 2` (`ω^2 ≤₁ ω^2 + 2`, `¬ (ω^2 ≤₁ ω^2 + 3)`). -/
theorem r1Calculator_coordMin_checks :
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmega2 = .oadd oOne 2 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨.oadd oOne 1 oOne, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨.oadd oOne 2 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨.oadd oOne 2 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oThree, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsCoordMinClosure

#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinimal_top_is_hardWallE
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_closed_under_reach
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.min1E_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_closed_under_lh
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinimal_snoc_nextSucc
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.nextSucc_lt_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_not_covBy
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_eq_coreLimit_iff_core
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_eq_coreLimit_iff_stepCore
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_eq_coreLimit_iff_param_closed
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.lh_coordMinBound_lt_stepCore
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.exists_coordMinimalParam_le
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinimalParam_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.leastTopParam_exists_coordMinimalParam
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinimalParam_eliminate_pinned
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinimalParam_lt_coordMinBound_of_pinned
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.leastTopParam_lt_coordMinBound_of_pinned
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.exists_unpinned_param_of_coordMinBound_lt_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.coordMinBound_eq_coreLimit_iff_unpinned_params
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.leastTopParam_lt_coordMinBound_of_pinnedDown
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.leastTopParam_lt_coordMinBound_of_lt_omega_mul_two
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.exists_incomparable_coordMinimal_of_stageOne_lt_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.E_restrict_zero
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.eq_zero_of_min1E_target
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.le_hardWallE_of_le_zero
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.eq_zero_of_hardWallE_source
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.eq_zero_of_covBy_source
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.eq_zero_of_target_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.eq_zero_of_target_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsCoordMinClosure.r1Calculator_coordMin_checks
