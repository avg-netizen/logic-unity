import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE: All-Width `LeastTop` Barriers, `lh_E`-Stage Closure,
# Serial Reflection, and the Exact Genuine Mixed-Row Obstruction Criterion

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, Components 1–4).
All theorems are unconditional in ZFC (no normal measure or large-cardinal hypothesis).

## Main results

1. **All-width `LeastTop` barriers & `PinnedDownBelow` rigidity on `E`:**
   - `leastTop_bound_roof_barrier`: For any unparameterized `LeastTop D t` and any width `m`,
     `E m u v → u m ≤ t → v m ≤ t` (equivalently `t < v m → t < u m`).
   - `leastTop_inner_rigid`: For any `LeastTop D t` and any width `m`, if `E m u v`, `i < m`,
     and `v i = t`, then `u i = t`.
   - `E_lt_stageOne_iff`: For every width `m`, `E m u v → (u m < S_E ↔ v m < S_E)`.
   - `pinnedBelowBelow_rigid_at` & `E_eq_at_stageOne_of_pinnedDownBelow`: Under `PinnedDownBelow S_E`,
     every `E m u v` with roof `v m = S_E` is the identity on `0..m`, and consequently
     `Reach S_E (S_E + 1)` holds unconditionally on `Ordinal.{0}` (`reach_stageOne_succ_of_pinnedDownBelow`).

2. **Closure of every stage `S_E^{(n)}` under `Reach` and `lh_E`:**
   - `reach_lt_iterCore`: For every `n : ℕ`, `a < (iterCore hreg n).1 → Reach a y → y < (iterCore hreg n).1`.
   - `min1E_iterCore`: Every stage `(iterCore hreg n).1` is `Min1E`.
   - `lh_lt_iterCore`: Every stage `(iterCore hreg n).1` is closed under `lh_E`.
   - `lh_stageOne_lt_stageTwo`: If `S_E < C_E`, then `lh_E S_E` exists, is a `HardWallE`, and
     satisfies `S_E ≤ lh_E S_E < S_E^{(2)}` (with `S_E < lh_E S_E` on `Ordinal.{0}` under `PinnedDownBelow S_E`).

3. **Serial reflection below `S_E` & Exact Genuine Mixed-Row Obstruction Criterion for `S_E < C_E`:**
   - `serial_reflection_stageOne`: For any `p < S_E` and any `PosDemand (r + 1)` `D_H` realized
     at/above `S_E`, `D_H` has a realization strictly inside `(p, S_E)`.
   - `leastTopParam_lt_stageOne_of_splitFree`: Any realizable `ParamDemand S_E` admitting a
     `SplitFreeAt S_E` realization (every row is purely `< S_E`, purely `≥ S_E`, or a fixed-pin
     `E.param` lift of a valid high-only `E`-row) has `LeastTopParam q t < S_E`.
   - `exists_genuine_mixed_row_of_stageOne_lt_coreLimit`: `S_E < C_E` implies there exists a
     realizable `ParamDemand S_E` `q` with `S_E ≤ LeastTopParam q` such that EVERY realization `v`
     of `q` has a row `r ∈ q.2` vertically straddling `S_E` that is not a fixed-pin `E.param` lift
     of a valid high-only `E`-row.

4. **Parallel unconditional ZFC theorems on `I` (`SubtleOmega.Fact` / `ImageCore`):**
   - `posStageOneI` (`S_I^+`), `posStageOneI_le_coreI`, `posStageOneI_le_stageOneI`.
   - `serial_reflection_posStageOneI`: serial reflection of high positive `Fact`-demands into
     `(p, S_I^+)` for every `p < S_I^+`.
   - `leastCoordFact_not_interior_shift` & `leastTopFact_not_interior_shift`: no `LeastCoordFact`
     realized below `top` (in particular no `LeastTopFact`) can be shifted strictly downward as
     an interior coordinate of a `SubtleOmega.Fact (xs ++ [top]) l`.

5. **`R1Calculator` checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.JointPinsStageOneBarriers

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### 1. All-width `LeastTop` barriers, `PinnedDownBelow` rigidity, and `S_E` roof behavior -/

section StageOneBarriers

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **All-width `LeastTop` bound/roof barrier:** No `E`-row of any width `m` can have
`u m ≤ t < v m` when `t` is the least top of an unparameterized finite positive `E`-demand. -/
theorem leastTop_bound_roof_barrier {k m : ℕ} {D : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop D t) {u v : ℕ → Ω} (hE : E m u v) (hut : u m ≤ t) : v m ≤ t := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f, hf, hftop⟩ := ht.1
  let F : Finset Ω := Finset.univ.image f
  have hmem (i : Fin (k + 1)) : f i ∈ F := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hlow : ∀ p ∈ F, p < v m := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ((hf.1.monotone (Fin.le_last i)).trans_eq hftop).trans_lt hlt
  obtain ⟨h, rh⟩ := hE.respond F hlow
  have hreal : Realizes D (h ∘ f) := hf.map hmem rh.mono rh.keep
  have hle : t ≤ (h ∘ f) (Fin.last k) := ht.2 (h ∘ f) hreal
  have hlt' : (h ∘ f) (Fin.last k) < t := (rh.bound _ (hmem (Fin.last k))).trans_le hut
  exact hlt'.not_ge hle

/-- Contrapositive form of `leastTop_bound_roof_barrier`. -/
theorem leastTop_lt_roof_imp {k m : ℕ} {D : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop D t) {u v : ℕ → Ω} (hE : E m u v) (htv : t < v m) : t < u m := by
  by_contra hle
  rw [not_lt] at hle
  exact htv.not_ge (leastTop_bound_roof_barrier ht hE hle)

/-- **All-width `LeastTop` inner-pin rigidity:** No `E`-row of any width `m` can move an
unparameterized `LeastTop` `t` strictly downward at an inner coordinate `i < m`. -/
theorem leastTop_inner_rigid {k m i : ℕ} {D : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop D t) {u v : ℕ → Ω} (hE : E m u v) (hi : i < m) (hvi : v i = t) :
    u i = t := by
  classical
  have hle : u i ≤ t := hvi ▸ hE.shape.le i hi.le
  rcases hle.eq_or_lt with eq | hlt
  · exact eq
  · exfalso
    obtain ⟨f, hf, hftop⟩ := ht.1
    let F : Finset Ω := Finset.univ.image f
    have hmem (j : Fin (k + 1)) : f j ∈ F := Finset.mem_image_of_mem f (Finset.mem_univ j)
    have htv : t < v m := hvi ▸ hE.shape.right i m hi le_rfl
    have hlow : ∀ p ∈ F, p < v m := by
      intro p hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
      exact ((hf.1.monotone (Fin.le_last j)).trans_eq hftop).trans_lt htv
    obtain ⟨h, rh⟩ := hE.respond F hlow
    have hreal : Realizes D (h ∘ f) := hf.map hmem rh.mono rh.keep
    have htop_le : t ≤ h t := by
      have := ht.2 (h ∘ f) hreal
      simpa [Function.comp_apply, hftop] using this
    have hpin : h t = u i := by
      rw [← hvi]
      exact rh.pin i hi.le (hvi.symm ▸ hftop ▸ hmem (Fin.last k))
    rw [hpin] at htop_le
    exact hlt.not_ge htop_le

/-- Local pinning strictly below `s`: `p` is the least `i`-th coordinate among all realizations
of some finite positive `E`-demand `D` whose top lies strictly below `s`. -/
def PinnedBelowBelow (s p : Ω) : Prop :=
  ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)),
    (∃ v, Realizes D v ∧ v i = p ∧ v (Fin.last k) < s) ∧
    ∀ v, Realizes D v → v (Fin.last k) < s → p ≤ v i

/-- Every point strictly below `s` is locally pinned below `s`. -/
def PinnedDownBelow (s : Ω) : Prop := ∀ p < s, PinnedBelowBelow s p

/-- Every unparameterized `LeastTop` strictly below `s` is `PinnedBelowBelow s`. -/
theorem leastTop_pinnedBelowBelow {k : ℕ} {D : PosDemand (k + 1)} {t s : Ω}
    (ht : LeastTop D t) (hts : t < s) : PinnedBelowBelow s t := by
  obtain ⟨v, hv, hvt⟩ := ht.1
  exact ⟨k, D, Fin.last k, ⟨v, hv, hvt, hvt.symm ▸ hts⟩, fun w hw _ => ht.2 w hw⟩

/-- **Inner-pin rigidity at roof `s`:** If `p` is `PinnedBelowBelow s` and `E m u v` has roof
`v m = s`, then `E m u v` cannot move `p` strictly downward at any inner coordinate `i < m`. -/
theorem pinnedBelowBelow_rigid_at {s p : Ω} (hp : PinnedBelowBelow s p)
    {m i : ℕ} {u v : ℕ → Ω} (hE : E m u v) (hvm : v m = s) (hi : i < m) (hvi : v i = p) :
    u i = p := by
  classical
  have hle : u i ≤ p := hvi ▸ hE.shape.le i hi.le
  rcases hle.eq_or_lt with eq | hlt
  · exact eq
  · exfalso
    obtain ⟨k, D, j, ⟨w, hw, hwj, hwtop⟩, hmin⟩ := hp
    let F : Finset Ω := Finset.univ.image w
    have hmem (l : Fin (k + 1)) : w l ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ l)
    have hlow : ∀ q ∈ F, q < v m := by
      intro q hq
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
      exact ((hw.1.monotone (Fin.le_last l)).trans_lt hwtop).trans_eq hvm.symm
    obtain ⟨h, rh⟩ := hE.respond F hlow
    have hreal : Realizes D (h ∘ w) := hw.map hmem rh.mono rh.keep
    have htop_lt : (h ∘ w) (Fin.last k) < s :=
      (rh.bound _ (hmem (Fin.last k))).trans_le ((hE.shape.le m le_rfl).trans_eq hvm)
    have hple : p ≤ (h ∘ w) j := hmin (h ∘ w) hreal htop_lt
    have hpin : h p = u i := by
      rw [← hvi]
      exact rh.pin i hi.le (hvi.symm ▸ hwj ▸ hmem j)
    simp only [Function.comp_apply, hwj, hpin] at hple
    exact hlt.not_ge hple

/-- **All-width horizontal barrier at stage 1 (`S_E`):** For any width `m`, an `E`-row has
`u m < S_E` iff it has `v m < S_E`. -/
theorem E_lt_stageOne_iff (hreg : OmegaRegular Ω) {m : ℕ} {u v : ℕ → Ω} (hE : E m u v) :
    u m < (iterCore hreg 1).1 ↔ v m < (iterCore hreg 1).1 := by
  constructor
  · intro hum
    have hmem : u m ∈ Set.Iio (iterCore hreg 1).1 := hum
    rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
    obtain ⟨⟨k, D⟩, t, ht, hut⟩ := Set.mem_iUnion.mp hmem
    have hvt : v m ≤ t := leastTop_bound_roof_barrier ht hE hut
    have ht_lt : t < (iterCore hreg 1).1 := by
      have : t ∈ Set.Iio (iterCore hreg 1).1 := by
        rw [Iio_iterCore_one_eq_leastTops hreg]
        exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, le_rfl⟩
      exact this
    exact hvt.trans_lt ht_lt
  · intro hvm
    exact (hE.shape.le m le_rfl).trans_lt hvm

/-- **Full `E`-rigidity at roof `S_E` under `PinnedDownBelow S_E`:** Every `E`-row of any width
`m` with roof `v m = S_E` fixes every coordinate `i ≤ m`. -/
theorem E_eq_at_stageOne_of_pinnedDownBelow (hreg : OmegaRegular Ω)
    (hpin : PinnedDownBelow (iterCore hreg 1).1)
    {m : ℕ} {u v : ℕ → Ω} (hE : E m u v) (hvm : v m = (iterCore hreg 1).1) :
    ∀ i ≤ m, u i = v i := by
  intro i hi
  rcases hi.eq_or_lt with h_eq | hlt
  · subst h_eq
    have hle : u i ≤ (iterCore hreg 1).1 := hvm ▸ hE.shape.le i le_rfl
    rcases hle.eq_or_lt with eq | hum
    · exact eq.trans hvm.symm
    · exact absurd ((E_lt_stageOne_iff hreg hE).mp hum) (by rw [hvm]; exact lt_irrefl _)
  · have hvi_lt : v i < (iterCore hreg 1).1 := hvm ▸ hE.shape.right i m hlt le_rfl
    exact pinnedBelowBelow_rigid_at (hpin (v i) hvi_lt) hE hvm hlt rfl

/-- Helper: lifting a `RowReq (k + 1)` into `RowReq (k + 2)` by embedding `Fin (k + 1)` into
`Fin (k + 2)` via `Fin.castSucc`. -/
def liftRowSucc {k : ℕ} (r : RowReq (k + 1)) : RowReq (k + 2) :=
  ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.isLt⟩, (Fin.castSucc ∘ r.2.1, Fin.castSucc ∘ r.2.2)⟩

/-- Stage 1 (`S_E`) has no maximum element below it (`∀ p < S_E, ∃ q < S_E, p < q`). -/
theorem stageOne_isLimit (hreg : OmegaRegular Ω) :
    ∀ p < (iterCore hreg 1).1, ∃ q < (iterCore hreg 1).1, p < q := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro p hp
  have hmem : p ∈ Set.Iio (iterCore hreg 1).1 := hp
  rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
  obtain ⟨⟨k, D⟩, t, ht, hpt⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨v, hv, hvt⟩ := ht.1
  obtain ⟨t', htt'⟩ := exists_gt t
  let D' : PosDemand (k + 2) := D.image liftRowSucc
  let v' : Fin (k + 2) → Ω := Fin.snoc v t'
  have hv'_real : Realizes D' v' := by
    refine ⟨?_, fun r hr => ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last]
          exact ((hv.1.monotone (Fin.le_last i')).trans_eq hvt).trans_lt htt'
        | cast j' =>
          simp only [v', Fin.snoc_castSucc]
          exact hv.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
      have hE₀ := hv.2 r₀ hr₀
      refine hE₀.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowSucc, padIdx, dif_pos hi', Function.comp_apply, v', Fin.snoc_castSucc]
      · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowSucc, padIdx, dif_pos hi', Function.comp_apply, v', Fin.snoc_castSucc]
  obtain ⟨q, hq⟩ := exists_leastTop ⟨v', hv'_real⟩
  have hq_lt : q < (iterCore hreg 1).1 := by
    have : q ∈ Set.Iio (iterCore hreg 1).1 := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨k + 1, D'⟩, q, hq, le_rfl⟩
    exact this
  obtain ⟨w, hw, hwq⟩ := hq.1
  let w₀ : Fin (k + 1) → Ω := fun i => w (Fin.castSucc i)
  have hw₀_real : Realizes D w₀ := by
    refine ⟨fun i j hij => hw.1 (Fin.castSucc_lt_castSucc_iff.mpr hij), fun r₀ hr₀ => ?_⟩
    have hE' := hw.2 (liftRowSucc r₀) (Finset.mem_image_of_mem liftRowSucc hr₀)
    refine hE'.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowSucc, padIdx, dif_pos hi', Function.comp_apply, w₀]
    · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowSucc, padIdx, dif_pos hi', Function.comp_apply, w₀]
  have ht_le : t ≤ w (Fin.castSucc (Fin.last k)) := ht.2 w₀ hw₀_real
  have ht_lt_q : t < q :=
    ht_le.trans_lt (hwq ▸ hw.1 (Fin.castSucc_lt_last (Fin.last k)))
  exact ⟨q, hq_lt, hpt.trans_lt ht_lt_q⟩

/-- **Successor `Reach` at `S_E` under `PinnedDownBelow S_E` (general well-order):**
If `S_E ⋖ c` and `PinnedDownBelow S_E`, then `Reach S_E c`. -/
theorem reach_stageOne_covBy_of_pinnedDownBelow (hreg : OmegaRegular Ω)
    (hpin : PinnedDownBelow (iterCore hreg 1).1) {c : Ω}
    (hcov : (iterCore hreg 1).1 ⋖ c) :
    Reach (iterCore hreg 1).1 c := by
  classical
  set s := (iterCore hreg 1).1
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hcov.lt.le⟩, fun F hlow => ?_⟩
  have hle_s : ∀ p ∈ F, p ≤ s := fun p hp => hcov.le_of_lt (hlow p hp)
  let F' : Finset Ω := F.erase s
  have hF'_lt : ∀ p ∈ F', p < s := fun p hp =>
    lt_of_le_of_ne (hle_s p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
  have hq_ex : ∃ q < s, ∀ p ∈ F', p < q := by
    rcases F'.eq_empty_or_nonempty with hEmp | hNe
    · have hs_pos : ∃ x, x < s := by
        obtain ⟨k, D, t, ht⟩ : ∃ (k : ℕ) (D : PosDemand (k + 1)) (t : Ω), LeastTop D t := by
          obtain ⟨t, ht⟩ := exists_leastTop (D := (∅ : PosDemand 1))
            ⟨fun _ => botElem hreg, fun i j hij => absurd hij (by omega), by simp⟩
          exact ⟨0, ∅, t, ht⟩
        have ht_lt : t < s := by
          have : t ∈ Set.Iio s := by
            rw [Iio_iterCore_one_eq_leastTops hreg]
            exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, le_rfl⟩
          exact this
        exact ⟨t, ht_lt⟩
      obtain ⟨x, hx⟩ := hs_pos
      exact ⟨x, hx, by simp [hEmp]⟩
    · let m := F'.max' hNe
      have hm_lt : m < s := hF'_lt m (Finset.max'_mem F' hNe)
      obtain ⟨q, hqs, hmq⟩ := stageOne_isLimit hreg m hm_lt
      exact ⟨q, hqs, fun p hp => (Finset.le_max' F' p hp).trans_lt hmq⟩
  obtain ⟨q, hqs, hqgt⟩ := hq_ex
  let h : Ω → Ω := fun p => if p = s then q else p
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp r hr hpr
    have hps : p < s := hpr.trans_le (hle_s r hr)
    have hp_ne : p ≠ s := hps.ne
    by_cases hrs : r = s
    · subst hrs
      simp only [h, if_neg hp_ne, if_pos rfl]
      exact hqgt p (Finset.mem_erase.mpr ⟨hp_ne, hp⟩)
    · simp only [h, if_neg hp_ne, if_neg hrs]
      exact hpr
  · intro p hp hps
    simp only [h, if_neg hps.ne]
  · intro i hi hmem
    exact absurd (hlow _ hmem) (lt_irrefl _)
  · intro p hp
    by_cases hps : p = s
    · simp only [h, if_pos hps]; exact hqs
    · simp only [h, if_neg hps]; exact lt_of_le_of_ne (hle_s p hp) hps
  · intro m u v hE inF
    have hvm_le : v m ≤ s := hle_s (v m) (inF m le_rfl).2
    rcases hvm_le.eq_or_lt with hvm_eq | hvm_lt
    · have heq : ∀ i ≤ m, u i = v i :=
        E_eq_at_stageOne_of_pinnedDownBelow hreg hpin hE hvm_eq
      have hmono : ∀ i j, i < j → j ≤ m → (h ∘ u) i < (h ∘ u) j := by
        intro i j hij hjm
        have hvj_le : v j ≤ s := by
          rcases hjm.eq_or_lt with rfl | hjlt
          · exact hvm_eq.le
          · exact (hE.shape.right j m hjlt le_rfl).le.trans_eq hvm_eq
        have hui_lt_s : u i < s :=
          (hE.shape.left i j hij hjm).trans_le ((hE.shape.le j hjm).trans hvj_le)
        have hui_ne : u i ≠ s := hui_lt_s.ne
        by_cases huj_s : u j = s
        · simp only [Function.comp_apply, h, if_neg hui_ne, if_pos huj_s]
          exact hqgt (u i) (Finset.mem_erase.mpr ⟨hui_ne, (inF i (hij.le.trans hjm)).1⟩)
        · simp only [Function.comp_apply, h, if_neg hui_ne, if_neg huj_s]
          exact hE.shape.left i j hij hjm
      exact (E.refl hmono).congr (fun _ _ => rfl) (fun i hi => by simp [heq i hi])
    · refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hui_lt : u i < s := by
          have := hE.shape.le i hi
          rcases hi.eq_or_lt with rfl | hlt
          · exact this.trans_lt hvm_lt
          · exact this.trans_lt ((hE.shape.right i m hlt le_rfl).trans hvm_lt)
        simp only [Function.comp_apply, h, if_neg hui_lt.ne]
      · have hvi_lt : v i < s := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hvm_lt
          · exact (hE.shape.right i m hlt le_rfl).trans hvm_lt
        simp only [Function.comp_apply, h, if_neg hvi_lt.ne]

/-- **Successor `Reach` at `S_E` on `Ordinal.{0}` under `PinnedDownBelow S_E`:**
`PinnedDownBelow S_E → Reach S_E (S_E + 1)`. -/
theorem reach_stageOne_succ_of_pinnedDownBelow
    (hpin : PinnedDownBelow (iterCore ordinal_omegaRegular 1).1) :
    Reach (iterCore ordinal_omegaRegular 1).1 ((iterCore ordinal_omegaRegular 1).1 + 1) :=
  reach_stageOne_covBy_of_pinnedDownBelow ordinal_omegaRegular hpin (Order.covBy_succ _)

end StageOneBarriers

/-! ### 2. Closure of every stage `S_E^{(n)}` under `Reach` and `lh_E` -/

section StageLhClosure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Every stage `(iterCore hreg n).1` is closed under `Reach`:**
if `a < (iterCore hreg n).1` and `Reach a y`, then `y < (iterCore hreg n).1`. -/
theorem reach_lt_iterCore (hreg : OmegaRegular Ω) :
    ∀ (n : ℕ) {a y : Ω}, a < (iterCore hreg n).1 → Reach a y → y < (iterCore hreg n).1
  | 0, a, _, ha, _ => absurd ha (not_lt_of_ge (botElem_le hreg a))
  | n + 1, a, y, ha, hR => by
    classical
    haveI : Uncountable Ω := hreg.uncountable
    by_cases han : a < (iterCore hreg n).1
    · exact (reach_lt_iterCore hreg n han hR).trans_le
        (le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2)
    · rw [not_lt] at han
      have hmem : a ∈ stepCoreSet (iterCore hreg n).1 := by
        have hIio : Set.Iio (iterCore hreg (n + 1)).1 = stepCoreSet (iterCore hreg n).1 :=
          Iio_leastStrictBound_eq hreg (stepCoreSet_countable (iterCore hreg n).2)
            (fun hx yx => stepCoreSet_downward hx yx)
        rw [← hIio]
        exact ha
      rcases hmem with hlt | hU
      · exact absurd hlt (not_lt.mpr han)
      · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hat⟩ := hU
        have hyt : y ≤ t := by
          by_contra hty
          rw [not_le] at hty
          obtain ⟨v, ⟨hv, hvp⟩, hvt⟩ := ht.1
          let F : Finset Ω := Finset.univ.image v
          have hmemF (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
          have hlow : ∀ p ∈ F, p < y := by
            intro p hp
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
            exact ((hv.1.monotone (Fin.le_last i)).trans_eq hvt).trans_lt hty
          obtain ⟨h, rh⟩ := hR.respond F hlow
          have hreal : RealizesParam q (h ∘ v) := by
            refine ⟨hv.map hmemF rh.mono rh.keep, fun i p hip => ?_⟩
            have hvi : v i = p.1 := hvp i p hip
            have hpa : p.1 < a := p.2.trans_le han
            simp only [Function.comp_apply, hvi]
            exact rh.fix p.1 (hvi ▸ hmemF i) hpa
          have htle : t ≤ (h ∘ v) (Fin.last k) := ht.2 (h ∘ v) hreal
          have hlt' : (h ∘ v) (Fin.last k) < t :=
            (rh.bound _ (hmemF (Fin.last k))).trans_le hat
          exact hlt'.not_ge htle
        have ht_lt : t < (iterCore hreg (n + 1)).1 :=
          leastStrictBound_gt hreg (stepCoreSet_countable (iterCore hreg n).2) t
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
        exact hyt.trans_lt ht_lt

/-- **Every stage `(iterCore hreg n).1` is `Reach`-minimal (`Min1E`).** -/
theorem min1E_iterCore (hreg : OmegaRegular Ω) (n : ℕ) :
    JointPinsCoreHardWalls.Min1E (iterCore hreg n).1 := by
  intro u hu hR
  exact (reach_lt_iterCore hreg n hu hR).ne rfl

/-- **Every stage `(iterCore hreg n).1` is closed under `lh_E`.** -/
theorem lh_lt_iterCore (hreg : OmegaRegular Ω) (n : ℕ) {a y : Ω}
    (ha : a < (iterCore hreg n).1) (hy : IsGreatest {z : Ω | Reach a z} y) :
    y < (iterCore hreg n).1 :=
  reach_lt_iterCore hreg n ha hy.1

/-- **Stage-2 bound on `lh_E S_E`:** If `S_E < C_E`, then `lh_E S_E` exists, is a `HardWallE`,
and satisfies `S_E ≤ lh_E S_E < S_E^{(2)}`. -/
theorem lh_stageOne_lt_stageTwo (hreg : OmegaRegular Ω)
    (hlt : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ H : Ω, IsGreatest {z : Ω | Reach (iterCore hreg 1).1 z} H ∧
      (iterCore hreg 1).1 ≤ H ∧ H < (iterCore hreg 2).1 ∧
      JointPinsCoreHardWalls.HardWallE H := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hnc : ¬ Core (iterCore hreg 1).1 := fun hc =>
    hlt.not_ge (coreLimit_least hreg hc)
  obtain ⟨H, hH⟩ := (JointPinsCoreHardWalls.not_core_iff_exists_lh (iterCore hreg 1).1).mp hnc
  have h12 : (iterCore hreg 1).1 < (iterCore hreg 2).1 := by
    have hle : (iterCore hreg 1).1 ≤ (iterCore hreg 2).1 :=
      le_stepCore hreg (iterCore hreg 1).1 (iterCore hreg 1).2
    rcases hle.eq_or_lt with heq | hlt'
    · exact absurd ((stageOne_eq_coreLimit_iff hreg).mpr heq.symm) hlt.ne
    · exact hlt'
  have hS_le_H : (iterCore hreg 1).1 ≤ H :=
    JointPinsCoreHardWalls.reach_le hH.1
  have hH_lt_2 : H < (iterCore hreg 2).1 := lh_lt_iterCore hreg 2 h12 hH
  have hHW : JointPinsCoreHardWalls.HardWallE H :=
    (JointPinsCoreHardWalls.hardWallE_iff_lh_min1E H).mpr ⟨_, min1E_iterCore hreg 1, hH⟩
  exact ⟨H, hH, hS_le_H, hH_lt_2, hHW⟩

/-- On `Ordinal.{0}`, if `S_E < C_E` and `PinnedDownBelow S_E`, then `S_E < lh_E S_E < S_E^{(2)}`. -/
theorem stageOne_lt_lh_lt_stageTwo_of_pinnedDownBelow
    (hlt : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular)
    (hpin : PinnedDownBelow (iterCore ordinal_omegaRegular 1).1) :
    ∃ H : Ordinal.{0}, IsGreatest {z : Ordinal.{0} | Reach (iterCore ordinal_omegaRegular 1).1 z} H ∧
      (iterCore ordinal_omegaRegular 1).1 < H ∧ H < (iterCore ordinal_omegaRegular 2).1 ∧
      JointPinsCoreHardWalls.HardWallE H := by
  obtain ⟨H, hH, -, hH2, hHW⟩ := lh_stageOne_lt_stageTwo ordinal_omegaRegular hlt
  have hR : Reach (iterCore ordinal_omegaRegular 1).1 ((iterCore ordinal_omegaRegular 1).1 + 1) :=
    reach_stageOne_succ_of_pinnedDownBelow hpin
  exact ⟨H, hH, (lt_add_one _).trans_le (hH.2 hR), hH2, hHW⟩

end StageLhClosure

/-! ### 3. Serial reflection below `S_E` and exact genuine mixed-row obstruction criterion -/

section SerialReflectionAndMixedRow

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Lift a `RowReq a` into `RowReq (a + b)` on the left block `0 .. a - 1`. -/
def liftRowLeft {a b : ℕ} (r : RowReq a) : RowReq (a + b) :=
  ⟨⟨r.1.1, Nat.lt_of_lt_of_le r.1.isLt (Nat.le_add_right a b)⟩,
   (Fin.castAdd b ∘ r.2.1, Fin.castAdd b ∘ r.2.2)⟩

/-- Lift a `RowReq b` into `RowReq (a + b)` on the right block `a .. a + b - 1`. -/
def liftRowRight {a b : ℕ} (r : RowReq b) : RowReq (a + b) :=
  ⟨⟨r.1.1, Nat.lt_of_lt_of_le r.1.isLt (Nat.le_add_left b a)⟩,
   (Fin.natAdd a ∘ r.2.1, Fin.natAdd a ∘ r.2.2)⟩

/-- **Serial reflection below `S_E`:** For any `p < S_E` and any finite positive `E`-demand
`D_H` on `r + 1` points realized at/above `S_E` (i.e., `S_E ≤ v_H 0`), `D_H` has a realization
`u` strictly inside `(p, S_E)`. -/
theorem serial_reflection_stageOne (hreg : OmegaRegular Ω) {p : Ω}
    (hp : p < (iterCore hreg 1).1) {r : ℕ} {D_H : PosDemand (r + 1)}
    {v_H : Fin (r + 1) → Ω} (hv_H : Realizes D_H v_H)
    (hhigh : (iterCore hreg 1).1 ≤ v_H 0) :
    ∃ u : Fin (r + 1) → Ω, Realizes D_H u ∧ p < u 0 ∧ u (Fin.last r) < (iterCore hreg 1).1 := by
  classical
  set s := (iterCore hreg 1).1
  have hp_mem : p ∈ Set.Iio s := hp
  rw [Iio_iterCore_one_eq_leastTops hreg] at hp_mem
  obtain ⟨⟨k, D_p⟩, t_p, ht_p, hpt_p⟩ := Set.mem_iUnion.mp hp_mem
  have ht_p_lt : t_p < s := by
    have : t_p ∈ Set.Iio s := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨k, D_p⟩, t_p, ht_p, le_rfl⟩
    exact this
  obtain ⟨v_p, hv_p, hv_ptop⟩ := ht_p.1
  let D_sum : PosDemand ((k + 1) + (r + 1)) :=
    D_p.image (liftRowLeft (b := r + 1)) ∪ D_H.image (liftRowRight (a := k + 1))
  let v_sum : Fin ((k + 1) + (r + 1)) → Ω := Fin.append v_p v_H
  have hv_sum_mono : StrictMono v_sum := by
    intro i j hij
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [v_sum, Fin.append_left]
        exact hv_p.1 (Fin.lt_def.mpr (show i₁.1 < j₁.1 from hij))
      | right j₂ =>
        simp only [v_sum, Fin.append_left, Fin.append_right]
        have h1 : v_p i₁ ≤ t_p := (hv_p.1.monotone (Fin.le_last i₁)).trans_eq hv_ptop
        have h2 : s ≤ v_H j₂ := hhigh.trans (hv_H.1.monotone (Fin.zero_le j₂))
        exact (h1.trans_lt ht_p_lt).trans_le h2
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ =>
        have h1 : k + 1 + i₂.1 < j₁.1 := hij
        have h2 : j₁.1 < k + 1 := j₁.2
        omega
      | right j₂ =>
        simp only [v_sum, Fin.append_right]
        have h1 : k + 1 + i₂.1 < k + 1 + j₂.1 := hij
        exact hv_H.1 (Fin.lt_def.mpr (by omega))
  have hv_sum_real : Realizes D_sum v_sum := by
    refine ⟨hv_sum_mono, fun row hrow => ?_⟩
    rcases Finset.mem_union.mp hrow with hL | hR
    · obtain ⟨row₀, hrow₀, rfl⟩ := Finset.mem_image.mp hL
      refine (hv_p.2 row₀ hrow₀).congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowLeft, padIdx, dif_pos hi', Function.comp_apply, v_sum, Fin.append_left]
      · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowLeft, padIdx, dif_pos hi', Function.comp_apply, v_sum, Fin.append_left]
    · obtain ⟨row₀, hrow₀, rfl⟩ := Finset.mem_image.mp hR
      refine (hv_H.2 row₀ hrow₀).congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowRight, padIdx, dif_pos hi', Function.comp_apply, v_sum, Fin.append_right]
      · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowRight, padIdx, dif_pos hi', Function.comp_apply, v_sum, Fin.append_right]
  have hsum_eq : (k + 1) + (r + 1) = (k + 1 + r) + 1 := by omega
  let eFin : Fin ((k + 1) + (r + 1)) ≃ Fin ((k + 1 + r) + 1) := finCongr hsum_eq
  -- Use `exists_leastTop` directly on `k + 1 + r + 1` via `D_sum` (since `(k + 1) + (r + 1) = (k + 1 + r) + 1` definitionally!).
  obtain ⟨t_sum, ht_sum⟩ := exists_leastTop (k := k + 1 + r) (D := D_sum) ⟨v_sum, hv_sum_real⟩
  have ht_sum_lt : t_sum < s := by
    have : t_sum ∈ Set.Iio s := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨k + 1 + r, D_sum⟩, t_sum, ht_sum, le_rfl⟩
    exact this
  obtain ⟨w, hw, hwtop⟩ := ht_sum.1
  let w_L : Fin (k + 1) → Ω := fun i => w (Fin.castAdd (r + 1) i)
  let w_R : Fin (r + 1) → Ω := fun j => w (Fin.natAdd (k + 1) j)
  have hw_L_real : Realizes D_p w_L := by
    refine ⟨fun i j hij => hw.1 (Fin.lt_def.mpr (show i.1 < j.1 from hij)), fun row₀ hrow₀ => ?_⟩
    have hE := hw.2 (liftRowLeft (b := r + 1) row₀)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrow₀))
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowLeft, padIdx, dif_pos hi', Function.comp_apply, w_L]
    · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowLeft, padIdx, dif_pos hi', Function.comp_apply, w_L]
  have hw_R_real : Realizes D_H w_R := by
    refine ⟨fun i j hij => hw.1 (Fin.lt_def.mpr (show k + 1 + i.1 < k + 1 + j.1 by have := Fin.lt_def.mp hij; omega)), fun row₀ hrow₀ => ?_⟩
    have hE := hw.2 (liftRowRight (a := k + 1) row₀)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrow₀))
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowRight, padIdx, dif_pos hi', Function.comp_apply, w_R]
    · have hi' : i < row₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRowRight, padIdx, dif_pos hi', Function.comp_apply, w_R]
  have hp_lt_wR0 : p < w_R 0 := by
    have h1 : p ≤ w_L (Fin.last k) := hpt_p.trans (ht_p.2 w_L hw_L_real)
    have h2 : w_L (Fin.last k) < w_R 0 := hw.1 (Fin.lt_def.mpr (by simp [Fin.last]))
    exact h1.trans_lt h2
  have hwR_last : w_R (Fin.last r) < s := by
    have heq : Fin.natAdd (k + 1) (Fin.last r) = Fin.last (k + 1 + r) := by
      ext; simp [Fin.last]
    change w (Fin.natAdd (k + 1) (Fin.last r)) < s
    rw [heq, hwtop]
    exact ht_sum_lt
  exact ⟨w_R, hw_R_real, hp_lt_wR0, hwR_last⟩

/-- Iterated `E.param`: prepending `c` fixed strictly increasing points `< u c` to an `E`-row
of width `m` yields an `E`-row of width `c + m`. -/
theorem E_param_iter :
    ∀ (c m : ℕ) (u v : ℕ → Ω),
      (∀ i < c, u i = v i) →
      (∀ i j, i < j → j < c → u i < u j) →
      (∀ i < c, u i < u c) →
      E m (fun j => u (j + c)) (fun j => v (j + c)) →
      E (c + m) u v
  | 0, m, u, v, _, _, _, hE => by
    simpa using hE
  | c + 1, m, u, v, hfix, hmono, hlt, hE => by
    have hsub : E (c + m) (fun j => u (j + 1)) (fun j => v (j + 1)) := by
      refine E_param_iter c m (fun j => u (j + 1)) (fun j => v (j + 1))
        (fun i hi => hfix (i + 1) (by omega))
        (fun i j hij hj => hmono (i + 1) (j + 1) (by omega) (by omega))
        (fun i hi => by
          have : i + 1 < c + 1 := by omega
          simpa [Nat.add_assoc] using hlt (i + 1) this)
        ?_
      refine hE.congr (fun i _ => ?_) (fun i _ => ?_)
      · show u (i + (c + 1)) = u (i + c + 1); congr 1
      · show v (i + (c + 1)) = v (i + c + 1); congr 1
    have hu0 : u 0 < (fun j => u (j + 1)) 0 := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact hlt 0 (by omega)
      · exact hmono 0 1 (by omega) (by omega)
    have hparam : E (c + m + 1) (cons (u 0) (fun j => u (j + 1)))
        (cons (u 0) (fun j => v (j + 1))) := hsub.param hu0
    have hcm : c + m + 1 = (c + 1) + m := by omega
    rw [hcm] at hparam
    refine hparam.congr (fun i _ => ?_) (fun i _ => ?_)
    · cases i with
      | zero => rfl
      | succ i => rfl
    · cases i with
      | zero => exact hfix 0 (by omega)
      | succ i => rfl

/-- A row `r ∈ D` is **split-compatible at `v` relative to `s`** if it is either:
(1) purely below `s` (`v (ψ m) < s`),
(2) purely at/above `s` (`s ≤ v (φ 0)`), or
(3) a fixed-pin `E.param` lift of a valid high-only `E`-row (indices `< c` are `< s` and fixed,
indices `≥ c` are `≥ s`, and the suffix starting at `c` already satisfies `E` on `v`). -/
def RowSplitCompatible {k : ℕ} (s : Ω) (v : Fin k → Ω) (r : RowReq k) : Prop :=
  v (r.2.2 (Fin.last r.1.1)) < s ∨
  s ≤ v (r.2.1 0) ∨
  ∃ c : ℕ, ∃ _hc : c ≤ r.1.1,
    (∀ i : Fin (r.1.1 + 1), i.1 < c → v (r.2.1 i) < s ∧ r.2.1 i = r.2.2 i) ∧
    (∀ i : Fin (r.1.1 + 1), c ≤ i.1 → s ≤ v (r.2.1 i)) ∧
    E (r.1.1 - c)
      (fun j => padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1 (j + c))
      (fun j => padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2 (j + c))

/-- A parameterized demand `q` is **split-free at realization `v`** relative to `s` if every row
in `q.2` is split-compatible at `v`. -/
def SplitFreeAt {k : ℕ} (s : Ω) (q : ParamDemand s k) (v : Fin k → Ω) : Prop :=
  ∀ r ∈ q.2, RowSplitCompatible s v r

/-- **Split-free parameterized demands reflect below `S_E`:**
If `q : ParamDemand S_E (k + 1)` has a realization `v` at which `q` is split-free relative to
`S_E`, then `q` has a realization with top `< S_E`, so its `LeastTopParam` lies strictly below `S_E`. -/
theorem leastTopParam_lt_stageOne_of_splitFree (hreg : OmegaRegular Ω) {k : ℕ}
    {q : ParamDemand (iterCore hreg 1).1 (k + 1)} {t : Ω}
    (ht : LeastTopParam q t)
    {v : Fin (k + 1) → Ω} (hv : RealizesParam q v)
    (hsplit : SplitFreeAt (iterCore hreg 1).1 q v) :
    t < (iterCore hreg 1).1 := by
  classical
  let s := (iterCore hreg 1).1
  by_cases htop : v (Fin.last k) < s
  · exact (ht.2 v hv).trans_lt htop
  · rw [not_lt] at htop
    -- Find the least index `cut` with `s ≤ v cut`.
    have hex_high : ∃ i : Fin (k + 1), s ≤ v i := ⟨Fin.last k, htop⟩
    let cutNat : ℕ := Nat.find (show ∃ n : ℕ, ∃ h : n < k + 1, s ≤ v ⟨n, h⟩ from
      ⟨k, Nat.lt_succ_self k, htop⟩)
    have hcut_spec := Nat.find_spec (show ∃ n : ℕ, ∃ h : n < k + 1, s ≤ v ⟨n, h⟩ from
      ⟨k, Nat.lt_succ_self k, htop⟩)
    have hcut_lt : cutNat < k + 1 := hcut_spec.1
    have hcut_ge : s ≤ v ⟨cutNat, hcut_lt⟩ := hcut_spec.2
    have hlow_lt : ∀ i : Fin (k + 1), i.1 < cutNat → v i < s := by
      intro i hi
      by_contra hge
      rw [not_lt] at hge
      exact Nat.find_min _ hi ⟨i.2, hge⟩
    have hhigh_ge : ∀ i : Fin (k + 1), cutNat ≤ i.1 → s ≤ v i := by
      intro i hi
      rcases hi.eq_or_lt with eq | lt
      · have : i = ⟨cutNat, hcut_lt⟩ := Fin.ext eq.symm
        rwa [this]
      · exact hcut_ge.trans (hv.1.1 (Fin.lt_def.mpr lt)).le
    -- High block has size `r + 1 = (k + 1) - cutNat`.
    have hr_pos : 0 < (k + 1) - cutNat := by omega
    set r : ℕ := (k + 1) - cutNat - 1
    have hkr : cutNat + (r + 1) = k + 1 := by omega
    -- Extract the high-only realization `v_H : Fin (r + 1) → Ω`.
    let v_H : Fin (r + 1) → Ω := fun j => v ⟨cutNat + j.1, by omega⟩
    have hv_H_mono : StrictMono v_H := fun i j hij =>
      hv.1.1 (Fin.lt_def.mpr (by dsimp; omega))
    have hv_H_ge : s ≤ v_H 0 := by simpa [v_H] using hcut_ge
    -- Build the maximal positive `E`-demand `D_H` satisfied by `v_H`.
    let D_H : PosDemand (r + 1) :=
      Finset.univ.filter (fun row : RowReq (r + 1) =>
        E row.1.1 (padIdx v_H (v_H 0) row.2.1) (padIdx v_H (v_H 0) row.2.2))
    have hv_H_real : Realizes D_H v_H := ⟨hv_H_mono, fun row hrow => (Finset.mem_filter.mp hrow).2⟩
    -- Choose a bound `p < s` strictly above (or ≥) all low coordinates of `v`.
    have hp_ex : ∃ p < s, ∀ i : Fin (k + 1), i.1 < cutNat → v i ≤ p := by
      rcases Nat.eq_zero_or_pos cutNat with hcut0 | hcut_pos
      · obtain ⟨t₀, ht₀⟩ := exists_leastTop (D := (∅ : PosDemand 1))
          ⟨fun _ => botElem hreg, fun i j hij => absurd hij (by omega), by simp⟩
        have ht₀_lt : t₀ < s := by
          have : t₀ ∈ Set.Iio s := by
            rw [Iio_iterCore_one_eq_leastTops hreg]
            exact Set.mem_iUnion.mpr ⟨⟨0, ∅⟩, t₀, ht₀, le_rfl⟩
          exact this
        exact ⟨t₀, ht₀_lt, fun i hi => by omega⟩
      · let i_last : Fin (k + 1) := ⟨cutNat - 1, by omega⟩
        refine ⟨v i_last, hlow_lt i_last (by dsimp [i_last]; omega), fun i hi => ?_⟩
        exact hv.1.1.monotone (show i ≤ i_last by change i.1 ≤ cutNat - 1; omega)
    obtain ⟨p, hps, hp_ge⟩ := hp_ex
    -- Reflect `D_H` into `(p, s)` using `serial_reflection_stageOne`.
    obtain ⟨u, hu_real, hp_lt_u0, hu_last_lt⟩ :=
      serial_reflection_stageOne hreg hps hv_H_real hv_H_ge
    -- Splice `v` on `< cutNat` with `u` on `≥ cutNat`.
    let w : Fin (k + 1) → Ω := fun i =>
      if hi : i.1 < cutNat then v i else u ⟨i.1 - cutNat, by omega⟩
    have hw_low : ∀ i : Fin (k + 1), i.1 < cutNat → w i = v i := fun i hi => dif_pos hi
    have hw_high : ∀ i : Fin (k + 1), cutNat ≤ i.1 → w i = u ⟨i.1 - cutNat, by omega⟩ :=
      fun i hi => dif_neg (not_lt.mpr hi)
    have hw_mono : StrictMono w := by
      intro i j hij
      by_cases hi : i.1 < cutNat
      · by_cases hj : j.1 < cutNat
        · rw [hw_low i hi, hw_low j hj]; exact hv.1.1 hij
        · rw [hw_low i hi, hw_high j (not_lt.mp hj)]
          exact (hp_ge i hi).trans_lt (hp_lt_u0.trans_le (hu_real.1.monotone (Fin.zero_le _)))
      · have hj : cutNat ≤ j.1 := (not_lt.mp hi).trans hij.le
        rw [hw_high i (not_lt.mp hi), hw_high j hj]
        exact hu_real.1 (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega))
    have hw_real : RealizesParam q w := by
      refine ⟨⟨hw_mono, fun row hrow => ?_⟩, fun i param hparam => ?_⟩
      · have hE_v := hv.1.2 row hrow
        rcases hsplit row hrow with hlow_row | hhigh_row | ⟨c, hc, hfix_c, hge_c, hE_high⟩
        · -- Case (1): purely low row.
          refine hE_v.congr (fun i hi => ?_) (fun i hi => ?_)
          · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
            simp only [padIdx, dif_pos hi']
            have hlt_s : v (row.2.1 ⟨i, hi'⟩) < s := by
              have h1 : v (row.2.1 ⟨i, hi'⟩) ≤ v (row.2.2 ⟨i, hi'⟩) := by
                have h := hE_v.shape.le i hi
                simp only [padIdx, dif_pos hi'] at h
                exact h
              have h2 : v (row.2.2 ⟨i, hi'⟩) ≤ v (row.2.2 (Fin.last row.1.1)) := by
                rcases hi.eq_or_lt with rfl | hlt
                · exact le_rfl
                · have h := (hE_v.shape.right i row.1.1 hlt le_rfl).le
                  simp only [padIdx, dif_pos hi', dif_pos (Nat.lt_succ_self row.1.1)] at h
                  exact h
              exact (h1.trans h2).trans_lt hlow_row
            have hidx_lt : (row.2.1 ⟨i, hi'⟩).1 < cutNat := by
              by_contra hge; exact hlt_s.not_ge (hhigh_ge _ (not_lt.mp hge))
            exact (hw_low _ hidx_lt).symm
          · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
            simp only [padIdx, dif_pos hi']
            have hlt_s : v (row.2.2 ⟨i, hi'⟩) < s := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hlow_row
              · have h := (hE_v.shape.right i row.1.1 hlt le_rfl).le
                simp only [padIdx, dif_pos hi', dif_pos (Nat.lt_succ_self row.1.1)] at h
                exact h.trans_lt hlow_row
            have hidx_lt : (row.2.2 ⟨i, hi'⟩).1 < cutNat := by
              by_contra hge; exact hlt_s.not_ge (hhigh_ge _ (not_lt.mp hge))
            exact (hw_low _ hidx_lt).symm
        · -- Case (2): purely high row.
          have hge_all : ∀ j : Fin (row.1.1 + 1),
              cutNat ≤ (row.2.1 j).1 ∧ cutNat ≤ (row.2.2 j).1 := by
            intro j
            have h1 : s ≤ v (row.2.1 j) := by
              rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
              · have : j = 0 := Fin.ext hj0
                rwa [this]
              · have h := hE_v.shape.left 0 j.1 hjpos (Nat.le_of_lt_succ j.2)
                simp only [padIdx, dif_pos (Nat.zero_lt_succ row.1.1), dif_pos j.2] at h
                exact hhigh_row.trans h.le
            have h2 : s ≤ v (row.2.2 j) := by
              have h := hE_v.shape.le j.1 (Nat.le_of_lt_succ j.2)
              simp only [padIdx, dif_pos j.2] at h
              exact h1.trans h
            exact ⟨by by_contra hlt; exact h1.not_gt (hlow_lt _ (not_le.mp hlt)),
                   by by_contra hlt; exact h2.not_gt (hlow_lt _ (not_le.mp hlt))⟩
          have hm_lt : row.1.1 < r + 1 := by
            let g : Fin (row.1.1 + 1) → Fin (r + 1) :=
              fun j => ⟨(row.2.1 j).1 - cutNat, by have := (hge_all j).1; omega⟩
            have ginj : Function.Injective g := by
              intro i j hij
              have hval : (row.2.1 i).1 = (row.2.1 j).1 := by
                have := congrArg Fin.val hij
                dsimp [g] at this
                have := (hge_all i).1
                have := (hge_all j).1
                omega
              have heq : v (row.2.1 i) = v (row.2.1 j) := congrArg v (Fin.ext hval)
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
              · have h := hE_v.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)
                simp only [padIdx, dif_pos i.2, dif_pos j.2] at h
                exact h.ne heq
              · have h := hE_v.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)
                simp only [padIdx, dif_pos i.2, dif_pos j.2] at h
                exact h.ne heq.symm
            have hcard := Fintype.card_le_of_injective g ginj
            simpa using hcard
          let rowH : RowReq (r + 1) :=
            ⟨⟨row.1.1, hm_lt⟩,
             (fun j => ⟨(row.2.1 j).1 - cutNat, by have := (hge_all j).1; omega⟩,
              fun j => ⟨(row.2.2 j).1 - cutNat, by have := (hge_all j).2; omega⟩)⟩
          have hrowH_mem : rowH ∈ D_H := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            refine hE_v.congr (fun i hi => ?_) (fun i hi => ?_)
            · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
              have hge := (hge_all ⟨i, hi'⟩).1
              simp only [rowH, padIdx, dif_pos hi', v_H]
              congr 1; ext; dsimp; omega
            · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
              have hge := (hge_all ⟨i, hi'⟩).2
              simp only [rowH, padIdx, dif_pos hi', v_H]
              congr 1; ext; dsimp; omega
          have hE_u := hu_real.2 rowH hrowH_mem
          refine hE_u.congr (fun i hi => ?_) (fun i hi => ?_)
          · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
            simp only [rowH, padIdx, dif_pos hi']
            exact (hw_high _ (hge_all ⟨i, hi'⟩).1).symm
          · have hi' : i < row.1.1 + 1 := Nat.lt_succ_of_le hi
            simp only [rowH, padIdx, dif_pos hi']
            exact (hw_high _ (hge_all ⟨i, hi'⟩).2).symm
        · -- Case (3): fixed-pin lift of a valid high-only row starting at `c`.
          have hlow_c : ∀ i : Fin (row.1.1 + 1), i.1 < c → (row.2.1 i).1 < cutNat := by
            intro i hic
            by_contra hge
            exact (hfix_c i hic).1.not_ge (hhigh_ge _ (not_lt.mp hge))
          have hhigh_c : ∀ j : Fin (row.1.1 - c + 1),
              cutNat ≤ (row.2.1 ⟨j.1 + c, by omega⟩).1 ∧
              cutNat ≤ (row.2.2 ⟨j.1 + c, by omega⟩).1 := by
            intro j
            have h1 : s ≤ v (row.2.1 ⟨j.1 + c, by omega⟩) := hge_c ⟨j.1 + c, by omega⟩ (by dsimp; omega)
            have h2 : s ≤ v (row.2.2 ⟨j.1 + c, by omega⟩) := by
              have h := hE_v.shape.le (j.1 + c) (by omega)
              simp only [padIdx, dif_pos (show j.1 + c < row.1.1 + 1 by omega)] at h
              exact h1.trans h
            exact ⟨by by_contra hlt; exact h1.not_gt (hlow_lt _ (not_le.mp hlt)),
                   by by_contra hlt; exact h2.not_gt (hlow_lt _ (not_le.mp hlt))⟩
          have hmc_lt : row.1.1 - c < r + 1 := by
            let g : Fin (row.1.1 - c + 1) → Fin (r + 1) :=
              fun j => ⟨(row.2.1 ⟨j.1 + c, by omega⟩).1 - cutNat, by have := (hhigh_c j).1; omega⟩
            have ginj : Function.Injective g := by
              intro i j hij
              have hval : (row.2.1 ⟨i.1 + c, by omega⟩).1 = (row.2.1 ⟨j.1 + c, by omega⟩).1 := by
                have := congrArg Fin.val hij
                dsimp [g] at this
                have := (hhigh_c i).1
                have := (hhigh_c j).1
                omega
              have heq : v (row.2.1 ⟨i.1 + c, by omega⟩) = v (row.2.1 ⟨j.1 + c, by omega⟩) :=
                congrArg v (Fin.ext hval)
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
              · have h := hE_v.shape.left (i.1 + c) (j.1 + c) (by omega) (by omega)
                simp only [padIdx, dif_pos (show i.1 + c < row.1.1 + 1 by omega),
                  dif_pos (show j.1 + c < row.1.1 + 1 by omega)] at h
                exact h.ne heq
              · have h := hE_v.shape.left (j.1 + c) (i.1 + c) (by omega) (by omega)
                simp only [padIdx, dif_pos (show i.1 + c < row.1.1 + 1 by omega),
                  dif_pos (show j.1 + c < row.1.1 + 1 by omega)] at h
                exact h.ne heq.symm
            have hcard := Fintype.card_le_of_injective g ginj
            simpa using hcard
          let rowH : RowReq (r + 1) :=
            ⟨⟨row.1.1 - c, hmc_lt⟩,
             (fun j => ⟨(row.2.1 ⟨j.1 + c, by have hj : j.1 < row.1.1 - c + 1 := j.2; omega⟩).1 - cutNat,
                by have := (hhigh_c j).1; omega⟩,
              fun j => ⟨(row.2.2 ⟨j.1 + c, by have hj : j.1 < row.1.1 - c + 1 := j.2; omega⟩).1 - cutNat,
                by have := (hhigh_c j).2; omega⟩)⟩
          have hrowH_mem : rowH ∈ D_H := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            refine hE_high.congr (fun j hj => ?_) (fun j hj => ?_)
            · have hj' : j < row.1.1 - c + 1 := Nat.lt_succ_of_le hj
              have hjc : j + c < row.1.1 + 1 := by omega
              have hge := (hhigh_c ⟨j, hj'⟩).1
              dsimp at hge
              simp only [rowH, padIdx, dif_pos hj', dif_pos hjc, v_H]
              congr 1; ext; dsimp; omega
            · have hj' : j < row.1.1 - c + 1 := Nat.lt_succ_of_le hj
              have hjc : j + c < row.1.1 + 1 := by omega
              have hge := (hhigh_c ⟨j, hj'⟩).2
              dsimp at hge
              simp only [rowH, padIdx, dif_pos hj', dif_pos hjc, v_H]
              congr 1; ext; dsimp; omega
          have hE_u_high : E (row.1.1 - c)
              (fun j => padIdx w (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.1 (j + c))
              (fun j => padIdx w (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.2 (j + c)) := by
            refine (hu_real.2 rowH hrowH_mem).congr (fun j hj => ?_) (fun j hj => ?_)
            · have hj' : j < row.1.1 - c + 1 := Nat.lt_succ_of_le hj
              have hjc : j + c < row.1.1 + 1 := by omega
              simp only [rowH, padIdx, dif_pos hj', dif_pos hjc]
              exact (hw_high _ (hhigh_c ⟨j, hj'⟩).1).symm
            · have hj' : j < row.1.1 - c + 1 := Nat.lt_succ_of_le hj
              have hjc : j + c < row.1.1 + 1 := by omega
              simp only [rowH, padIdx, dif_pos hj', dif_pos hjc]
              exact (hw_high _ (hhigh_c ⟨j, hj'⟩).2).symm
          have hE_lifted := E_param_iter c (row.1.1 - c)
            (padIdx w (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.1)
            (padIdx w (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.2)
            (fun i hic => by
              have hi' : i < row.1.1 + 1 := by omega
              simp only [padIdx, dif_pos hi']
              rw [(hfix_c ⟨i, hi'⟩ hic).2])
            (fun i j hij hjc => by
              have hi' : i < row.1.1 + 1 := by omega
              have hj' : j < row.1.1 + 1 := by omega
              simp only [padIdx, dif_pos hi', dif_pos hj']
              rw [hw_low _ (hlow_c ⟨i, hi'⟩ (hij.trans hjc)), hw_low _ (hlow_c ⟨j, hj'⟩ hjc)]
              have h := hE_v.shape.left i j hij (by omega)
              simp only [padIdx, dif_pos hi', dif_pos hj'] at h
              exact h)
            (fun i hic => by
              have hi' : i < row.1.1 + 1 := by omega
              have hc' : c < row.1.1 + 1 := by omega
              have hc_ge : cutNat ≤ (row.2.1 ⟨c, hc'⟩).1 := by
                simpa using (hhigh_c ⟨0, by omega⟩).1
              simp only [padIdx, dif_pos hi', dif_pos hc']
              rw [hw_low _ (hlow_c ⟨i, hi'⟩ hic), hw_high _ hc_ge]
              exact (hp_ge _ (hlow_c ⟨i, hi'⟩ hic)).trans_lt
                (hp_lt_u0.trans_le (hu_real.1.monotone (Fin.zero_le _))))
            hE_u_high
          have hcm : c + (row.1.1 - c) = row.1.1 := by omega
          rwa [hcm] at hE_lifted
      · -- Parameters of `q`: every parameter is `< s`, so `i.1 < cutNat`, hence `w i = v i = param.1`.
        have hvi : v i = param.1 := hv.2 i param hparam
        have hi_lt : i.1 < cutNat := by
          by_contra hge
          exact param.2.not_ge (hvi ▸ hhigh_ge i (not_lt.mp hge))
        rw [hw_low i hi_lt, hvi]
    have hw_top : w (Fin.last k) < s := by
      have hlast_ge : cutNat ≤ (Fin.last k).1 := by simp [Fin.last]; omega
      rw [hw_high (Fin.last k) hlast_ge]
      have hidx : (⟨(Fin.last k).1 - cutNat, by omega⟩ : Fin (r + 1)) = Fin.last r := by
        ext; simp [Fin.last]; omega
      rw [hidx]
      exact hu_last_lt
    exact (ht.2 w hw_real).trans_lt hw_top

/-- **Exact genuine mixed-row obstruction criterion for `S_E < C_E`:**
If stage 1 is strictly below `C_E`, then there exists a realizable parameterized demand
`q : ParamDemand S_E (k + 1)` with `S_E ≤ LeastTopParam q` such that for **every** realization
`v` of `q`, `q.2` contains a genuine mixed row vertically straddling `S_E` that is NOT a
fixed-pin `E.param` lift of a valid high-only `E`-row. -/
theorem exists_genuine_mixed_row_of_stageOne_lt_coreLimit (hreg : OmegaRegular Ω)
    (hlt : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ (k : ℕ) (q : ParamDemand (iterCore hreg 1).1 (k + 1)) (t : Ω),
      LeastTopParam q t ∧ (iterCore hreg 1).1 ≤ t ∧
      ∀ v, RealizesParam q v →
        ∃ r ∈ q.2, ¬ RowSplitCompatible (iterCore hreg 1).1 v r ∧
          v (r.2.1 0) < (iterCore hreg 1).1 ∧ (iterCore hreg 1).1 ≤ v (r.2.2 (Fin.last r.1.1)) := by
  have hnot_closed : ¬ ∀ k (q : ParamDemand (iterCore hreg 1).1 (k + 1)) t,
      LeastTopParam q t → t < (iterCore hreg 1).1 := by
    intro hclosed
    exact hlt.ne ((stageOne_eq_coreLimit_iff_param_closed hreg).mpr hclosed)
  push Not at hnot_closed
  obtain ⟨k, q, t, ht, hst⟩ := hnot_closed
  refine ⟨k, q, t, ht, hst, fun v hv => ?_⟩
  have hnot_split : ¬ SplitFreeAt (iterCore hreg 1).1 q v := fun hsplit =>
    hst.not_gt (leastTopParam_lt_stageOne_of_splitFree hreg ht hv hsplit)
  unfold SplitFreeAt at hnot_split
  push Not at hnot_split
  obtain ⟨r, hr, hnr⟩ := hnot_split
  have h1 : (iterCore hreg 1).1 ≤ v (r.2.2 (Fin.last r.1.1)) := by
    by_contra hlt'
    rw [not_le] at hlt'
    exact hnr (Or.inl hlt')
  have h2 : v (r.2.1 0) < (iterCore hreg 1).1 := by
    by_contra hge'
    rw [not_lt] at hge'
    exact hnr (Or.inr (Or.inl hge'))
  exact ⟨r, hr, hnr, h2, h1⟩

end SerialReflectionAndMixedRow

/-! ### 4. Parallel unconditional ZFC theorems on `I` (`SubtleOmega.Fact` / `ImageCore`) -/

section ImageSystemBarriers

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A single positive `SubtleOmega.Fact` requirement on `k` coordinates. -/
abbrev FactRowReq (k : ℕ) := List (Fin k) × ℕ

/-- A finite positive `Fact`-demand on `k` coordinates. -/
abbrev PosFactDemand (k : ℕ) := Finset (FactRowReq k)

/-- `v : Fin k → Ω` realizes the positive `Fact`-demand `D`. -/
def RealizesFact {k : ℕ} (D : PosFactDemand k) (v : Fin k → Ω) : Prop :=
  StrictMono v ∧ ∀ r ∈ D, SubtleOmega.Fact (r.1.map v) r.2

/-- `t` is the least top among all realizations of the positive `Fact`-demand `D`. -/
def LeastTopFact {k : ℕ} (D : PosFactDemand (k + 1)) (t : Ω) : Prop :=
  (∃ v, RealizesFact D v ∧ v (Fin.last k) = t) ∧
  ∀ v, RealizesFact D v → t ≤ v (Fin.last k)

/-- `p` is the least `i`-th coordinate among all realizations of `D`. -/
def LeastCoordFact {k : ℕ} (D : PosFactDemand (k + 1)) (i : Fin (k + 1)) (p : Ω) : Prop :=
  (∃ v, RealizesFact D v ∧ v i = p) ∧
  ∀ v, RealizesFact D v → p ≤ v i

theorem exists_leastTopFact {k : ℕ} {D : PosFactDemand (k + 1)}
    (h : ∃ v : Fin (k + 1) → Ω, RealizesFact D v) :
    ∃ t : Ω, LeastTopFact D t := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨t, ⟨v, hv, rfl⟩, min⟩ := (@wellFounded_lt Ω _ _).has_min
    {t : Ω | ∃ v, RealizesFact D v ∧ v (Fin.last k) = t} ⟨v₀ (Fin.last k), v₀, hv₀, rfl⟩
  exact ⟨v (Fin.last k), ⟨v, hv, rfl⟩, fun w hw => not_lt.mp (min _ ⟨w, hw, rfl⟩)⟩

theorem RealizesFact.map {k : ℕ} {D : PosFactDemand k} {v : Fin k → Ω} (hv : RealizesFact D v)
    {F : Finset Ω} {h : Ω → Ω}
    (sub : ∀ i : Fin k, v i ∈ F)
    (mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (keep : ∀ ys m, SubtleOmega.Fact ys m → (∀ y ∈ ys, y ∈ F) → SubtleOmega.Fact (ys.map h) m) :
    RealizesFact D (h ∘ v) := by
  refine ⟨fun i j hij => mono _ (sub i) _ (sub j) (hv.1 hij), fun r hr => ?_⟩
  have hF := hv.2 r hr
  have hinF : ∀ y ∈ r.1.map v, y ∈ F := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact sub i
  have hmapped := keep (r.1.map v) r.2 hF hinF
  rwa [List.map_map] at hmapped

/-- Every unparameterized `LeastTopFact` lies strictly below every `ImageCore.CoreI` point. -/
theorem leastTopFact_lt_coreI {a : Ω} (hc : ImageCore.CoreI a) {k : ℕ}
    {D : PosFactDemand (k + 1)} {t : Ω} (ht : LeastTopFact D t) : t < a := by
  classical
  obtain ⟨v, hv, rfl⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨h, ⟨hmono, -, hfact⟩, hlt⟩ := hc F
  have hv' : RealizesFact D (h ∘ v) :=
    hv.map sub hmono (fun ys m hf hin => (hfact ys m hin).mp hf)
  exact (ht.2 (h ∘ v) hv').trans_lt (hlt _ (sub (Fin.last k)))

/-- Every unparameterized `LeastTopFact` has countable predecessors in any `OmegaRegular` well-order. -/
theorem leastTopFact_countable (hreg : OmegaRegular Ω) {k : ℕ}
    {D : PosFactDemand (k + 1)} {t : Ω} (ht : LeastTopFact D t) :
    (Set.Iio t).Countable := by
  classical
  obtain ⟨v, hv, hvt⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hregI : ImageCore.Reg Ω := hreg
  have hbot_cnt : (Set.Iio (botElem hreg)).Countable := by
    rw [Iio_botElem_empty hreg]; exact Set.countable_empty
  obtain ⟨h, ⟨hmono, -, hfact⟩, hcnt⟩ := ImageCore.reflect hregI hbot_cnt F
  have hv' : RealizesFact D (h ∘ v) :=
    hv.map sub hmono (fun ys m hf hin => (hfact ys m hin).mp hf)
  have hle : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
  exact (hcnt _ (sub (Fin.last k))).mono (fun x hx => hx.trans_le hle)

/-- Downward-closed set of all points at or below an unparameterized `LeastTopFact`. -/
def posStageOneISet : Set Ω :=
  ⋃ (p : Σ k : ℕ, PosFactDemand (k + 1)), {x : Ω | ∃ t, LeastTopFact p.2 t ∧ x ≤ t}

theorem posStageOneISet_downward {x y : Ω} (hx : x ∈ posStageOneISet) (yx : y ≤ x) :
    y ∈ posStageOneISet := by
  obtain ⟨_, ⟨p, rfl⟩, t, ht, xt⟩ := hx
  exact Set.mem_iUnion.mpr ⟨p, t, ht, yx.trans xt⟩

theorem posStageOneISet_countable (hreg : OmegaRegular Ω) :
    (posStageOneISet (Ω := Ω)).Countable := by
  refine Set.countable_iUnion fun p => ?_
  by_cases hex : ∃ t : Ω, LeastTopFact p.2 t
  · obtain ⟨t, ht⟩ := hex
    have hsub : {x : Ω | ∃ t', LeastTopFact p.2 t' ∧ x ≤ t'} ⊆ insert t (Set.Iio t) := by
      rintro x ⟨t', ht', xt'⟩
      have eq : t' = t := le_antisymm
        (let ⟨v, hv, hvt⟩ := ht.1; hvt ▸ ht'.2 v hv)
        (let ⟨v, hv, hvt⟩ := ht'.1; hvt ▸ ht.2 v hv)
      subst eq
      rcases xt'.eq_or_lt with rfl | lt
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ lt
    exact ((leastTopFact_countable hreg ht).insert t).mono hsub
  · have hemp : {x : Ω | ∃ t, LeastTopFact p.2 t ∧ x ≤ t} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
    rw [hemp]; exact Set.countable_empty

/-- The positive stage-1 supremum `S_I^+` on `SubtleOmega.Fact`: least strict upper bound
of all unparameterized `LeastTopFact`s. -/
noncomputable def posStageOneI (hreg : OmegaRegular Ω) : Ω :=
  leastStrictBound hreg (posStageOneISet_countable hreg)

theorem Iio_posStageOneI_eq (hreg : OmegaRegular Ω) :
    Set.Iio (posStageOneI hreg) = posStageOneISet :=
  Iio_leastStrictBound_eq hreg (posStageOneISet_countable hreg)
    (fun hx yx => posStageOneISet_downward hx yx)

theorem leastTopFact_lt_posStageOneI (hreg : OmegaRegular Ω) {k : ℕ}
    {D : PosFactDemand (k + 1)} {t : Ω} (ht : LeastTopFact D t) :
    t < posStageOneI hreg :=
  leastStrictBound_gt hreg (posStageOneISet_countable hreg) t
    (Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, le_rfl⟩)

/-- `S_I^+ ≤ c` for every `ImageCore.CoreI c`. -/
theorem posStageOneI_le_coreI (hreg : OmegaRegular Ω) {c : Ω} (hc : ImageCore.CoreI c) :
    posStageOneI hreg ≤ c := by
  refine leastStrictBound_le hreg (posStageOneISet_countable hreg) fun x hx => ?_
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, t, ht, xt⟩ := hx
  exact xt.trans_lt (leastTopFact_lt_coreI hc ht)

/-- `S_I^+ ≤ S_I = ImageCore.next (botElem hreg)` (positive stage 1 is bounded by signed stage 1). -/
theorem posStageOneI_le_stageOneI (hreg : OmegaRegular Ω) :
    posStageOneI hreg ≤ ImageCore.next (botElem hreg) := by
  classical
  have hbot_cnt : (Set.Iio (botElem hreg)).Countable := by
    rw [Iio_botElem_empty hreg]; exact Set.countable_empty
  have hcov : ImageCore.Covers (botElem hreg) (ImageCore.next (botElem hreg)) :=
    (ImageCore.next_spec hreg hbot_cnt).2.1
  refine leastStrictBound_le hreg (posStageOneISet_countable hreg) fun x hx => ?_
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, t, ht, xt⟩ := hx
  obtain ⟨v, hv, rfl⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨h, ⟨hmono, -, hfact⟩, hlt⟩ := hcov F
  have hv' : RealizesFact D (h ∘ v) :=
    hv.map sub hmono (fun ys m hf hin => (hfact ys m hin).mp hf)
  exact xt.trans_lt ((ht.2 (h ∘ v) hv').trans_lt (hlt _ (sub (Fin.last k))))

/-- Lift a `FactRowReq a` into `FactRowReq (a + b)` on the left block `0 .. a - 1`. -/
def liftFactRowLeft {a b : ℕ} (r : FactRowReq a) : FactRowReq (a + b) :=
  (r.1.map (Fin.castAdd b), r.2)

/-- Lift a `FactRowReq b` into `FactRowReq (a + b)` on the right block `a .. a + b - 1`. -/
def liftFactRowRight {a b : ℕ} (r : FactRowReq b) : FactRowReq (a + b) :=
  (r.1.map (Fin.natAdd a), r.2)

/-- **Serial reflection below `S_I^+`:** For any `p < S_I^+` and any finite positive
`Fact`-demand `D_H` realized at/above `S_I^+`, `D_H` has a realization strictly inside `(p, S_I^+)`. -/
theorem serial_reflection_posStageOneI (hreg : OmegaRegular Ω) {p : Ω}
    (hp : p < posStageOneI hreg) {r : ℕ} {D_H : PosFactDemand (r + 1)}
    {v_H : Fin (r + 1) → Ω} (hv_H : RealizesFact D_H v_H)
    (hhigh : posStageOneI hreg ≤ v_H 0) :
    ∃ u : Fin (r + 1) → Ω, RealizesFact D_H u ∧ p < u 0 ∧ u (Fin.last r) < posStageOneI hreg := by
  classical
  set s := posStageOneI hreg
  have hp_mem : p ∈ posStageOneISet := by rwa [← Iio_posStageOneI_eq hreg]
  obtain ⟨_, ⟨⟨k, D_p⟩, rfl⟩, t_p, ht_p, hpt_p⟩ := hp_mem
  have ht_p_lt : t_p < s := leastTopFact_lt_posStageOneI hreg ht_p
  obtain ⟨v_p, hv_p, hv_ptop⟩ := ht_p.1
  let D_sum : PosFactDemand ((k + 1) + (r + 1)) :=
    D_p.image (liftFactRowLeft (b := r + 1)) ∪ D_H.image (liftFactRowRight (a := k + 1))
  let v_sum : Fin ((k + 1) + (r + 1)) → Ω := Fin.append v_p v_H
  have hv_sum_mono : StrictMono v_sum := by
    intro i j hij
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [v_sum, Fin.append_left]
        exact hv_p.1 (Fin.lt_def.mpr (show i₁.1 < j₁.1 from hij))
      | right j₂ =>
        simp only [v_sum, Fin.append_left, Fin.append_right]
        have h1 : v_p i₁ ≤ t_p := (hv_p.1.monotone (Fin.le_last i₁)).trans_eq hv_ptop
        have h2 : s ≤ v_H j₂ := hhigh.trans (hv_H.1.monotone (Fin.zero_le j₂))
        exact (h1.trans_lt ht_p_lt).trans_le h2
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ =>
        have h1 : k + 1 + i₂.1 < j₁.1 := hij
        have h2 : j₁.1 < k + 1 := j₁.2
        omega
      | right j₂ =>
        simp only [v_sum, Fin.append_right]
        have h1 : k + 1 + i₂.1 < k + 1 + j₂.1 := hij
        exact hv_H.1 (Fin.lt_def.mpr (by omega))
  have hv_sum_real : RealizesFact D_sum v_sum := by
    refine ⟨hv_sum_mono, fun row hrow => ?_⟩
    rcases Finset.mem_union.mp hrow with hL | hR
    · obtain ⟨row₀, hrow₀, rfl⟩ := Finset.mem_image.mp hL
      have hmap : (row₀.1.map (Fin.castAdd (r + 1))).map v_sum = row₀.1.map v_p := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ => by simp [v_sum, Fin.append_left]
      simpa [liftFactRowLeft, hmap] using hv_p.2 row₀ hrow₀
    · obtain ⟨row₀, hrow₀, rfl⟩ := Finset.mem_image.mp hR
      have hmap : (row₀.1.map (Fin.natAdd (k + 1))).map v_sum = row₀.1.map v_H := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ => by simp [v_sum, Fin.append_right]
      simpa [liftFactRowRight, hmap] using hv_H.2 row₀ hrow₀
  obtain ⟨t_sum, ht_sum⟩ := exists_leastTopFact (k := k + 1 + r) (D := D_sum) ⟨v_sum, hv_sum_real⟩
  have ht_sum_lt : t_sum < s := leastTopFact_lt_posStageOneI hreg ht_sum
  obtain ⟨w, hw, hwtop⟩ := ht_sum.1
  let w_L : Fin (k + 1) → Ω := fun i => w (Fin.castAdd (r + 1) i)
  let w_R : Fin (r + 1) → Ω := fun j => w (Fin.natAdd (k + 1) j)
  have hw_L_real : RealizesFact D_p w_L := by
    refine ⟨fun i j hij => hw.1 (Fin.lt_def.mpr (show i.1 < j.1 from hij)), fun row₀ hrow₀ => ?_⟩
    have hF := hw.2 (liftFactRowLeft (b := r + 1) row₀)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrow₀))
    simpa [liftFactRowLeft, List.map_map, w_L, Function.comp_def] using hF
  have hw_R_real : RealizesFact D_H w_R := by
    refine ⟨fun i j hij => hw.1 (Fin.lt_def.mpr (show k + 1 + i.1 < k + 1 + j.1 by have := Fin.lt_def.mp hij; omega)), fun row₀ hrow₀ => ?_⟩
    have hF := hw.2 (liftFactRowRight (a := k + 1) row₀)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrow₀))
    simpa [liftFactRowRight, List.map_map, w_R, Function.comp_def] using hF
  have hp_lt_wR0 : p < w_R 0 := by
    have h1 : p ≤ w_L (Fin.last k) := hpt_p.trans (ht_p.2 w_L hw_L_real)
    have h2 : w_L (Fin.last k) < w_R 0 := hw.1 (Fin.lt_def.mpr (by simp [Fin.last]))
    exact h1.trans_lt h2
  have hwR_last : w_R (Fin.last r) < s := by
    have heq : Fin.natAdd (k + 1) (Fin.last r) = Fin.last (k + 1 + r) := by
      ext; simp [Fin.last]
    change w (Fin.natAdd (k + 1) (Fin.last r)) < s
    rw [heq, hwtop]
    exact ht_sum_lt
  exact ⟨w_R, hw_R_real, hp_lt_wR0, hwR_last⟩

/-- **Interior-shift exclusion for `LeastCoordFact` on `I`:**
If `p` is `LeastCoordFact D j p` with a realizing tuple `v` lying strictly below `top`, then
no `SubtleOmega.Fact (xs ++ [top]) l` can shift `p` strictly downward as an interior entry
(`xs[i]? = some a`, `xs[i + l]? = some p`). -/
theorem leastCoordFact_not_interior_shift {k : ℕ} {D : PosFactDemand (k + 1)}
    {j : Fin (k + 1)} {p : Ω} (hp : LeastCoordFact D j p)
    {v : Fin (k + 1) → Ω} (hv : RealizesFact D v) (hvj : v j = p)
    {xs : List Ω} {top a : Ω} {l i : ℕ}
    (hvtop : v (Fin.last k) < top)
    (hfact : SubtleOmega.Fact (xs ++ [top]) l)
    (hi : xs[i]? = some a) (hil : xs[i + l]? = some p) : False := by
  classical
  have hshape := SubtleOmega.fact_shape hfact
  have hl_pos : 0 < l := hshape.2.1
  have hpw_xs : xs.Pairwise (· < ·) := (List.pairwise_append.mp hshape.1).1
  obtain ⟨hi_lt, ha_eq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hil_lt, hp_eq⟩ := List.getElem?_eq_some_iff.mp hil
  have hap : a < p := by
    rw [← ha_eq, ← hp_eq]
    exact List.pairwise_iff_getElem.mp hpw_xs i (i + l) hi_lt hil_lt (by omega)
  let F : Finset Ω := Finset.univ.image v
  have sub (idx : Fin (k + 1)) : v idx ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ idx)
  have hlow : ∀ y ∈ F, y < top := by
    intro y hy
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hv.1.monotone (Fin.le_last idx)).trans_lt hvtop
  obtain ⟨h, hmono, -, hpin, hkeep⟩ := (SubtleOmega.system Ω).reflect xs top l hfact F hlow
  have hv' : RealizesFact D (h ∘ v) := hv.map sub hmono hkeep
  have hple : p ≤ (h ∘ v) j := hp.2 (h ∘ v) hv'
  have hhp : h p = a := hpin i a p hi hil (hvj ▸ sub j)
  simp only [Function.comp_apply, hvj, hhp] at hple
  exact hap.not_ge hple

/-- **Interior-shift exclusion for `LeastTopFact` on `I`:**
No unparameterized `LeastTopFact D t` can occur as an interior shifted entry `xs[i + l]? = some t`
of any `SubtleOmega.Fact (xs ++ [top]) l`. -/
theorem leastTopFact_not_interior_shift {k : ℕ} {D : PosFactDemand (k + 1)} {t : Ω}
    (ht : LeastTopFact D t) {xs : List Ω} {top a : Ω} {l i : ℕ}
    (hfact : SubtleOmega.Fact (xs ++ [top]) l)
    (hi : xs[i]? = some a) (hil : xs[i + l]? = some t) : False := by
  have hshape := SubtleOmega.fact_shape hfact
  have ht_mem : t ∈ xs := List.mem_of_getElem? hil
  have ht_lt_top : t < top := (List.pairwise_append.mp hshape.1).2.2 t ht_mem top (by simp)
  obtain ⟨v, hv, hvt⟩ := ht.1
  exact leastCoordFact_not_interior_shift
    ⟨⟨v, hv, hvt⟩, ht.2⟩ hv hvt (hvt.symm ▸ ht_lt_top) hfact hi hil

end ImageSystemBarriers

/-! ### 5. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks corroborating `lh` / hard-wall endpoints and
interval barriers at `ω`, `ω + 1`, `ω · 2`, `ω²`, and `ω^ω` below `ε₀`. -/
theorem r1check_stageOne_barriers_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaAdd1 := ONote.oadd oOne 1 oOne
    let oOmegaAdd2 := ONote.oadd oOne 1 oTwo
    let oOmegaMul2 := ONote.oadd oOne 2 0
    let oOmegaMul2Add1 := ONote.oadd oOne 2 oOne
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    -- Hard-wall endpoints `lh(ω) = ω + 1`, `lh(ω + 1) = ω + 1`, `lh(ω · 2) = ω · 2 + 1`, `lh(ω²) = ω² + 2`
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaAdd1 = oOmegaAdd1 ∧
    endpoint oOmegaMul2 = oOmegaMul2Add1 ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    -- Interval checks: `ω` reaches `ω + 1` (hard wall) but not `ω + 2`; `ω + 1` cannot cross itself
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaAdd1, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    -- `ω^ω` reaches `ω^ω + ω + 1` but not `ω^ω + ω + 2`
    endpoint oOmegaOmega = .oadd oOmega 1 oOmegaAdd1 ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨.oadd oOmega 1 oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨.oadd oOmega 1 oOmegaAdd2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsStageOneBarriers

#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.leastTop_bound_roof_barrier
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.leastTop_inner_rigid
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.pinnedBelowBelow_rigid_at
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.E_lt_stageOne_iff
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.E_eq_at_stageOne_of_pinnedDownBelow
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.reach_stageOne_succ_of_pinnedDownBelow
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.reach_lt_iterCore
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.min1E_iterCore
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.lh_lt_iterCore
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.lh_stageOne_lt_stageTwo
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.stageOne_lt_lh_lt_stageTwo_of_pinnedDownBelow
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.serial_reflection_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.leastTopParam_lt_stageOne_of_splitFree
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.exists_genuine_mixed_row_of_stageOne_lt_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.posStageOneI_le_coreI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.posStageOneI_le_stageOneI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.serial_reflection_posStageOneI
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.leastCoordFact_not_interior_shift
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.leastTopFact_not_interior_shift
#print axioms LogicUnity.CrossRepo.JointPinsStageOneBarriers.r1check_stageOne_barriers_below_eps0
