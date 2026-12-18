import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.CrossRepo.RnIndexCalibrationCore

/-!
# JOINTPINS: Stage-One Closure, Coordinatewise-Minimal Bound `S_min`, and `PLAll`-Free Core Reduction

Advances active `ROADMAP.md` target `JOINTPINS` Question (1):
> "Does the closure stop at stage one, that is, is `C_E` the supremum of least tops of demands
> without parameters?"

All theorems are unconditional in ZFC (no normal measure or large-cardinal hypothesis).

## Main results

1. **Stage stabilization & cofinality (`iterCore_eq_coreLimit_iff_succ_eq`,
   `stageOne_eq_coreLimit_iff`, `iterCore_strictMono_or_stabilizes`, `coreLimit_cof_eq_aleph0`):**
   For every `n : ℕ`, `(iterCore hreg n).1 = coreLimit hreg ↔ Core (iterCore hreg n).1 ↔
   (iterCore hreg (n + 1)).1 = (iterCore hreg n).1`. Thus `iterCore` either strictly increases
   for all `n : ℕ` or stabilizes at some finite stage `N`, and in `Ordinal.{0}` the least core
   point `C_E` has cofinality `ℵ₀`.

2. **Coordinatewise-minimal copies & the intermediate bound `S_min` (`coordLt_wf`,
   `exists_coordMinimal_le`, `coordMinimal_lt_core`, `leastTop_exists_coordMinimal`,
   `stageOne_le_coordMinBound`, `coordMinBound_le_coreLimit`, `stageOne_eq_coordMinBound_of_plAll`):**
   Every realizable finite positive `E`-demand `D` admits a coordinatewise-minimal copy `w ≤ e`
   below any given realization `e`, and every coordinatewise-minimal copy lies strictly below
   every core point (in particular `< C_E`). Their supremum `S_min := coordMinBound hreg` satisfies
   `S_top ≤ S_min ≤ C_E` unconditionally, with `S_top = S_min` whenever `PLAll` holds.

3. **`PLAll`-free core reduction via `LeastCoord` (`core_of_pinnedDown`,
   `coordMinBound_eq_coreLimit_of_pinnedDown`, `stageOne_eq_coreLimit_of_plAll_pinnedDown`):**
   Strictly strengthens `JointPinsCoreLocation.core_of_pl` by **eliminating `PLAll` completely**
   and weakening `PLDown` from `PointwiseLeast` to `LeastCoord` (`PinnedBelow`): if every point
   below `S_min` is the least possible `i`-th coordinate of some finite positive `E`-demand, then
   `Core S_min` holds and therefore `S_min = C_E`. This splits Question (1) into two clean halves:
   `S_top = S_min` and `S_min = C_E`.

4. **`Reach`-limit barrier & `< ω * 2` `PinnedBelow` calibration (`not_covBy_of_proper_reach`,
   `pinnedBelow_omega`, `not_leastTop_omega`, `pinnedBelow_of_lt_omega_mul_two`):**
   Every proper `Reach`-source is a limit point (`¬ (x ⋖ a)`). Every ordinal `< ω * 2` is
   `PinnedBelow`, while `ω` is `PinnedBelow` but not a `LeastTop` of any unparameterized demand.
   Corroborated below `ε₀` with `R1Calculator.intervalCheck` (`by decide`).
-/

namespace LogicUnity.CrossRepo.JointPinsStageOne

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### 1. Stage stabilization of `iterCore` and cofinality of `C_E` -/

section StageStabilization
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `a` is a core point iff one step of `stepCore` fixes `a`. -/
theorem core_iff_stepCore_eq (hreg : OmegaRegular Ω) {a : Ω} (ha : (Set.Iio a).Countable) :
    Core a ↔ (stepCore hreg a ha).1 = a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  haveI : Uncountable Ω := hreg.uncountable
  constructor
  · intro hc
    exact le_antisymm (stepCore_le_core hreg ha le_rfl hc) (le_stepCore hreg a ha)
  · intro heq
    rw [core_iff_param_demands]
    intro k q t ht
    have hmem : t ∈ stepCoreSet a :=
      Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩)
    have hlt : t < (stepCore hreg a ha).1 :=
      leastStrictBound_gt hreg (stepCoreSet_countable ha) t hmem
    rwa [heq] at hlt

/-- Stage `n` of `iterCore` equals `C_E` iff it is already a core point. -/
theorem iterCore_eq_coreLimit_iff_core (hreg : OmegaRegular Ω) (n : ℕ) :
    (iterCore hreg n).1 = coreLimit hreg ↔ Core (iterCore hreg n).1 := by
  constructor
  · intro h
    rw [h]
    exact coreLimit_isCore hreg
  · intro hc
    exact le_antisymm (iterCore_le_core hreg (coreLimit_isCore hreg) n)
      (coreLimit_least hreg hc)

/-- **Stage stabilization theorem:** stage `n` reaches `C_E` iff stage `n + 1` does not
strictly advance past stage `n`. -/
theorem iterCore_eq_coreLimit_iff_succ_eq (hreg : OmegaRegular Ω) (n : ℕ) :
    (iterCore hreg n).1 = coreLimit hreg ↔ (iterCore hreg (n + 1)).1 = (iterCore hreg n).1 := by
  rw [iterCore_eq_coreLimit_iff_core hreg n]
  exact core_iff_stepCore_eq hreg (iterCore hreg n).2

/-- **Stage-one stopping criterion (Question 1):** the closure stops at stage 1 (`S_top = C_E`)
iff stage 2 equals stage 1, iff every realizable finite positive demand with parameters below
`S_top` has its least top strictly below `S_top`. -/
theorem stageOne_eq_coreLimit_iff (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ (iterCore hreg 2).1 = (iterCore hreg 1).1 :=
  iterCore_eq_coreLimit_iff_succ_eq hreg 1

theorem stageOne_eq_coreLimit_iff_param_closed (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ k (q : ParamDemand (iterCore hreg 1).1 (k + 1)) t,
        LeastTopParam q t → t < (iterCore hreg 1).1 := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rw [iterCore_eq_coreLimit_iff_core hreg 1, core_iff_param_demands]

/-- **Dichotomy for the `ω`-stage hierarchy:** either `iterCore` strictly increases up to some
finite stage `N` where it hits `C_E` and stays constant, or it is strictly increasing for all
`n : ℕ`. -/
theorem iterCore_strictMono_or_stabilizes (hreg : OmegaRegular Ω) :
    (∃ N : ℕ, (∀ n < N, (iterCore hreg n).1 < (iterCore hreg (n + 1)).1) ∧
        ∀ n ≥ N, (iterCore hreg n).1 = coreLimit hreg) ∨
      StrictMono (fun n => (iterCore hreg n).1) := by
  classical
  by_cases hex : ∃ n : ℕ, (iterCore hreg n).1 = coreLimit hreg
  · left
    let N := Nat.find hex
    have hN : (iterCore hreg N).1 = coreLimit hreg := Nat.find_spec hex
    refine ⟨N, ?_, ?_⟩
    · intro n hn
      have hle : (iterCore hreg n).1 ≤ (iterCore hreg (n + 1)).1 :=
        le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2
      rcases hle.eq_or_lt with heq | hlt
      · exact absurd ((iterCore_eq_coreLimit_iff_succ_eq hreg n).mpr heq.symm)
          (Nat.find_min hex hn)
      · exact hlt
    · intro n hn
      exact le_antisymm (iterCore_le_core hreg (coreLimit_isCore hreg) n)
        (hN ▸ iterCore_mono hreg hn)
  · right
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hle : (iterCore hreg n).1 ≤ (iterCore hreg (n + 1)).1 :=
      le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2
    rcases hle.eq_or_lt with heq | hlt
    · exact absurd ⟨n, (iterCore_eq_coreLimit_iff_succ_eq hreg n).mpr heq.symm⟩ hex
    · exact hlt

end StageStabilization

/-- In `Ordinal.{0}`, the least core point `C_E` has cofinality `ℵ₀`. -/
theorem coreLimit_cof_eq_aleph0 :
    Ordinal.cof (coreLimit ordinal_omegaRegular) = Cardinal.aleph0 := by
  set c : Ordinal.{0} := coreLimit ordinal_omegaRegular
  have hbot : botElem ordinal_omegaRegular = 0 :=
    le_antisymm (botElem_le ordinal_omegaRegular 0) zero_le
  have hc_pos : 0 < c := hbot ▸ core_ne_bot ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular)
  have hc_lim : Order.IsSuccLimit c := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_iff.mpr ⟨0, hc_pos⟩, fun x hxc => ?_⟩
    exact core_not_succ (coreLimit_isCore ordinal_omegaRegular) hxc
  have hge : Cardinal.aleph0 ≤ c.cof := Ordinal.aleph0_le_cof.mpr hc_lim
  have hc_lt : c < (Cardinal.aleph 1).ord :=
    lt_omega1_of_countable_Iio (coreLimit_countable ordinal_omegaRegular)
  have hcard : c.card ≤ Cardinal.aleph0 := by
    have hlt1 : c.card < Cardinal.aleph 1 := (Cardinal.lt_ord).mp hc_lt
    have hsucc : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
    rw [← hsucc] at hlt1
    exact Order.le_of_lt_succ hlt1
  exact le_antisymm ((Ordinal.cof_le_card c).trans hcard) hge

/-! ### 2. Coordinatewise-minimal copies (`CoordMinimal`) and the intermediate bound `S_min` -/

section CoordMinimalSection
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Strict coordinatewise order on `Fin k → Ω`. -/
def CoordLt {k : ℕ} (u v : Fin k → Ω) : Prop :=
  (∀ i, u i ≤ v i) ∧ ∃ i, u i < v i

/-- The strict coordinatewise order on `Fin k → Ω` is well-founded in ZFC for every `k : ℕ`. -/
theorem coordLt_wf : ∀ k : ℕ, WellFounded (CoordLt (Ω := Ω) (k := k))
  | 0 => ⟨fun u => Acc.intro u fun _ hv => by obtain ⟨_, i, _⟩ := hv; exact i.elim0⟩
  | k + 1 => by
    have hlex : WellFounded (Prod.Lex (· < ·) (CoordLt (Ω := Ω) (k := k))) :=
      WellFounded.prod_lex (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)) (coordLt_wf k)
    have hinv : WellFounded
        (InvImage (Prod.Lex (· < ·) (CoordLt (Ω := Ω) (k := k)))
          (fun u : Fin (k + 1) → Ω => (u 0, fun i : Fin k => u i.succ))) :=
      InvImage.wf _ hlex
    refine Subrelation.wf ?_ hinv
    intro u v huv
    change Prod.Lex (· < ·) (CoordLt (Ω := Ω) (k := k))
      (u 0, fun i => u i.succ) (v 0, fun i => v i.succ)
    rcases (huv.1 0).eq_or_lt with h0 | h0
    · rw [h0]
      refine Prod.Lex.right _ ⟨fun i => huv.1 i.succ, ?_⟩
      obtain ⟨i, hi⟩ := huv.2
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      intro hlt
      exact absurd h0 (ne_of_lt hlt)
    · exact Prod.Lex.left _ _ h0

/-- `w` is a coordinatewise-minimal realization of the finite positive `E`-demand `D`. -/
def CoordMinimal {k : ℕ} (D : PosDemand k) (w : Fin k → Ω) : Prop :=
  Realizes D w ∧ ∀ u : Fin k → Ω, Realizes D u → (∀ i, u i ≤ w i) → u = w

/-- Every `PointwiseLeast` copy is `CoordMinimal`, and is the unique `CoordMinimal` copy. -/
theorem pointwiseLeast_coordMinimal {k : ℕ} {D : PosDemand k} {v : Fin k → Ω}
    (hv : PointwiseLeast D v) : CoordMinimal D v :=
  ⟨hv.1, fun u hu hle => funext fun i => le_antisymm (hle i) (hv.2 u hu i)⟩

theorem coordMinimal_eq_of_pointwiseLeast {k : ℕ} {D : PosDemand k} {v w : Fin k → Ω}
    (hv : PointwiseLeast D v) (hw : CoordMinimal D w) : w = v :=
  (hw.2 v hv.1 (fun i => hv.2 w hw.1 i)).symm

/-- **ZFC existence of coordinatewise-minimal copies below any given realization.** -/
theorem exists_coordMinimal_le {k : ℕ} {D : PosDemand k} {e : Fin k → Ω} (he : Realizes D e) :
    ∃ w : Fin k → Ω, CoordMinimal D w ∧ ∀ i, w i ≤ e i := by
  let S : Set (Fin k → Ω) := {u | Realizes D u ∧ ∀ i, u i ≤ e i}
  have hne : S.Nonempty := ⟨e, he, fun _ => le_rfl⟩
  obtain ⟨w, ⟨hwR, hwle⟩, hmin⟩ := (coordLt_wf (Ω := Ω) k).has_min S hne
  refine ⟨w, ⟨hwR, fun u hu ule => ?_⟩, hwle⟩
  funext i
  apply le_antisymm (ule i)
  by_contra! hlt
  exact hmin u ⟨hu, fun j => (ule j).trans (hwle j)⟩ ⟨ule, i, hlt⟩

/-- **Every coordinatewise-minimal copy lies strictly below every core point.** -/
theorem coordMinimal_lt_core [NoMaxOrder Ω] {a : Ω} (core : Core a) {k : ℕ}
    {D : PosDemand k} {w : Fin k → Ω} (hw : CoordMinimal D w) : ∀ i, w i < a := by
  classical
  let F : Finset Ω := Finset.univ.image w
  have sub (i : Fin k) : w i ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ i)
  obtain ⟨h, mono, fix, bound, keep⟩ := core.reflect F
  have hR : Realizes D (h ∘ w) := hw.1.map sub mono keep
  have hle : ∀ i, (h ∘ w) i ≤ w i := by
    intro i
    by_cases hlt : w i < a
    · simp only [Function.comp_apply, fix (w i) (sub i) hlt, le_rfl]
    · exact ((bound (w i) (sub i)).trans_le (not_lt.mp hlt)).le
  have heq : h ∘ w = w := hw.2 (h ∘ w) hR hle
  intro i
  have : h (w i) = w i := congrFun heq i
  rw [← this]
  exact bound (w i) (sub i)

/-- Every unparameterized `LeastTop` is attained as the top of some `CoordMinimal` copy. -/
theorem leastTop_exists_coordMinimal {k : ℕ} {D : PosDemand (k + 1)} {t : Ω}
    (ht : LeastTop D t) : ∃ w : Fin (k + 1) → Ω, CoordMinimal D w ∧ w (Fin.last k) = t := by
  obtain ⟨v, hv, hvt⟩ := ht.1
  obtain ⟨w, hw, hwv⟩ := exists_coordMinimal_le hv
  exact ⟨w, hw, le_antisymm (hvt ▸ hwv (Fin.last k)) (ht.2 w hw.1)⟩

/-- Downward-closed set of points at or below the top of a coordinatewise-minimal copy of an
unparameterized finite positive `E`-demand. -/
def coordMinSet : Set Ω :=
  ⋃ (p : Σ k : ℕ, PosDemand (k + 1)), {x : Ω | ∃ w, CoordMinimal p.2 w ∧ x ≤ w (Fin.last p.1)}

theorem coordMinSet_downward {x y : Ω} (hx : x ∈ coordMinSet) (yx : y ≤ x) :
    y ∈ coordMinSet := by
  obtain ⟨_, ⟨p, rfl⟩, w, hw, xw⟩ := hx
  exact Set.mem_iUnion.mpr ⟨p, w, hw, yx.trans xw⟩

theorem coordMinSet_subset_Iio_coreLimit (hreg : OmegaRegular Ω) :
    coordMinSet (Ω := Ω) ⊆ Set.Iio (coreLimit hreg) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro x hx
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, w, hw, xw⟩ := hx
  exact xw.trans_lt (coordMinimal_lt_core (coreLimit_isCore hreg) hw (Fin.last k))

theorem coordMinSet_countable (hreg : OmegaRegular Ω) :
    (coordMinSet (Ω := Ω)).Countable :=
  (coreLimit_countable hreg).mono (coordMinSet_subset_Iio_coreLimit hreg)

/-- `S_min`: the least strict upper bound of all tops of coordinatewise-minimal copies of
unparameterized finite positive `E`-demands. -/
noncomputable def coordMinBound (hreg : OmegaRegular Ω) : Ω :=
  leastStrictBound hreg (coordMinSet_countable hreg)

theorem Iio_coordMinBound_eq (hreg : OmegaRegular Ω) :
    Set.Iio (coordMinBound hreg) = coordMinSet :=
  Iio_leastStrictBound_eq hreg (coordMinSet_countable hreg) (fun hx yx => coordMinSet_downward hx yx)

/-- `S_top ≤ S_min`: every unparameterized `LeastTop` is bounded by `S_min`. -/
theorem stageOne_le_coordMinBound (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 ≤ coordMinBound hreg := by
  by_contra! hlt
  have hmem : coordMinBound hreg ∈ Set.Iio (iterCore hreg 1).1 := hlt
  rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, t, ht, hle⟩ := hmem
  obtain ⟨w, hw, rfl⟩ := leastTop_exists_coordMinimal ht
  have hin : coordMinBound hreg ∈ coordMinSet :=
    Set.mem_iUnion.mpr ⟨⟨k, D⟩, w, hw, hle⟩
  rw [← Iio_coordMinBound_eq hreg] at hin
  exact lt_irrefl _ hin

/-- `S_min ≤ C_E`: every coordinatewise-minimal copy lies below `C_E`. -/
theorem coordMinBound_le_coreLimit (hreg : OmegaRegular Ω) :
    coordMinBound hreg ≤ coreLimit hreg :=
  leastStrictBound_le hreg (coordMinSet_countable hreg)
    (fun _ hx => coordMinSet_subset_Iio_coreLimit hreg hx)

/-- Under `PLAll`, every coordinatewise-minimal copy is the unique pointwise-least copy, so
`S_top = S_min`. -/
theorem stageOne_eq_coordMinBound_of_plAll (hreg : OmegaRegular Ω)
    (plAll : ∀ k (D : PosDemand (k + 1)),
      (∃ v : Fin (k + 1) → Ω, Realizes D v) → ∃ v : Fin (k + 1) → Ω, PointwiseLeast D v) :
    (iterCore hreg 1).1 = coordMinBound hreg := by
  apply le_antisymm (stageOne_le_coordMinBound hreg)
  refine leastStrictBound_le hreg (coordMinSet_countable hreg) ?_
  intro x hx
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, w, hw, xw⟩ := hx
  obtain ⟨v, hv⟩ := plAll k D ⟨w, hw.1⟩
  have heq : w = v := coordMinimal_eq_of_pointwiseLeast hv hw
  have hlt : LeastTop D (v (Fin.last k)) :=
    ⟨⟨v, hv.1, rfl⟩, fun u hu => hv.2 u hu (Fin.last k)⟩
  have hmem : x ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, v (Fin.last k), hlt, heq ▸ xw⟩
  exact hmem

/-- Exact characterization of a strict gap `S_top < S_min`. -/
theorem stageOne_lt_coordMinBound_iff (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 < coordMinBound hreg ↔
      ∃ (k : ℕ) (D : PosDemand (k + 1)) (w : Fin (k + 1) → Ω),
        CoordMinimal D w ∧ (iterCore hreg 1).1 ≤ w (Fin.last k) := by
  constructor
  · intro hlt
    have hmem : (iterCore hreg 1).1 ∈ Set.Iio (coordMinBound hreg) := hlt
    rw [Iio_coordMinBound_eq hreg] at hmem
    obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, w, hw, hle⟩ := hmem
    exact ⟨k, D, w, hw, hle⟩
  · rintro ⟨k, D, w, hw, hle⟩
    have hmem : w (Fin.last k) ∈ coordMinSet :=
      Set.mem_iUnion.mpr ⟨⟨k, D⟩, w, hw, le_rfl⟩
    rw [← Iio_coordMinBound_eq hreg] at hmem
    exact hle.trans_lt hmem

/-- **Two-factor split of Question (1):** stage 1 reaches `C_E` iff `S_top = S_min` and
`S_min = C_E`. -/
theorem stageOne_eq_coreLimit_iff_split (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      (iterCore hreg 1).1 = coordMinBound hreg ∧ coordMinBound hreg = coreLimit hreg := by
  constructor
  · intro h
    have h1 := stageOne_le_coordMinBound hreg
    have h2 := coordMinBound_le_coreLimit hreg
    exact ⟨le_antisymm h1 (h ▸ h2), le_antisymm h2 (h ▸ h1)⟩
  · rintro ⟨h1, h2⟩
    exact h1.trans h2

end CoordMinimalSection

/-! ### 3. `LeastCoord`, `PinnedBelow`, and `PLAll`-free core reduction -/

section PinnedReduction
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is the least possible `i`-th coordinate among all realizations of `D`. -/
def LeastCoord {k : ℕ} (D : PosDemand k) (i : Fin k) (p : Ω) : Prop :=
  (∃ v, Realizes D v ∧ v i = p) ∧ ∀ w, Realizes D w → p ≤ w i

theorem exists_leastCoord {k : ℕ} {D : PosDemand k} (i : Fin k) (h : ∃ v : Fin k → Ω, Realizes D v) :
    ∃ p : Ω, LeastCoord D i p := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨p, ⟨v, hv, rfl⟩, min⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
      {p : Ω | ∃ v, Realizes D v ∧ v i = p} ⟨v₀ i, v₀, hv₀, rfl⟩
  exact ⟨v i, ⟨v, hv, rfl⟩, fun w hw => not_lt.mp (min _ ⟨w, hw, rfl⟩)⟩

theorem leastCoord_unique {k : ℕ} {D : PosDemand k} {i : Fin k} {p q : Ω}
    (hp : LeastCoord D i p) (hq : LeastCoord D i q) : p = q := by
  obtain ⟨v, hv, rfl⟩ := hp.1
  obtain ⟨w, hw, rfl⟩ := hq.1
  exact le_antisymm (hp.2 w hw) (hq.2 v hv)

/-- Every `LeastCoord` of a realizable demand lies strictly below stage 1 (`S_top`). -/
theorem leastCoord_lt_stageOne (hreg : OmegaRegular Ω) {k : ℕ} {D : PosDemand (k + 1)}
    {i : Fin (k + 1)} {p : Ω} (hp : LeastCoord D i p) : p < (iterCore hreg 1).1 := by
  obtain ⟨v₀, hv₀, _⟩ := hp.1
  obtain ⟨t, ht⟩ := exists_leastTop ⟨v₀, hv₀⟩
  obtain ⟨v, hv, hvt⟩ := ht.1
  have hpt : p ≤ t := (hp.2 v hv).trans (hvt ▸ hv.1.monotone (Fin.le_last i))
  have hmem : p ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, hpt⟩
  exact hmem

/-- `p` is pinned from below by some unparameterized finite positive `E`-demand. -/
def PinnedBelow (p : Ω) : Prop :=
  ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)), LeastCoord D i p

/-- Every point strictly below `s` is pinned from below by an unparameterized `E`-demand. -/
def PinnedDown (s : Ω) : Prop :=
  ∀ p, p < s → PinnedBelow p

theorem pinnedBelow_of_leastTop {k : ℕ} {D : PosDemand (k + 1)} {t : Ω} (ht : LeastTop D t) :
    PinnedBelow t :=
  ⟨k, D, Fin.last k, ht.1, ht.2⟩

theorem pinnedBelow_of_pointwiseLeast {k : ℕ} {D : PosDemand (k + 1)} {v : Fin (k + 1) → Ω}
    (hv : PointwiseLeast D v) (i : Fin (k + 1)) : PinnedBelow (v i) :=
  ⟨k, D, i, ⟨v, hv.1, rfl⟩, fun w hw => hv.2 w hw i⟩

theorem pinnedBelow_lt_stageOne (hreg : OmegaRegular Ω) {p : Ω} (hp : PinnedBelow p) :
    p < (iterCore hreg 1).1 := by
  obtain ⟨k, D, i, hlc⟩ := hp
  exact leastCoord_lt_stageOne hreg hlc

/-- **`PLAll`-free core reduction:** if every point below `S_min` is `PinnedBelow` (using only
`LeastCoord`, with no `PointwiseLeast` assumption on arbitrary demands), then `Core S_min`
holds. -/
theorem core_of_pinnedDown (hreg : OmegaRegular Ω) (hpd : PinnedDown (coordMinBound hreg)) :
    Core (coordMinBound hreg) := by
  classical
  set s := coordMinBound hreg
  intro c sc
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => sc.le⟩, fun F low => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
  · let Flow := F.filter (· < s)
    have witness (p : {x // x ∈ Flow}) :
        ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → Ω) (i : Fin (k + 1)),
          Realizes D v ∧ v i = p.1 ∧ ∀ u, Realizes D u → p.1 ≤ u i := by
      obtain ⟨k, D, i, ⟨v, hv, hvi⟩, hmin⟩ := hpd p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, D, v, i, hv, hvi, hmin⟩
    choose kp Dp vp ip hRp heqp hminp using witness
    let G : Finset Ω := F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (vp p))
    have F_sub_G : F ⊆ G := Finset.subset_union_left
    have vp_sub_G (p : {x // x ∈ Flow}) (j : Fin (kp p + 1)) : vp p j ∈ G :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hneG : G.Nonempty := hne.mono F_sub_G
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
    let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
    have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
    have surjG : ∀ p ∈ G, ∃ i : Fin (k + 1), e i = p := by
      intro p hp
      have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact hmem
    let DG : PosDemand (k + 1) :=
      Finset.univ.filter (fun r : RowReq (k + 1) =>
        E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
          (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
    have realE : Realizes DG e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
    -- Key step: use ZFC coordinatewise minimality instead of PLAll!
    obtain ⟨w, hwMin, hwle⟩ := exists_coordMinimal_le realE
    let h : Ω → Ω := fun p => if hp : p ∈ G then w (surjG p hp).choose else p
    have he (i : Fin (k + 1)) : h (e i) = w i := by
      have hp : e i ∈ G := memG i
      simp only [h, dif_pos hp]
      rw [e.injective (surjG (e i) hp).choose_spec]
    have hle (p : Ω) (hp : p ∈ G) : h p ≤ p := by
      obtain ⟨i, rfl⟩ := surjG p hp
      rw [he i]
      exact hwle i
    have hmonoG : ∀ p ∈ G, ∀ q ∈ G, p < q → h p < h q := by
      intro p hp q hq pq
      obtain ⟨i, rfl⟩ := surjG p hp
      obtain ⟨j, rfl⟩ := surjG q hq
      rw [he i, he j]
      exact hwMin.1.1 (e.strictMono.lt_iff_lt.mp pq)
    have hkeepG : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v) := by
      intro m u v hE inG
      have mk : m < k + 1 := by
        let g : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
        have ginj : Function.Injective g := by
          intro i j hij
          have eq1 := (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
          have eq2 := (surjG (u j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
          have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
          by_contra hne'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
          · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
          · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
        simpa using Fintype.card_le_of_injective g ginj
      let φ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
      let ψ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (v i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).2).choose
      have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
        (surjG (u i) (inG i hi).1).choose_spec
      have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
        (surjG (v i) (inG i hi).2).choose_spec
      let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
      have hr : r ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
      refine (hwMin.1.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eφ i hi, he]
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eψ i hi, he]
    refine ⟨h, fun p hp q hq pq => hmonoG p (F_sub_G hp) q (F_sub_G hq) pq, ?_, ?_, ?_,
      fun m u v hE inF =>
        hkeepG m u v hE fun i hi => ⟨F_sub_G (inF i hi).1, F_sub_G (inF i hi).2⟩⟩
    · intro p hp ps
      have hpFlow : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, ps⟩
      let q : {x // x ∈ Flow} := ⟨p, hpFlow⟩
      have hrealq : Realizes (Dp q) (h ∘ vp q) :=
        (hRp q).map (vp_sub_G q) hmonoG hkeepG
      have hge : p ≤ h p := by
        have := hminp q (h ∘ vp q) hrealq
        simpa [Function.comp_apply, heqp q] using this
      exact le_antisymm (hle p (F_sub_G hp)) hge
    · intro i _ hcF
      exact absurd (low _ hcF) (lt_irrefl _)
    · intro p hp
      obtain ⟨i, rfl⟩ := surjG p (F_sub_G hp)
      rw [he i]
      have hmem : w i ∈ coordMinSet :=
        Set.mem_iUnion.mpr ⟨⟨k, DG⟩, w, hwMin, hwMin.1.1.monotone (Fin.le_last i)⟩
      rw [← Iio_coordMinBound_eq hreg] at hmem
      exact hmem

/-- **Consequence:** under `PinnedDown S_min` alone (no `PLAll` hypothesis), `S_min = C_E`. -/
theorem coordMinBound_eq_coreLimit_of_pinnedDown (hreg : OmegaRegular Ω)
    (hpd : PinnedDown (coordMinBound hreg)) :
    coordMinBound hreg = coreLimit hreg :=
  le_antisymm (coordMinBound_le_coreLimit hreg) (coreLimit_least hreg (core_of_pinnedDown hreg hpd))

/-- **Sharpened stage-one closure theorem:** under `PLAll` and `PinnedDown S_top`, stage 1 stops
and `S_top = S_min = C_E`. -/
theorem stageOne_eq_coreLimit_of_plAll_pinnedDown (hreg : OmegaRegular Ω)
    (plAll : ∀ k (D : PosDemand (k + 1)),
      (∃ v : Fin (k + 1) → Ω, Realizes D v) → ∃ v : Fin (k + 1) → Ω, PointwiseLeast D v)
    (hpd : PinnedDown (iterCore hreg 1).1) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  have heq : (iterCore hreg 1).1 = coordMinBound hreg :=
    stageOne_eq_coordMinBound_of_plAll hreg plAll
  rw [heq] at hpd ⊢
  exact coordMinBound_eq_coreLimit_of_pinnedDown hreg hpd

end PinnedReduction

/-! ### 4. `Reach`-limit barrier and `< ω * 2` `PinnedBelow` calibration on `Ordinal.{0}` -/

section ConcreteCalibration

/-- **Every proper `Reach`-source is a limit point:** no `a` with an immediate predecessor `x ⋖ a`
can have `Reach a b` with `a < b`. -/
theorem not_covBy_of_proper_reach {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b x : Ω} (h : Reach a b) (ab : a < b) : ¬ (x ⋖ a) := by
  intro hcov
  obtain ⟨f, R⟩ := h.respond {x, a} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [hcov.lt.trans ab, ab])
  have hx : f x = x := R.fix x (by simp) hcov.lt
  have hxa : x < f a := hx ▸ R.mono x (by simp) a (by simp) hcov.lt
  have haa : f a < a := R.bound a (by simp)
  exact hcov.2 hxa haa

/-- No `LeastTop` of an unparameterized positive demand can have a proper `Reach`-target. -/
theorem leastTop_not_proper_reach {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} {D : PosDemand (k + 1)} {t b : Ω} (ht : LeastTop D t) (tb : t < b) :
    ¬ Reach t b := by
  classical
  intro hreach
  obtain ⟨v, hv, hvt⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  have low : ∀ p ∈ F, p < b := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hv.1.monotone (Fin.le_last i)).trans_lt (hvt.symm ▸ tb)
  obtain ⟨f, R⟩ := hreach.respond F low
  have hv' : Realizes D (f ∘ v) := hv.map sub R.mono R.keep
  have hge : t ≤ f (v (Fin.last k)) := ht.2 (f ∘ v) hv'
  have hlt : f (v (Fin.last k)) < t := R.bound _ (sub (Fin.last k))
  exact (not_lt_of_ge hge) hlt

/-- Lifting a demand `D : PosDemand (k + 1)` by appending `m` unconstrained trailing points
preserves `LeastTop` shifted by `+ m` in `Ordinal.{0}`. -/
private def liftRowReq {k : ℕ} (m : ℕ) (r : RowReq (k + 1)) : RowReq (k + m + 1) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

private theorem leastTop_add_nat {k : ℕ} {D : PosDemand (k + 1)} {t : Ordinal.{0}}
    (ht : LeastTop D t) (m : ℕ) :
    ∃ D' : PosDemand (k + m + 1), LeastTop (k := k + m) D' (t + (m : Ordinal.{0})) := by
  classical
  let D' : PosDemand (k + m + 1) := D.image (liftRowReq m)
  refine ⟨D', ?_, ?_⟩
  · obtain ⟨v, hv, hvt⟩ := ht.1
    let w : Fin (k + m + 1) → Ordinal.{0} := fun i =>
      if h : i.1 < k + 1 then v ⟨i.1, h⟩ else t + ((i.1 - k : ℕ) : Ordinal.{0})
    have hw_left (i : Fin (k + 1)) : w ⟨i.1, by omega⟩ = v i := by
      simp only [w, dif_pos i.2]
    have hw_mono : StrictMono w := by
      intro i j hij
      change i.1 < j.1 at hij
      by_cases hi : i.1 < k + 1 <;> by_cases hj : j.1 < k + 1
      · simp only [w, dif_pos hi, dif_pos hj]
        exact hv.1 hij
      · simp only [w, dif_pos hi, dif_neg hj]
        have hle : v ⟨i.1, hi⟩ ≤ t := hvt ▸ hv.1.monotone (Fin.le_last ⟨i.1, hi⟩)
        have hpos : (0 : Ordinal.{0}) < ((j.1 - k : ℕ) : Ordinal.{0}) := by
          exact_mod_cast (by omega : 0 < j.1 - k)
        exact hle.trans_lt (by simpa using (add_lt_add_iff_left t).mpr hpos)
      · omega
      · simp only [w, dif_neg hi, dif_neg hj]
        have hlt : ((i.1 - k : ℕ) : Ordinal.{0}) < ((j.1 - k : ℕ) : Ordinal.{0}) := by
          exact_mod_cast (by omega : i.1 - k < j.1 - k)
        exact (add_lt_add_iff_left t).mpr hlt
    have hw_real : Realizes D' w := by
      refine ⟨hw_mono, fun r' hr' => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      refine (hv.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowReq, padIdx, dif_pos hi', hw_left]
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowReq, padIdx, dif_pos hi', hw_left]
    refine ⟨w, hw_real, ?_⟩
    cases m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hlast : (Fin.last (k + 0)).1 < k + 1 := by simp
      simp only [w, dif_pos hlast]
      exact hvt
    | succ m' =>
      have hnot : ¬ (Fin.last (k + (m' + 1))).1 < k + 1 := by simp
      simp only [w, dif_neg hnot, Fin.val_last]
      congr 1
      exact_mod_cast (by omega : k + (m' + 1) - k = m' + 1)
  · intro w hw
    let v : Fin (k + 1) → Ordinal.{0} := fun i => w ⟨i.1, by omega⟩
    have hv : Realizes D v := by
      refine ⟨fun i j ij => hw.1 (by simpa using ij), fun r hr => ?_⟩
      have hr' : liftRowReq m r ∈ D' := Finset.mem_image_of_mem (liftRowReq m) hr
      refine (hw.2 _ hr').congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowReq, padIdx, dif_pos hi', v]
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRowReq, padIdx, dif_pos hi', v]
    have htv : t ≤ w ⟨k, by omega⟩ := ht.2 v hv
    have hstep : ∀ d : ℕ, (hd : k + d < k + m + 1) →
        t + (d : Ordinal.{0}) ≤ w ⟨k + d, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using htv
      | succ d ih =>
        intro hd
        have hlt : w ⟨k + d, by omega⟩ < w ⟨k + (d + 1), hd⟩ := hw.1 (by show k + d < k + (d + 1); omega)
        have h1 : t + (d : Ordinal.{0}) < w ⟨k + (d + 1), hd⟩ := (ih (by omega)).trans_lt hlt
        rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt h1
    simpa [Fin.last] using hstep m (by omega)

/-- Every finite ordinal `n < ω` is a `LeastTop`, hence `PinnedBelow`. -/
theorem leastTop_nat (n : ℕ) :
    ∃ D : PosDemand (n + 1), LeastTop D (n : Ordinal.{0}) := by
  have h0 : LeastTop (∅ : PosDemand 1) (0 : Ordinal.{0}) :=
    ⟨⟨fun _ => 0, ⟨fun i j h => by omega, by simp⟩, rfl⟩, fun w _ => zero_le⟩
  have h := leastTop_add_nat h0 n
  rw [Nat.zero_add, zero_add] at h
  exact h

theorem pinnedBelow_nat (n : ℕ) : PinnedBelow (n : Ordinal.{0}) := by
  obtain ⟨D, hD⟩ := leastTop_nat n
  exact pinnedBelow_of_leastTop hD

/-- No strictly monotone function can map `Fin (k + 1)` strictly below `(k : Ordinal.{0})`. -/
private theorem no_strictMono_lt_nat {k : ℕ} {f : ℕ → Ordinal.{0}}
    (hmono : ∀ a b, a < b → b ≤ k → f a < f b) (hlt : f k < (k : Ordinal.{0})) : False := by
  have hge : ∀ d ≤ k, (d : Ordinal.{0}) ≤ f d := by
    intro d
    induction d with
    | zero => intro _; exact zero_le
    | succ d ih =>
      intro hd
      have h1 : (d : Ordinal.{0}) < f (d + 1) :=
        (ih (by omega)).trans_lt (hmono d (d + 1) (by omega) hd)
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h1
  exact (not_lt_of_ge (hge k le_rfl)) hlt

/-- No `JointPins.E` row in `Ordinal.{0}` moves any finite ordinal `n < ω`. -/
private theorem fin_no_move_local {m : ℕ} {u v : ℕ → Ordinal.{0}} (hE : E m u v)
    {i : ℕ} (hi : i ≤ m) (hu : u i < ω) : u i = v i := by
  classical
  by_contra hne
  have hlt : u i < v i := lt_of_le_of_ne (hE.shape.le i hi) hne
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hu
  rcases hi.eq_or_lt with rfl | him
  · let S : Finset Ordinal.{0} := (Finset.range (k + 1)).image (fun d : ℕ => (d : Ordinal.{0}))
    have hlow : ∀ p ∈ S, p < v i := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      have hdk : (d : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by
        exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
      exact hdk.trans_lt (hk ▸ hlt)
    obtain ⟨f, R⟩ := hE.respond S hlow
    have memS (d : ℕ) (hd : d ≤ k) : (d : Ordinal.{0}) ∈ S :=
      Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩
    have hbd : f (k : Ordinal.{0}) < (k : Ordinal.{0}) := by
      have h := R.bound (k : Ordinal.{0}) (memS k le_rfl)
      rw [hk] at h
      exact h
    exact no_strictMono_lt_nat (k := k) (f := fun d => f (d : Ordinal.{0}))
      (fun a b ab bk => R.mono _ (memS a (by omega)) _ (memS b bk) (by exact_mod_cast ab))
      hbd
  · let S : Finset Ordinal.{0} :=
      insert (v i) ((Finset.range (k + 1)).image (fun d : ℕ => (d : Ordinal.{0})))
    have hlow : ∀ p ∈ S, p < v m := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hp
      rcases hp with rfl | ⟨d, hd, rfl⟩
      · exact hE.shape.right i m him le_rfl
      · have hdk : (d : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by
          exact_mod_cast (by omega : d ≤ k)
        exact (hdk.trans_lt (hk ▸ hlt)).trans (hE.shape.right i m him le_rfl)
    obtain ⟨f, R⟩ := hE.respond S hlow
    have memS (d : ℕ) (hd : d ≤ k) : (d : Ordinal.{0}) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩)
    have hpin : f (v i) = (k : Ordinal.{0}) := hk ▸ R.pin i hi (Finset.mem_insert_self _ _)
    have hlt_k : f (k : Ordinal.{0}) < (k : Ordinal.{0}) := by
      have h := R.mono (k : Ordinal.{0}) (memS k le_rfl) (v i) (Finset.mem_insert_self _ _)
        (hk ▸ hlt)
      rw [hpin] at h
      exact h
    exact no_strictMono_lt_nat (k := k) (f := fun d => f (d : Ordinal.{0}))
      (fun a b ab bk => R.mono _ (memS a (by omega)) _ (memS b bk) (by exact_mod_cast ab))
      hlt_k

/-- `Reach ω (ω + 1)` in `Ordinal.{0}`. -/
private theorem reach_omega_succ_local : Reach (ω : Ordinal.{0}) (ω + 1) := by
  classical
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => (lt_add_one ω).le⟩, fun F low => ?_⟩
  by_cases hmem : (ω : Ordinal.{0}) ∈ F
  · have hfin : ∀ p ∈ F.erase ω, ∃ n : ℕ, p = (n : Ordinal.{0}) := by
      intro p hp
      have hpF : p ∈ F := Finset.mem_of_mem_erase hp
      have hne : p ≠ ω := Finset.ne_of_mem_erase hp
      have hle : p ≤ ω := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using low p hpF)
      exact Ordinal.lt_omega0.mp (lt_of_le_of_ne hle hne)
    choose fN hfN using hfin
    let M : ℕ := (F.erase ω).attach.sup (fun p => fN p.1 p.2 + 1)
    let h : Ordinal.{0} → Ordinal.{0} := fun p => if p = ω then (M : Ordinal.{0}) else p
    have hltM : ∀ p ∈ F, p < ω → p < (M : Ordinal.{0}) := by
      intro p hp pω
      have hpe : p ∈ F.erase ω := Finset.mem_erase.mpr ⟨pω.ne, hp⟩
      rw [hfN p hpe]
      have hle : fN p hpe + 1 ≤ M :=
        Finset.le_sup (f := fun q : {x // x ∈ F.erase ω} => fN q.1 q.2 + 1)
          (Finset.mem_attach _ ⟨p, hpe⟩)
      exact_mod_cast (by omega : fN p hpe < M)
    have hmonoF : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
      intro p hp q hq pq
      have hqle : q ≤ ω := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using low q hq)
      have hpω : p < ω := pq.trans_le hqle
      by_cases hqω : q = ω
      · simp only [h, if_neg hpω.ne, if_pos hqω]
        exact hltM p hp hpω
      · simp only [h, if_neg hpω.ne, if_neg hqω]
        exact pq
    refine ⟨h, hmonoF, ?_, ?_, ?_, ?_⟩
    · intro p hp pω
      simp only [h, if_neg pω.ne]
    · intro i hi hq
      exact absurd (low _ hq) (lt_irrefl _)
    · intro p hp
      by_cases hpω : p = ω
      · simp only [h, if_pos hpω]
        exact Ordinal.natCast_lt_omega0 M
      · simp only [h, if_neg hpω]
        have hle : p ≤ ω := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using low p hp)
        exact lt_of_le_of_ne hle hpω
    · intro m u v hE inF
      have heq_all : ∀ i ≤ m, u i = v i := by
        intro i hi
        have hvm : v m ≤ ω :=
          Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using low _ (inF m le_rfl).2)
        have hvi : v i ≤ ω := by
          rcases hi.eq_or_lt with rfl | l
          · exact hvm
          · exact (hE.shape.right i m l le_rfl).le.trans hvm
        by_cases hlt : u i < ω
        · exact fin_no_move_local hE hi hlt
        · exact le_antisymm (hE.shape.le i hi) (hvi.trans (not_lt.mp hlt))
      refine (E.refl (fun i j ij jm =>
        hmonoF _ (inF i (by omega)).1 _ (inF j jm).1 (hE.shape.left i j ij jm))).congr
          (fun _ _ => rfl) (fun i hi => by simp only [Function.comp_apply, heq_all i hi])
  · refine ⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl,
      fun _ _ hq => absurd (low _ hq) (lt_irrefl _), ?_, fun _ _ _ h _ => h⟩
    intro p hp
    have hle : p ≤ ω := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using low p hp)
    exact lt_of_le_of_ne hle (fun heq => hmem (heq ▸ hp))

/-- The 2-variable demand requiring `Reach v₀ v₁`. -/
private def reachPairReq : RowReq 2 :=
  ⟨⟨0, by decide⟩, (fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩)⟩

private def reachPairDemandLocal : PosDemand 2 := {reachPairReq}

private theorem realizes_reachPair_iff (v : Fin 2 → Ordinal.{0}) :
    Realizes reachPairDemandLocal v ↔ v 0 < v 1 ∧ Reach (v 0) (v 1) := by
  constructor
  · intro ⟨hmono, hrows⟩
    refine ⟨hmono (by decide : (0 : Fin 2) < 1), ?_⟩
    have hE := hrows reachPairReq (Finset.mem_singleton_self _)
    exact hE.congr
      (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [reachPairReq, padIdx])
      (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [reachPairReq, padIdx])
  · rintro ⟨hlt, hreach⟩
    refine ⟨fun i j ij => by fin_cases i <;> fin_cases j <;> simp_all, fun r hr => ?_⟩
    obtain rfl : r = reachPairReq := Finset.mem_singleton.mp hr
    exact hreach.congr
      (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [reachPairReq, padIdx])
      (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [reachPairReq, padIdx])

/-- `ω` is `PinnedBelow` (it is the least 0-th coordinate of `reachPairDemandLocal`). -/
theorem pinnedBelow_omega : PinnedBelow (ω : Ordinal.{0}) := by
  refine ⟨1, reachPairDemandLocal, ⟨0, by decide⟩, ?_, ?_⟩
  · refine ⟨![ω, ω + 1], (realizes_reachPair_iff _).mpr ⟨lt_add_one ω, reach_omega_succ_local⟩, rfl⟩
  · intro w hw
    obtain ⟨hlt, hreach⟩ := (realizes_reachPair_iff w).mp hw
    by_contra! hw0
    exact (ne_of_lt hlt) (fin_no_move_local hreach le_rfl hw0)

/-- `ω + 1` is the `LeastTop` of `reachPairDemandLocal`. -/
theorem leastTop_omega_add_one : LeastTop reachPairDemandLocal (ω + 1 : Ordinal.{0}) := by
  refine ⟨⟨![ω, ω + 1], (realizes_reachPair_iff _).mpr ⟨lt_add_one ω, reach_omega_succ_local⟩, rfl⟩,
    ?_⟩
  intro w hw
  obtain ⟨hlt, hreach⟩ := (realizes_reachPair_iff w).mp hw
  have hw0 : (ω : Ordinal.{0}) ≤ w 0 := by
    by_contra! h
    exact (ne_of_lt hlt) (fin_no_move_local hreach le_rfl h)
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (hw0.trans_lt hlt)

/-- **Separation of `PinnedBelow` from `LeastTop`:** `ω` is `PinnedBelow` but is NOT the
`LeastTop` of any unparameterized finite positive `E`-demand. -/
theorem not_leastTop_omega :
    ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D (ω : Ordinal.{0}) := by
  rintro ⟨k, D, ht⟩
  exact leastTop_not_proper_reach ht (lt_add_one ω) reach_omega_succ_local

/-- Every ordinal strictly below `ω * 2` is `PinnedBelow` in ZFC (`PinnedDown (ω * 2)`). -/
theorem pinnedBelow_of_lt_omega_mul_two {α : Ordinal.{0}} (hα : α < ω * 2) :
    PinnedBelow α := by
  by_cases hlt : α < ω
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact pinnedBelow_nat n
  · have hge : ω ≤ α := not_lt.mp hlt
    have hsub : ω + (α - ω) = α := Ordinal.add_sub_cancel_of_le hge
    set β : Ordinal.{0} := α - ω
    rw [← hsub] at hα ⊢
    have hβ : β < ω := by
      have hmul : (ω : Ordinal.{0}) * 2 = ω + ω := by
        rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
      rw [hmul] at hα
      exact (add_lt_add_iff_left ω).mp hα
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβ
    rw [hn]
    cases n with
    | zero =>
      simpa using pinnedBelow_omega
    | succ m =>
      obtain ⟨D', hD'⟩ := leastTop_add_nat leastTop_omega_add_one m
      have h1m : (1 : Ordinal.{0}) + (m : Ordinal.{0}) = (m : Ordinal.{0}) + 1 := by
        exact_mod_cast Nat.add_comm 1 m
      have heq : (ω + 1 : Ordinal.{0}) + (m : Ordinal.{0}) = ω + ((m + 1 : ℕ) : Ordinal.{0}) := by
        rw [add_assoc, h1m, Nat.cast_succ]
      exact heq ▸ pinnedBelow_of_leastTop hD'

theorem pinnedDown_omega_mul_two : PinnedDown (ω * 2 : Ordinal.{0}) :=
  fun _ hα => pinnedBelow_of_lt_omega_mul_two hα

end ConcreteCalibration

/-! ### 5. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

/-- `ω ≤₁ ω + 1` in pure `R₁`, matching `reach_omega_succ_local`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by decide

/-- `¬ (ω + 1 ≤₁ ω + 2)` in pure `R₁`, matching `not_covBy_of_proper_reach` at successor `ω + 1`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero),
      by decide⟩ = false := by decide

/-- `ω · 2 ≤₁ ω · 2 + 1` in pure `R₁`, matching the next limit `Reach`-source `ω * 2`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 2 ONote.zero, by decide⟩
    ⟨ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 2 (ONote.oadd ONote.zero 1 ONote.zero),
      by decide⟩ = true := by decide

/-- `¬ (0 ≤₁ 1)` and `¬ (1 ≤₁ 2)` in pure `R₁`, matching `fin_no_move_local`. -/
example : intervalCheck
    ⟨ONote.zero, by decide⟩
    ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩ = false := by decide

example : intervalCheck
    ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
    ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩ = false := by decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsStageOne

#print axioms LogicUnity.CrossRepo.JointPinsStageOne.core_iff_stepCore_eq
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.iterCore_eq_coreLimit_iff_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.iterCore_eq_coreLimit_iff_succ_eq
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_eq_coreLimit_iff
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_eq_coreLimit_iff_param_closed
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.iterCore_strictMono_or_stabilizes
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.coreLimit_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.coordLt_wf
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.exists_coordMinimal_le
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.coordMinimal_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.leastTop_exists_coordMinimal
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_le_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.coordMinBound_le_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_eq_coordMinBound_of_plAll
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_lt_coordMinBound_iff
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_eq_coreLimit_iff_split
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.exists_leastCoord
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.leastCoord_lt_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.core_of_pinnedDown
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.coordMinBound_eq_coreLimit_of_pinnedDown
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.stageOne_eq_coreLimit_of_plAll_pinnedDown
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.not_covBy_of_proper_reach
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.leastTop_not_proper_reach
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.pinnedBelow_omega
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.not_leastTop_omega
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.pinnedBelow_of_lt_omega_mul_two
#print axioms LogicUnity.CrossRepo.JointPinsStageOne.pinnedDown_omega_mul_two
