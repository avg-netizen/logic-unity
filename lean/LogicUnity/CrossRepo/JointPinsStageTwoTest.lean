import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.ImageCoreStages

/-!
# JOINTPINS + Stage-1 INVARIANCE: Stage-Two Obstruction Analysis on `E` and `I`

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`):
> "Decide whether stage two exceeds stage one: on `E`, exhibit a realizable demand with
> parameters below `S_E` whose least top is `≥ S_E`, or prove parameter closure
> (`JointPinsStageOne.stageOne_eq_coreLimit_iff_param_closed`). On `I`, exhibit a finite `F`
> with no exact copy below `S_I` fixing `F ∩ S_I`, or prove `Covers S_I S_I`."

All theorems are unconditional in ZFC (no normal measure or large-cardinal hypothesis).
This file does **not** settle `S_E = C_E` or `S_I = C_I`; rather, it establishes:

1. **All-width `E`-barrier at every finite stage (`E_lt_iterCore_succ_iff`, `E_lt_stageOne_iff`):**
   For every width `m`, every `i ≤ m`, and every `E m x y` with `S_n ≤ x 0`,
   `x i < S_{n+1} ↔ y i < S_{n+1}`. At `n = 0` (`S_0 = ⊥`), unconditionally
   `E m x y → ∀ i ≤ m, x i < S_E ↔ y i < S_E`. Thus no `E`-row crosses `S_E` horizontally at
   any coordinate (strengthening `HardWallE S_E` to all widths). Also `S_E` is a nonzero limit
   point (`stageOne_ne_bot`, `stageOne_not_covBy`).

2. **Stage-by-stage invariance on `E` (`iterCore_invariant`, `stageOne_eq_coreLimit_invariant`):**
   Every finite stage `(iterCore hreg n).1` (in particular `S_E = (iterCore hreg 1).1`) is
   preserved by every initial-segment embedding between `OmegaRegular` well-orders. Hence `S_E`
   is one canonical countable ordinal in ZFC, and `S_E = C_E` is invariant across all
   `OmegaRegular` well-orders.

3. **Successor closure of `PinnedBelow` on `Ordinal.{0}` (`pinnedBelow_succ`,
   `least_not_pinnedBelow_isLimit`):**
   `PinnedBelow q → PinnedBelow (q + 1)` unconditionally; thus any least ordinal failing
   `PinnedBelow` must be a nonzero limit ordinal with `PinnedDown`.

4. **Full Stage-1, invariance, `CoordMinimalI`, and `PinnedDownI` theory on `I` (both signs):**
   - Stage stabilization and dichotomy for `ImageCore.next^[n] z` (`stageI_eq_leastCore_iff_succ_eq`,
     `stageOneI_eq_leastCore_iff_covers`, `stageI_strictMono_or_stabilizes`).
   - Exact `LeastTopI` characterization of `Iio (next a)` (`Iio_next_eq_leastTopI`), limitness
     of `S_I` (`stageOneI_pos`, `stageOneI_not_covBy`), and `Ordinal.cof C_I = ℵ₀`
     (`leastCoreI_cof_eq_aleph0`).
   - Stage-by-stage invariance on `I` (`next_initial_eq`, `stageI_initial_eq`): every finite
     stage `next^[n] bot` (including `S_I`) is an absolute countable ordinal across all `Reg`
     well-orders.
   - Signed `CoordMinimalI`, intermediate bound `S_min_I` (`S_I ≤ S_min_I ≤ C_I`), and the signed
     `PinnedDownI` core reduction (`coreI_of_pinnedDownI`, `coordMinBoundI_eq_leastCoreI_of_pinnedDownI`).

5. **Abstract signed toy-model separation (`ackRel_covers_zero_omega`, `ackRel_not_covers_zero_nat`,
   `ackRel_not_core_omega`, `ackRel_core_omega_add_omega`):**
   An explicit Ackermann/Rado-style binary relation `ackRel` on `Ordinal.{0}` has stage 1 equal
   to `ω` while `¬ AbsCore ackRel ω` (and `AbsCore ackRel (ω + ω)`), proving that purely abstract
   order-theoretic exact-copy reflection cannot force `S = C`.

6. **`R1Calculator` checks below `ε₀` (`by decide`):**
   Corroborates the ordering `ω^2 < ω^2 + ω < ω^2 + ω * 2 < ω^2 * 2` illustrating why
   unpinning a parameter in `LeastTopParam` can strictly lower the top.
-/

namespace LogicUnity.CrossRepo.JointPinsStageTwoTest

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageInvariance
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u v

/-! ### Part 1. `E`: All-width stage barrier, stage invariance, and `PinnedBelow` successor closure -/

section EStageBarrier

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **All-width stage-`n+1` barrier on `E`:** if `E m x y` and `(iterCore hreg n).1 ≤ x 0`,
then for every coordinate `i ≤ m`, `x i` lies below stage `n + 1` iff `y i` does. -/
theorem E_lt_iterCore_succ_iff (hreg : OmegaRegular Ω) (n : ℕ) {m : ℕ} {x y : ℕ → Ω}
    (hE : E m x y) (h0 : (iterCore hreg n).1 ≤ x 0) {i : ℕ} (hi : i ≤ m) :
    x i < (iterCore hreg (n + 1)).1 ↔ y i < (iterCore hreg (n + 1)).1 := by
  classical
  haveI : Uncountable Ω := hreg.uncountable
  constructor
  · intro hxi
    by_contra! hyi
    have hmem : x i ∈ stepCoreSet (iterCore hreg n).1 := by
      have eqIio := Iio_leastStrictBound_eq hreg (stepCoreSet_countable (iterCore hreg n).2)
        (fun hx yx => stepCoreSet_downward hx yx)
      have : x i ∈ Set.Iio (iterCore hreg (n + 1)).1 := hxi
      change x i ∈ Set.Iio (leastStrictBound hreg (stepCoreSet_countable (iterCore hreg n).2)) at this
      rwa [eqIio] at this
    rcases hmem with hlt_n | hparam
    · have hx0i : x 0 ≤ x i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact le_rfl
        · exact (hE.shape.left 0 i hpos hi).le
      exact (not_lt_of_ge (h0.trans hx0i)) hlt_n
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hxit⟩ := hparam
      have ht_lt : t < (iterCore hreg (n + 1)).1 :=
        leastStrictBound_gt hreg (stepCoreSet_countable (iterCore hreg n).2) t
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
      obtain ⟨v, hv, hvt⟩ := ht.1
      have hEi : E i x y :=
        (hE.restrict (φ := id) (fun a b ab _ => ab) rfl hi).congr
          (fun _ _ => rfl) (fun _ _ => rfl)
      let F : Finset Ω := Finset.univ.image v
      have sub (j : Fin (k + 1)) : v j ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ j)
      have low : ∀ p ∈ F, p < y i := by
        intro p hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        have hvj : v j ≤ t := by
          rcases (Fin.le_last j).eq_or_lt with rfl | hlt
          · exact hvt.le
          · exact (hv.1.1 hlt).le.trans hvt.le
        exact hvj.trans_lt (ht_lt.trans_le hyi)
      obtain ⟨h, R⟩ := hEi.respond F low
      have hv' : RealizesParam q (h ∘ v) := by
        refine ⟨hv.1.map sub R.mono R.keep, fun j p hp => ?_⟩
        have eq := hv.2 j p hp
        change h (v j) = p.1
        rw [eq]
        exact R.fix p.1 (eq ▸ sub j) (p.2.trans_le h0)
      have htle : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
      have hlt : h (v (Fin.last k)) < x i := R.bound _ (sub (Fin.last k))
      exact (not_lt_of_ge hxit) (htle.trans_lt hlt)
  · intro hyi
    exact (hE.shape.le i hi).trans_lt hyi

/-- **All-width stage-one barrier on `E`:** for every width `m`, every `E m x y`, and every
coordinate `i ≤ m`, `x i < S_E ↔ y i < S_E`. No `E`-row can cross `S_E` horizontally at any
coordinate. -/
theorem E_lt_stageOne_iff (hreg : OmegaRegular Ω) {m : ℕ} {x y : ℕ → Ω}
    (hE : E m x y) {i : ℕ} (hi : i ≤ m) :
    x i < (iterCore hreg 1).1 ↔ y i < (iterCore hreg 1).1 :=
  E_lt_iterCore_succ_iff hreg 0 hE (botElem_le hreg (x 0)) hi

/-- Stage one `S_E` is `Reach`-minimal (`Min1E S_E`): no ordinal `< S_E` reaches `S_E` by `E 0`. -/
theorem stageOne_is_min1E (hreg : OmegaRegular Ω) :
    JointPinsCoreHardWalls.Min1E (iterCore hreg 1).1 := by
  intro u hu hE
  exact lt_irrefl _ ((E_lt_stageOne_iff hreg hE le_rfl).mp hu)

/-- Stage one `S_E` is strictly above `botElem`. -/
theorem stageOne_ne_bot (hreg : OmegaRegular Ω) :
    botElem hreg < (iterCore hreg 1).1 := by
  haveI : Uncountable Ω := hreg.uncountable
  let D : PosDemand 1 := ∅
  have hreal : Realizes D (fun _ : Fin 1 => botElem hreg) :=
    ⟨fun {i j} hij => absurd hij (by omega), fun r hr => absurd hr (Finset.notMem_empty r)⟩
  have hlt : LeastTop D (botElem hreg) :=
    ⟨⟨_, hreal, rfl⟩, fun v _ => botElem_le hreg (v (Fin.last 0))⟩
  have hmem : botElem hreg ∈ Set.Iio (iterCore hreg 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨0, D⟩, botElem hreg, hlt, le_rfl⟩
  exact hmem

/-- Stage one `S_E` is a limit point (`¬ (x ⋖ S_E)`). -/
theorem stageOne_not_covBy (hreg : OmegaRegular Ω) (x : Ω) :
    ¬ (x ⋖ (iterCore hreg 1).1) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro hcov
  have hxmem : x ∈ Set.Iio (iterCore hreg 1).1 := hcov.lt
  rw [Iio_iterCore_one_eq_leastTops hreg] at hxmem
  obtain ⟨_, ⟨⟨k, D⟩, rfl⟩, t, ht, hxt⟩ := hxmem
  obtain ⟨v, hv, hvt⟩ := ht.1
  obtain ⟨u, htu⟩ := exists_gt t
  let emb : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
  let liftRow : RowReq (k + 1) → RowReq (k + 2) := fun r =>
    ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, (emb ∘ r.2.1, emb ∘ r.2.2)⟩
  let D' : PosDemand (k + 2) := D.image liftRow
  let v' : Fin (k + 2) → Ω := Fin.snoc v u
  have hv'_mono : StrictMono v' := by
    intro i j hij
    refine Fin.lastCases (motive := fun x => x < j → v' x < v' j) ?_ (fun i' => ?_) i hij
    · intro hlt
      exact absurd hlt (not_lt.mpr (Fin.le_last j))
    · refine Fin.lastCases (motive := fun y => i'.castSucc < y → v' i'.castSucc < v' y) ?_
        (fun j' => ?_) j
      · intro _
        simp only [v', Fin.snoc_castSucc, Fin.snoc_last]
        have : v i' ≤ t := by
          rcases (Fin.le_last i').eq_or_lt with rfl | hlt
          · exact hvt.le
          · exact (hv.1 hlt).le.trans hvt.le
        exact this.trans_lt htu
      · intro hlt
        simp only [v', Fin.snoc_castSucc]
        exact hv.1 (Fin.castSucc_lt_castSucc_iff.mp hlt)
  have hv'_real : Realizes D' v' := by
    refine ⟨hv'_mono, fun r' hr' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    refine (hv.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, emb, v', Fin.snoc_castSucc]
    · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, emb, v', Fin.snoc_castSucc]
  obtain ⟨t', ht'⟩ := exists_leastTop ⟨v', hv'_real⟩
  have htt' : t < t' := by
    obtain ⟨w, hw, hwt'⟩ := ht'.1
    have hw_sub : Realizes D (fun i : Fin (k + 1) => w (Fin.castSucc i)) := by
      refine ⟨fun i j hij => hw.1 (Fin.castSucc_lt_castSucc_iff.mpr hij), fun r hr => ?_⟩
      have hr' : liftRow r ∈ D' := Finset.mem_image_of_mem liftRow hr
      refine (hw.2 (liftRow r) hr').congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, emb]
      · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, emb]
    have hle : t ≤ w (Fin.castSucc (Fin.last k)) := ht.2 _ hw_sub
    have hlt : w (Fin.castSucc (Fin.last k)) < w (Fin.last (k + 1)) :=
      hw.1 (Fin.castSucc_lt_last _)
    exact hle.trans_lt (hwt' ▸ hlt)
  have ht'_lt : t' < (iterCore hreg 1).1 := by
    change t' ∈ Set.Iio (iterCore hreg 1).1
    rw [Iio_iterCore_one_eq_leastTops hreg]
    exact Set.mem_iUnion.mpr ⟨⟨k + 1, D'⟩, t', ht', le_rfl⟩
  exact hcov.2 (hxt.trans_lt htt') ht'_lt

end EStageBarrier

/-! ### Part 2. Stage-by-stage invariance on `E` -/

section EStageInvariance

variable {Ω : Type u} {Λ : Type v} [LinearOrder Ω] [WellFoundedLT Ω]
  [LinearOrder Λ] [WellFoundedLT Λ]

private theorem countable_mem_range_E (hregΩ : OmegaRegular Ω)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop))
    {q : Λ} (cq : (Set.Iio q).Countable) : q ∈ Set.range f := by
  have mono : StrictMono f := fun _ _ h => f.map_rel_iff.mpr h
  by_contra nr
  have sub : Set.range f ⊆ Set.Iio q := by
    rintro _ ⟨x, rfl⟩
    rcases lt_trichotomy (f x) q with l | l | l
    · exact l
    · exact absurd ⟨x, l⟩ nr
    · exact absurd (f.mem_range_of_rel l) nr
  have cu : (Set.univ : Set Ω).Countable := by
    have ci : (f '' Set.univ).Countable := cq.mono (by rw [Set.image_univ]; exact sub)
    exact Set.countable_of_injective_of_countable_image mono.injective.injOn ci
  obtain ⟨b, hb⟩ := hregΩ Set.univ cu
  exact lt_irrefl b (hb b trivial)

/-- Every initial-segment embedding between `OmegaRegular` well-orders preserves `botElem`. -/
theorem botElem_invariant (hregΩ : OmegaRegular Ω) (hregΛ : OmegaRegular Λ)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop)) :
    f (botElem hregΩ) = botElem hregΛ := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨x, hx⟩ := f.mem_range_of_rel hlt
    have hlt' : x < botElem hregΩ := f.map_rel_iff.mp (hx.symm ▸ hlt)
    exact (not_lt_of_ge (botElem_le hregΩ x)) hlt'
  · exact botElem_le hregΛ _

/-- Every initial-segment embedding between `OmegaRegular` well-orders preserves `stepCore`. -/
theorem stepCore_invariant (hregΩ : OmegaRegular Ω) (hregΛ : OmegaRegular Λ)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop))
    {a : Ω} (ha : (Set.Iio a).Countable) (hfa : (Set.Iio (f a)).Countable) :
    f (stepCore hregΩ a ha).1 = (stepCore hregΛ (f a) hfa).1 := by
  classical
  have mono : StrictMono f := fun _ _ h => f.map_rel_iff.mpr h
  have init : ∀ x p, p < f x → p ∈ Set.range f := fun x p h => f.mem_range_of_rel h
  haveI : Uncountable Ω := hregΩ.uncountable
  haveI : Uncountable Λ := hregΛ.uncountable
  -- Helper: map a ParamDemand a (k+1) forward along f
  let mapParam : ∀ {k : ℕ}, ParamDemand a (k + 1) → ParamDemand (f a) (k + 1) :=
    fun q => (fun i => (q.1 i).map (fun p => ⟨f p.1, mono p.2⟩), q.2)
  have real_iff : ∀ {k : ℕ} (q : ParamDemand a (k + 1)) (v : Fin (k + 1) → Ω),
      RealizesParam q v ↔ RealizesParam (mapParam q) (f ∘ v) := by
    intro k q v
    constructor
    · rintro ⟨⟨hvmono, hvrows⟩, hvpar⟩
      refine ⟨⟨mono.comp hvmono, fun r hr => ?_⟩, fun i p hp => ?_⟩
      · have hE := hvrows r hr
        have hEf := (E_initial mono init r.1.1 _ _).mp hE
        refine hEf.congr (fun j hj => ?_) (fun j hj => ?_)
        · simp [padIdx, Nat.lt_succ_of_le hj]
        · simp [padIdx, Nat.lt_succ_of_le hj]
      · simp only [mapParam, Option.map_eq_some_iff] at hp
        obtain ⟨p0, hp0, rfl⟩ := hp
        exact congrArg f (hvpar i p0 hp0)
    · rintro ⟨⟨hvmono, hvrows⟩, hvpar⟩
      refine ⟨⟨fun i j hij => mono.lt_iff_lt.mp (hvmono hij), fun r hr => ?_⟩, fun i p hp => ?_⟩
      · have hEf := hvrows r hr
        have hEf' : E r.1.1 (f ∘ padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
            (f ∘ padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2) :=
          hEf.congr (fun j hj => by simp [padIdx, Nat.lt_succ_of_le hj])
            (fun j hj => by simp [padIdx, Nat.lt_succ_of_le hj])
        exact (E_initial mono init r.1.1 _ _).mpr hEf'
      · exact mono.injective (hvpar i ⟨f p.1, mono p.2⟩ (by simp [mapParam, hp]))
  -- Show f '' stepCoreSet a = stepCoreSet (f a)
  apply le_antisymm
  · -- f (stepCore a) ≤ stepCore (f a)
    by_contra! hlt
    obtain ⟨x, hx⟩ := init _ _ hlt
    have hx_lt : x < (stepCore hregΩ a ha).1 := mono.lt_iff_lt.mp (hx.symm ▸ hlt)
    have hx_mem : x ∈ stepCoreSet a := by
      have eqIio := Iio_leastStrictBound_eq hregΩ (stepCoreSet_countable ha)
        (fun h1 h2 => stepCoreSet_downward h1 h2)
      change x ∈ Set.Iio (leastStrictBound hregΩ (stepCoreSet_countable ha)) at hx_lt
      rwa [eqIio] at hx_lt
    have hfx_mem : f x ∈ stepCoreSet (f a) := by
      rcases hx_mem with hxa | hparam
      · exact Or.inl (mono hxa)
      · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hxt⟩ := hparam
        have hft : LeastTopParam (mapParam q) (f t) := by
          refine ⟨?_, ?_⟩
          · obtain ⟨v, hv, hvt⟩ := ht.1
            exact ⟨f ∘ v, (real_iff q v).mp hv, congrArg f hvt⟩
          · intro w hw
            by_contra! hwlt
            have hw_in : ∀ i : Fin (k + 1), w i ∈ Set.range f := fun i => by
              have hwi : w i < f t := by
                rcases (Fin.le_last i).eq_or_lt with rfl | hlt'
                · exact hwlt
                · exact (hw.1.1 hlt').trans hwlt
              exact init t (w i) hwi
            let v : Fin (k + 1) → Ω := fun i => (hw_in i).choose
            have hfv : f ∘ v = w := funext fun i => (hw_in i).choose_spec
            have hv : RealizesParam q v := (real_iff q v).mpr (hfv.symm ▸ hw)
            have htle : t ≤ v (Fin.last k) := ht.2 v hv
            have hftle : f t ≤ w (Fin.last k) := by
              have := mono.monotone htle
              rwa [show f (v (Fin.last k)) = w (Fin.last k) from congrFun hfv (Fin.last k)] at this
            exact (not_lt_of_ge hftle) hwlt
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, mapParam q⟩, f t, hft, mono.monotone hxt⟩)
    have hlt2 : f x < (stepCore hregΛ (f a) hfa).1 :=
      leastStrictBound_gt hregΛ (stepCoreSet_countable hfa) (f x) hfx_mem
    exact lt_irrefl _ (hx ▸ hlt2)
  · -- stepCore (f a) ≤ f (stepCore a)
    refine leastStrictBound_le hregΛ (stepCoreSet_countable hfa) fun y hy => ?_
    rcases hy with hyfa | hparam
    · obtain ⟨x, rfl⟩ := init a y hyfa
      exact mono ((mono.lt_iff_lt.mp hyfa).trans_le (le_stepCore hregΩ a ha))
    · obtain ⟨_, ⟨⟨k, q'⟩, rfl⟩, t', ht', hyt'⟩ := hparam
      have ht'_cnt : (Set.Iio t').Countable := leastTopParam_countable hfa ht'
      obtain ⟨t, rfl⟩ := countable_mem_range_E hregΩ f ht'_cnt
      -- Pull back q' to a ParamDemand a (k+1)
      let ps : Fin (k + 1) → Option (Set.Iio a) := fun i =>
        match q'.1 i with
        | none => none
        | some p => some ⟨(init a p.1 p.2).choose,
            mono.lt_iff_lt.mp ((init a p.1 p.2).choose_spec.symm ▸ p.2)⟩
      let q : ParamDemand a (k + 1) := (ps, q'.2)
      have hmap : mapParam q = q' := by
        ext i : 2
        · cases hqi : q'.1 i with
          | none => simp [mapParam, q, ps, hqi]
          | some p =>
            simp only [mapParam, q, ps, hqi, Option.map_some]
            congr 1
            exact Subtype.ext (init a p.1 p.2).choose_spec
        · rfl
      have ht : LeastTopParam q t := by
        refine ⟨?_, ?_⟩
        · obtain ⟨w, hw, hwt⟩ := ht'.1
          have hw_in : ∀ i : Fin (k + 1), w i ∈ Set.range f := fun i => by
            rcases (Fin.le_last i).eq_or_lt with rfl | hlt'
            · exact ⟨t, hwt.symm⟩
            · exact init t (w i) ((hw.1.1 hlt').trans_eq hwt)
          let v : Fin (k + 1) → Ω := fun i => (hw_in i).choose
          have hfv : f ∘ v = w := funext fun i => (hw_in i).choose_spec
          have hv : RealizesParam q v := (real_iff q v).mpr (by rwa [hmap, hfv])
          have hvt : v (Fin.last k) = t :=
            mono.injective ((congrFun hfv (Fin.last k)).trans hwt)
          exact ⟨v, hv, hvt⟩
        · intro v hv
          have hfv : RealizesParam q' (f ∘ v) := hmap ▸ (real_iff q v).mp hv
          exact mono.le_iff_le.mp (ht'.2 (f ∘ v) hfv)
      have ht_lt : t < (stepCore hregΩ a ha).1 :=
        leastStrictBound_gt hregΩ (stepCoreSet_countable ha) t
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, ht, le_rfl⟩))
      exact hyt'.trans_lt (mono ht_lt)

/-- **Stage-by-stage invariance on `E`:** every finite stage `n` of `iterCore` (in particular
stage 1 `S_E`) is preserved by every initial-segment embedding between `OmegaRegular`
well-orders. -/
theorem iterCore_invariant (hregΩ : OmegaRegular Ω) (hregΛ : OmegaRegular Λ)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop)) (n : ℕ) :
    f (iterCore hregΩ n).1 = (iterCore hregΛ n).1 := by
  induction n with
  | zero => exact botElem_invariant hregΩ hregΛ f
  | succ n ih =>
    have hfa : (Set.Iio (f (iterCore hregΩ n).1)).Countable := by
      rw [ih]; exact (iterCore hregΛ n).2
    calc
      f (iterCore hregΩ (n + 1)).1
          = (stepCore hregΛ (f (iterCore hregΩ n).1) hfa).1 :=
            stepCore_invariant hregΩ hregΛ f (iterCore hregΩ n).2 hfa
      _ = (iterCore hregΛ (n + 1)).1 := by
            simp only [iterCore, stepCore, ih]

/-- **Invariance of the stage-1 stopping question on `E`:** `S_E = C_E` holds in `Ω` iff it
holds in `Λ` for any initial-segment embedding between `OmegaRegular` well-orders. -/
theorem stageOne_eq_coreLimit_invariant (hregΩ : OmegaRegular Ω) (hregΛ : OmegaRegular Λ)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop)) :
    (iterCore hregΩ 1).1 = coreLimit hregΩ ↔ (iterCore hregΛ 1).1 = coreLimit hregΛ := by
  have mono : StrictMono f := fun _ _ h => f.map_rel_iff.mpr h
  rw [stageOne_eq_coreLimit_iff hregΩ, stageOne_eq_coreLimit_iff hregΛ,
    ← mono.injective.eq_iff, iterCore_invariant hregΩ hregΛ f 2,
    iterCore_invariant hregΩ hregΛ f 1]

end EStageInvariance

/-! ### Part 3. Successor closure of `PinnedBelow` on `Ordinal.{0}` -/

section PinnedBelowSucc

/-- **Unconditional successor closure of `PinnedBelow` on `Ordinal.{0}`:**
if `q` is the least possible `i`-th coordinate of some finite positive `E`-demand, then so is
`q + 1`. -/
theorem pinnedBelow_succ {q : Ordinal.{0}} (hq : PinnedBelow q) :
    PinnedBelow (q + 1) := by
  classical
  obtain ⟨k, D, i, ⟨⟨v, hv, hvi⟩, hmin⟩⟩ := hq
  -- Note D : PosDemand (k + 1), i : Fin (k + 1), v : Fin (k + 1) → Ordinal.{0}
  by_cases hlast : i.1 = k
  · -- Case 1: i is Fin.last k; append a fresh unconstrained variable at the top
    have hi_eq : i = Fin.last k := Fin.ext hlast
    subst hi_eq
    let emb : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
    let liftRow : RowReq (k + 1) → RowReq (k + 2) := fun r =>
      ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, (emb ∘ r.2.1, emb ∘ r.2.2)⟩
    let D' : PosDemand (k + 2) := D.image liftRow
    let v' : Fin (k + 2) → Ordinal.{0} := Fin.snoc v (q + 1)
    have hv'_mono : StrictMono v' := by
      intro a b hab
      refine Fin.lastCases (motive := fun x => x < b → v' x < v' b) ?_ (fun a' => ?_) a hab
      · intro hlt
        exact absurd hlt (not_lt.mpr (Fin.le_last b))
      · refine Fin.lastCases (motive := fun y => a'.castSucc < y → v' a'.castSucc < v' y) ?_
          (fun b' => ?_) b
        · intro _
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last]
          have hva' : v a' ≤ q := by
            rcases (Fin.le_last a').eq_or_lt with rfl | hlt
            · exact hvi.le
            · exact (hv.1 hlt).le.trans hvi.le
          exact hva'.trans_lt (Order.lt_succ q)
        · intro hlt
          simp only [v', Fin.snoc_castSucc]
          exact hv.1 (Fin.castSucc_lt_castSucc_iff.mp hlt)
    have hv'_real : Realizes D' v' := by
      refine ⟨hv'_mono, fun r' hr' => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      refine (hv.2 r hr).congr (fun j hj => ?_) (fun j hj => ?_)
      · simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb, v', Fin.snoc_castSucc]
      · simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb, v', Fin.snoc_castSucc]
    refine ⟨k + 1, D', Fin.last (k + 1), ⟨⟨v', hv'_real, by simp [v']⟩, fun w hw => ?_⟩⟩
    have hw_sub : Realizes D (fun j : Fin (k + 1) => w (Fin.castSucc j)) := by
      refine ⟨fun a b hab => hw.1 (Fin.castSucc_lt_castSucc_iff.mpr hab), fun r hr => ?_⟩
      refine (hw.2 (liftRow r) (Finset.mem_image_of_mem liftRow hr)).congr
        (fun j hj => by simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb])
        (fun j hj => by simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb])
    have hqle : q ≤ w (Fin.castSucc (Fin.last k)) := hmin _ hw_sub
    have hlt : w (Fin.castSucc (Fin.last k)) < w (Fin.last (k + 1)) :=
      hw.1 (Fin.castSucc_lt_last (Fin.last k))
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (hqle.trans_lt hlt)
  · -- Case 2: i.1 < k, so i.1 + 1 < k + 1
    have hi1 : i.1 + 1 < k + 1 := by omega
    let i1 : Fin (k + 1) := ⟨i.1 + 1, hi1⟩
    have hii1 : i < i1 := by simp [Fin.lt_def, i1]
    have hvi1_ge : q + 1 ≤ v i1 := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (hvi ▸ hv.1 hii1)
    rcases hvi1_ge.eq_or_lt with hvi1_eq | hvi1_gt
    · -- Subcase 2a: v(i+1) = q + 1 already
      refine ⟨k, D, i1, ⟨⟨v, hv, hvi1_eq.symm⟩, fun w hw => ?_⟩⟩
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((hmin w hw).trans_lt (hw.1 hii1))
    · -- Subcase 2b: q + 1 < v(i+1), so insert a fresh variable at position i+1 mapped to q+1
      let idx : Fin (k + 2) := ⟨i.1 + 1, Nat.lt_succ_of_lt hi1⟩
      let emb : Fin (k + 1) → Fin (k + 2) := idx.succAbove
      let liftRow : RowReq (k + 1) → RowReq (k + 2) := fun r =>
        ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, (emb ∘ r.2.1, emb ∘ r.2.2)⟩
      let D' : PosDemand (k + 2) := D.image liftRow
      let v' : Fin (k + 2) → Ordinal.{0} := idx.insertNth (q + 1) v
      have hv'_mono : StrictMono v' := by
        intro a b hab
        by_cases ha : a = idx
        · subst ha
          have hb : b ≠ idx := ne_of_gt hab
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
          simp only [v', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hb' : i1 ≤ b' := by
            by_contra! h
            have : idx.succAbove b' = b'.castSucc :=
              Fin.succAbove_of_castSucc_lt idx b' (by simp [Fin.lt_def, idx, i1] at h ⊢; omega)
            rw [this] at hab
            simp [Fin.lt_def, idx] at hab
            simp [Fin.lt_def, i1] at h
            omega
          rcases hb'.eq_or_lt with rfl | hlt'
          · exact hvi1_gt
          · exact hvi1_gt.trans (hv.1 hlt')
        · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
          by_cases hb : b = idx
          · subst hb
            simp only [v', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            have ha' : a' ≤ i := by
              by_contra! h
              have hval : i.1 < a'.1 := Fin.lt_def.mp h
              have : idx.succAbove a' = a'.succ :=
                Fin.succAbove_of_le_castSucc idx a' (Fin.le_def.mpr (by change i.1 + 1 ≤ a'.1; omega))
              rw [this] at hab
              have hval2 : a'.1 + 1 < i.1 + 1 := Fin.lt_def.mp hab
              omega
            rcases ha'.eq_or_lt with rfl | hlt'
            · rw [hvi]; exact Order.lt_succ q
            · exact (hv.1 hlt').trans (hvi ▸ Order.lt_succ q)
          · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
            simp only [v', Fin.insertNth_apply_succAbove]
            exact hv.1 (idx.succAbove_lt_succAbove_iff.mp hab)
      have hv'_real : Realizes D' v' := by
        refine ⟨hv'_mono, fun r' hr' => ?_⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        refine (hv.2 r hr).congr (fun j hj => ?_) (fun j hj => ?_)
        · simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb, v', Fin.insertNth_apply_succAbove]
        · simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb, v', Fin.insertNth_apply_succAbove]
      refine ⟨k + 1, D', idx, ⟨⟨v', hv'_real, by simp [v']⟩, fun w hw => ?_⟩⟩
      have hw_sub : Realizes D (fun j : Fin (k + 1) => w (emb j)) := by
        refine ⟨fun a b hab => hw.1 (idx.succAbove_lt_succAbove_iff.mpr hab), fun r hr => ?_⟩
        refine (hw.2 (liftRow r) (Finset.mem_image_of_mem liftRow hr)).congr
          (fun j hj => by simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb])
          (fun j hj => by simp [liftRow, padIdx, Nat.lt_succ_of_le hj, emb])
      have hqle : q ≤ w (emb i) := hmin _ hw_sub
      have hlt : emb i < idx := by
        have : emb i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt idx i (by simp [Fin.lt_def, idx])
        rw [this]
        simp [Fin.lt_def, idx]
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (hqle.trans_lt (hw.1 hlt))

/-- Any least ordinal failing `PinnedBelow` is a nonzero limit ordinal satisfying `PinnedDown`. -/
theorem least_not_pinnedBelow_isLimit {L : Ordinal.{0}} (hnot : ¬ PinnedBelow L)
    (hdown : PinnedDown L) : 0 < L ∧ Order.IsSuccLimit L := by
  have hpos : 0 < L := by
    by_contra! hle
    have h0 : L = 0 := le_antisymm hle zero_le
    subst h0
    exact hnot (pinnedBelow_nat 0)
  refine ⟨hpos, ⟨?_, ?_⟩⟩
  · exact not_isMin_iff.mpr ⟨0, hpos⟩
  · intro x hcov
    have hsucc : L = x + 1 := by
      have h1 : Order.succ x ≤ L := Order.succ_le_of_lt hcov.lt
      have h2 : L ≤ Order.succ x := not_lt.mp fun hlt => hcov.2 (Order.lt_succ x) hlt
      simpa [Order.succ_eq_add_one] using le_antisymm h2 h1
    exact hnot (hsucc ▸ pinnedBelow_succ (hdown x hcov.lt))

end PinnedBelowSucc

/-! ### Part 4. `I` (`ImageCore`): Stage-1 theory, invariance, `CoordMinimalI`, and `PinnedDownI` -/

section ImageCoreStageOne

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

local notation "Fct" => SubtleOmega.Fact

/-- Helper: `Reg Ω` implies `OmegaRegular Ω` (same statement, different typeclass spelling). -/
private theorem reg_to_omegaRegular (reg : Reg Ω) : OmegaRegular Ω := reg

/-- Least element of a `Reg` well-order. -/
noncomputable def botI (reg : Reg Ω) : Ω := botElem (reg_to_omegaRegular reg)

theorem botI_le (reg : Reg Ω) (x : Ω) : botI reg ≤ x := botElem_le (reg_to_omegaRegular reg) x

theorem Iio_botI_countable (reg : Reg Ω) : (Set.Iio (botI reg)).Countable := by
  rw [botI, Iio_botElem_empty (reg_to_omegaRegular reg)]
  exact Set.countable_empty

/-- Stage `n` of the `ImageCore.next` iteration starting from `botI reg`. -/
noncomputable def stageI (reg : Reg Ω) (n : ℕ) : Ω := ImageCore.next^[n] (botI reg)

theorem stageI_countable (reg : Reg Ω) (n : ℕ) : (Set.Iio (stageI reg n)).Countable := by
  induction n with
  | zero => exact Iio_botI_countable reg
  | succ n ih =>
    change (Set.Iio (ImageCore.next^[n + 1] (botI reg))).Countable
    rw [Function.iterate_succ_apply']
    exact (next_spec reg ih).2.2.1

theorem stageI_mono (reg : Reg Ω) : Monotone (stageI reg) :=
  monotone_nat_of_le_succ fun n => by
    change ImageCore.next^[n] (botI reg) ≤ ImageCore.next^[n + 1] (botI reg)
    rw [Function.iterate_succ_apply']
    exact (next_spec reg (stageI_countable reg n)).1

/-- The canonical least core point `C_I` of `Ω` via `stage_core`. -/
noncomputable def leastCoreI (reg : Reg Ω) : Ω :=
  (stage_core reg (Iio_botI_countable reg)).choose

theorem leastCoreI_spec (reg : Reg Ω) :
    (∀ n, stageI reg n ≤ leastCoreI reg) ∧
    (∀ y < leastCoreI reg, ∃ n, y < stageI reg n) ∧
    CoreI (leastCoreI reg) ∧
    (Set.Iio (leastCoreI reg)).Countable ∧
    ∀ c', CoreI c' → leastCoreI reg ≤ c' := by
  have h := (stage_core reg (Iio_botI_countable reg)).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun c' hc' => h.2.2.2.2 c' (botI_le reg c') hc'⟩

theorem stageI_le_coreI (reg : Reg Ω) {c : Ω} (hc : CoreI c) (n : ℕ) :
    stageI reg n ≤ c :=
  ((leastCoreI_spec reg).1 n).trans ((leastCoreI_spec reg).2.2.2.2 c hc)

/-- Stage `n` of `ImageCore` equals `C_I` iff it is already a core point. -/
theorem stageI_eq_leastCore_iff_coreI (reg : Reg Ω) (n : ℕ) :
    stageI reg n = leastCoreI reg ↔ CoreI (stageI reg n) := by
  constructor
  · intro h; rw [h]; exact (leastCoreI_spec reg).2.2.1
  · intro hc
    exact le_antisymm ((leastCoreI_spec reg).1 n) ((leastCoreI_spec reg).2.2.2.2 _ hc)

/-- **Stage stabilization on `I`:** stage `n` reaches `C_I` iff stage `n + 1` equals stage `n`. -/
theorem stageI_eq_leastCore_iff_succ_eq (reg : Reg Ω) (n : ℕ) :
    stageI reg n = leastCoreI reg ↔ stageI reg (n + 1) = stageI reg n := by
  rw [stageI_eq_leastCore_iff_coreI reg n, ← next_eq_iff reg (stageI_countable reg n)]
  change ImageCore.next (stageI reg n) = stageI reg n ↔
    ImageCore.next^[n + 1] (botI reg) = ImageCore.next^[n] (botI reg)
  rw [Function.iterate_succ_apply']
  rfl

/-- **Stage-one stopping criterion on `I`:** `S_I = C_I` iff `Covers S_I S_I` iff `next S_I = S_I`. -/
theorem stageOneI_eq_leastCore_iff_covers (reg : Reg Ω) :
    stageI reg 1 = leastCoreI reg ↔ Covers (stageI reg 1) (stageI reg 1) := by
  rw [stageI_eq_leastCore_iff_coreI reg 1, coreI_iff_covers]

/-- **Dichotomy for the `ω`-stage hierarchy on `I`:** either `stageI` strictly increases up to
some finite stage `N` where it hits `C_I` and stays constant, or it is strictly increasing for
all `n : ℕ`. -/
theorem stageI_strictMono_or_stabilizes (reg : Reg Ω) :
    (∃ N : ℕ, (∀ n < N, stageI reg n < stageI reg (n + 1)) ∧
        ∀ n ≥ N, stageI reg n = leastCoreI reg) ∨
      StrictMono (stageI reg) := by
  classical
  by_cases hex : ∃ n : ℕ, stageI reg n = leastCoreI reg
  · left
    let N := Nat.find hex
    have hN : stageI reg N = leastCoreI reg := Nat.find_spec hex
    refine ⟨N, ?_, ?_⟩
    · intro n hn
      have hle : stageI reg n ≤ stageI reg (n + 1) := stageI_mono reg (Nat.le_succ n)
      rcases hle.eq_or_lt with heq | hlt
      · exact absurd ((stageI_eq_leastCore_iff_succ_eq reg n).mpr heq.symm)
          (Nat.find_min hex hn)
      · exact hlt
    · intro n hn
      exact le_antisymm ((leastCoreI_spec reg).1 n) (hN ▸ stageI_mono reg hn)
  · right
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hle : stageI reg n ≤ stageI reg (n + 1) := stageI_mono reg (Nat.le_succ n)
    rcases hle.eq_or_lt with heq | hlt
    · exact absurd ⟨n, (stageI_eq_leastCore_iff_succ_eq reg n).mpr heq.symm⟩ hex
    · exact hlt

/-- `F` has a copy fixing `< a` whose elements are all `≤ t`. -/
def TopCopyI (a : Ω) (F : Finset Ω) (t : Ω) : Prop :=
  ∃ h : Ω → Ω, Copy a F h ∧ ∀ p ∈ F, h p ≤ t

/-- `t` is the least top of any exact copy of `F` fixing `< a`. -/
def LeastTopI (a : Ω) (F : Finset Ω) (t : Ω) : Prop :=
  TopCopyI a F t ∧ ∀ t', TopCopyI a F t' → t ≤ t'

theorem exists_leastTopI (a : Ω) {F : Finset Ω} (hne : F.Nonempty) :
    ∃ t : Ω, LeastTopI a F t := by
  have hex : ∃ t : Ω, TopCopyI a F t :=
    ⟨F.max' hne, id,
      ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys _ _ => by simp⟩,
      fun p hp => Finset.le_max' F p hp⟩
  refine ⟨wellFounded_lt.min {t | TopCopyI a F t} hex,
    wellFounded_lt.min_mem {t | TopCopyI a F t} hex, fun t' ht' => ?_⟩
  exact not_lt.mp (wellFounded_lt.not_lt_min {t | TopCopyI a F t} ht')

/-- **Exact `LeastTopI` characterization of `Set.Iio (ImageCore.next a)`.** -/
theorem Iio_next_eq_leastTopI (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) (x : Ω) :
    x < ImageCore.next a ↔
      x < a ∨ ∃ (F : Finset Ω) (t : Ω), F.Nonempty ∧ LeastTopI a F t ∧ x ≤ t := by
  classical
  obtain ⟨ale, cov, -, least⟩ := next_spec reg ca
  constructor
  · intro hx
    by_cases hxa : x < a
    · exact Or.inl hxa
    · right
      have hax : a ≤ x := not_lt.mp hxa
      have hncov : ¬ Covers a x := fun hcov => (not_lt_of_ge (least x hax hcov)) hx
      unfold Covers at hncov
      push Not at hncov
      obtain ⟨F, hF⟩ := hncov
      have hne : F.Nonempty := by
        by_contra! hemp
        subst hemp
        obtain ⟨p, hp, _⟩ := hF id ⟨by simp, by simp, fun ys _ sub => by simp⟩
        exact Finset.notMem_empty p hp
      obtain ⟨t, ht⟩ := exists_leastTopI a hne
      obtain ⟨h, ch, hle⟩ := ht.1
      obtain ⟨p, hp, hxp⟩ := hF h ch
      exact ⟨F, t, hne, ht, hxp.trans (hle p hp)⟩
  · rintro (hxa | ⟨F, t, hne, ht, hxt⟩)
    · exact hxa.trans_le ale
    · obtain ⟨h, ch, hlt⟩ := cov F
      let m := (F.image h).max' (hne.image h)
      have hm_top : TopCopyI a F m :=
        ⟨h, ch, fun p hp => Finset.le_max' (F.image h) (h p) (Finset.mem_image_of_mem h hp)⟩
      have hm_lt : m < ImageCore.next a := by
        obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image h) (hne.image h))
        change (F.image h).max' (hne.image h) < ImageCore.next a
        rw [← hpm]
        exact hlt p hp
      exact (hxt.trans (ht.2 m hm_top)).trans_lt hm_lt

/-- Stage one `S_I` is strictly above `botI`. -/
theorem stageOneI_pos (reg : Reg Ω) : botI reg < stageI reg 1 := by
  have hcov : Covers (botI reg) (stageI reg 1) := (next_spec reg (Iio_botI_countable reg)).2.1
  obtain ⟨h, -, hlt⟩ := hcov {botI reg}
  exact (botI_le reg (h (botI reg))).trans_lt (hlt _ (Finset.mem_singleton_self _))

/-- Stage one `S_I` is a limit point (`¬ (x ⋖ S_I)`). -/
theorem stageOneI_not_covBy (reg : Reg Ω) (x : Ω) : ¬ (x ⋖ stageI reg 1) := by
  classical
  intro hcov
  have hlt := (Iio_next_eq_leastTopI reg (Iio_botI_countable reg) x).mp hcov.lt
  rcases hlt with hxbot | ⟨F, t, hne, ht, hxt⟩
  · exact (not_lt_of_ge (botI_le reg x)) hxbot
  · obtain ⟨h, ch, hle⟩ := ht.1
    obtain ⟨u, htu⟩ := reg_nomax reg t
    let G : Finset Ω := insert u (F.image h)
    have hGne : G.Nonempty := ⟨u, Finset.mem_insert_self u _⟩
    obtain ⟨t', ht'⟩ := exists_leastTopI (botI reg) hGne
    have htt' : t < t' := by
      obtain ⟨g, cg, gle⟩ := ht'.1
      have hgh_copy : Copy (botI reg) F (g ∘ h) := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp q hq pq
          exact cg.1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hp)) _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hq)) (ch.1 p hp q hq pq)
        · intro p _ pbot
          exact absurd pbot (not_lt_of_ge (botI_le reg p))
        · intro ys m sub
          rw [ch.2.2 ys m sub, ← List.map_map]
          exact cg.2.2 (ys.map h) m fun q hq => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem h (sub p hp))
      have htop_gh : TopCopyI (botI reg) F ((F.image (g ∘ h)).max' (hne.image _)) :=
        ⟨g ∘ h, hgh_copy, fun p hp =>
          Finset.le_max' (F.image (g ∘ h)) (g (h p)) (Finset.mem_image_of_mem (g ∘ h) hp)⟩
      obtain ⟨p₀, hp₀, hp₀eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (F.image (g ∘ h)) (hne.image _))
      have ht_le_gp0 : t ≤ g (h p₀) := by
        have := ht.2 _ htop_gh
        rwa [← hp₀eq] at this
      have hp0_lt_u : h p₀ < u := (hle p₀ hp₀).trans_lt htu
      have hgp0_lt_gu : g (h p₀) < g u :=
        cg.1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hp₀)) _
          (Finset.mem_insert_self u _) hp0_lt_u
      exact (ht_le_gp0.trans_lt hgp0_lt_gu).trans_le (gle u (Finset.mem_insert_self u _))
    have ht'_lt : t' < stageI reg 1 :=
      (Iio_next_eq_leastTopI reg (Iio_botI_countable reg) t').mpr
        (Or.inr ⟨G, t', hGne, ht', le_rfl⟩)
    exact hcov.2 (hxt.trans_lt htt') ht'_lt

/-- In `Ordinal.{0}`, the least core point `C_I` of `ImageCore` has cofinality `ℵ₀`. -/
theorem leastCoreI_cof_eq_aleph0 :
    Ordinal.cof (leastCoreI reg_ordinal.{0}) = Cardinal.aleph0 := by
  set c : Ordinal.{0} := leastCoreI reg_ordinal.{0}
  have hbot : botI reg_ordinal.{0} = 0 :=
    le_antisymm (botI_le reg_ordinal.{0} 0) zero_le
  have hc_pos : 0 < c :=
    hbot ▸ (stageOneI_pos reg_ordinal.{0}).trans_le ((leastCoreI_spec reg_ordinal.{0}).1 1)
  have hc_lim : Order.IsSuccLimit c := by
    refine ⟨not_isMin_iff.mpr ⟨0, hc_pos⟩, fun x hcov => ?_⟩
    obtain ⟨h, ch, hlt⟩ := (leastCoreI_spec reg_ordinal.{0}).2.2.1 {x, c}
    have hx : h x = x := ch.2.1 x (by simp) hcov.lt
    have hxc : x < h c := hx ▸ ch.1 x (by simp) c (by simp) hcov.lt
    exact hcov.2 hxc (hlt c (by simp))
  have hc_cnt : (Set.Iio c).Countable := (leastCoreI_spec reg_ordinal.{0}).2.2.2.1
  have hc_lt : c < (Cardinal.aleph 1).ord := lt_omega1_of_countable_Iio hc_cnt
  have hc_card : c.card ≤ Cardinal.aleph0 := by
    have hlt' : c.card < Cardinal.aleph 1 := by
      rwa [Cardinal.lt_ord] at hc_lt
    exact Cardinal.lt_aleph_one_iff.mp hlt'
  have hcof_le : Ordinal.cof c ≤ Cardinal.aleph0 :=
    (Ordinal.cof_le_card c).trans hc_card
  have hcof_ge : Cardinal.aleph0 ≤ Ordinal.cof c := by
    have h1 : 1 < Ordinal.cof c := Ordinal.one_lt_cof_iff.mpr hc_lim
    by_contra! hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    have hn1 : 1 < n := by
      rw [hn] at h1
      exact_mod_cast h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcof_ord : Ordinal.cof (Ordinal.cof c).ord = Ordinal.cof c := Ordinal.cof_ord_cof c
    rw [hn, Cardinal.ord_natCast, Nat.cast_succ, Ordinal.cof_add_one] at hcof_ord
    rw [hn, ← hcof_ord] at h1
    exact lt_irrefl _ h1
  exact le_antisymm hcof_le hcof_ge

end ImageCoreStageOne

/-! ### Part 5. Stage-by-stage invariance on `I` -/

section ImageCoreStageInvariance

variable {Ω : Type u} {Λ : Type v} [LinearOrder Ω] [WellFoundedLT Ω]
  [LinearOrder Λ] [WellFoundedLT Λ]

/-- `Covers a b` is preserved forward by initial-segment embeddings on countable points. -/
theorem covers_fwd {f : Ω → Λ} (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a b : Ω} (ca : (Set.Iio a).Countable) (hcov : Covers a b) :
    Covers (f a) (f b) := by
  classical
  intro F'
  have fi := fun zs l => fact_initial mono init (reg_nomax regΩ) zs l
  obtain ⟨h₁, c₁, cnt⟩ := ImageCore.reflect regΛ (iio_countable mono init ca) F'
  have r₁ : ∀ p ∈ F', h₁ p ∈ Set.range f := fun p hp =>
    countable_mem_range mono init regΩ (cnt p hp)
  let k : Λ → Ω := fun p => inv f a (h₁ p)
  have fk : ∀ p ∈ F', f (k p) = h₁ p := fun p hp => f_inv a (r₁ p hp)
  let F : Finset Ω := F'.image k
  obtain ⟨h₂, c₂, lt₂⟩ := hcov F
  refine ⟨fun p => f (h₂ (k p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono
    apply c₂.1 _ (Finset.mem_image_of_mem k hp) _ (Finset.mem_image_of_mem k hq)
    apply mono.lt_iff_lt.mp
    rw [fk p hp, fk q hq]
    exact c₁.1 p hp q hq pq
  · intro p hp pa
    have e₁ := c₁.2.1 p hp pa
    obtain ⟨x, rfl⟩ := init a p pa
    have xa : x < a := mono.lt_iff_lt.mp pa
    have kx : k (f x) = x := by
      change inv f a (h₁ (f x)) = x
      rw [e₁, inv_f mono]
    have xm : x ∈ F := Finset.mem_image.mpr ⟨f x, hp, kx⟩
    change f (h₂ (k (f x))) = f x
    rw [kx, c₂.2.1 x xm xa]
  · intro ys m sub
    have e1 : (ys.map k).map f = ys.map h₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => fk p (sub p hp)
    have e2 : ys.map (fun p => f (h₂ (k p))) = ((ys.map k).map h₂).map f := by
      rw [List.map_map, List.map_map]
      rfl
    rw [c₁.2.2 ys m sub, ← e1, ← fi, c₂.2.2 (ys.map k) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem k (sub p hp)), fi, e2]
  · intro p hp
    exact mono (lt₂ _ (Finset.mem_image_of_mem k hp))

/-- `Covers (f a) (f b)` pulls back to `Covers a b`. -/
theorem covers_bwd {f : Ω → Λ} (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a b : Ω} (hcov : Covers (f a) (f b)) : Covers a b := by
  classical
  intro F
  have fi := fun zs l => fact_initial mono init nomax zs l
  obtain ⟨h', c', lt'⟩ := hcov (F.image f)
  have r : ∀ p ∈ F, h' (f p) ∈ Set.range f := fun p hp =>
    init b _ (lt' _ (Finset.mem_image_of_mem f hp))
  let h : Ω → Ω := fun p => inv f b (h' (f p))
  have fh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => f_inv b (r p hp)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono.lt_iff_lt.mp
    rw [fh p hp, fh q hq]
    exact c'.1 _ (Finset.mem_image_of_mem f hp) _ (Finset.mem_image_of_mem f hq) (mono pq)
  · intro p hp pa
    apply mono.injective
    rw [fh p hp]
    exact c'.2.1 _ (Finset.mem_image_of_mem f hp) (mono pa)
  · intro ys m sub
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (fh p (sub p hp)).symm
    rw [fi ys m, c'.2.2 (ys.map f) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp)), e, ← fi]
  · intro p hp
    apply mono.lt_iff_lt.mp
    rw [fh p hp]
    exact lt' _ (Finset.mem_image_of_mem f hp)

/-- **One-step stage invariance on `I`:** `f (next a) = next (f a)` on countable points. -/
theorem next_initial_eq {f : Ω → Λ} (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) :
    f (ImageCore.next a) = ImageCore.next (f a) := by
  obtain ⟨ale, cov, -, least⟩ := next_spec regΩ ca
  have cfa : (Set.Iio (f a)).Countable := iio_countable mono init ca
  obtain ⟨fale, fcov, -, fleast⟩ := next_spec regΛ cfa
  have hle1 : ImageCore.next (f a) ≤ f (ImageCore.next a) :=
    fleast (f (ImageCore.next a)) (mono.monotone ale) (covers_fwd mono init regΩ regΛ ca cov)
  apply le_antisymm
  · rcases hle1.eq_or_lt with heq | hlt
    · exact heq.symm.le
    · obtain ⟨b, hb⟩ := init (ImageCore.next a) (ImageCore.next (f a)) hlt
      have hab : a ≤ b := mono.le_iff_le.mp (hb.symm ▸ fale)
      have hcovb : Covers a b := covers_bwd mono init (reg_nomax regΩ) (hb.symm ▸ fcov)
      exact mono.monotone (least b hab hcovb) |>.trans_eq hb
  · exact hle1

/-- **Stage-by-stage invariance on `I`:** every finite stage `stageI reg n` (in particular
stage 1 `S_I`) is preserved by every initial-segment embedding between `Reg` well-orders. -/
theorem stageI_initial_eq {f : Ω → Λ} (mono : StrictMono f)
    (init : ∀ a p, p < f a → p ∈ Set.range f) (regΩ : Reg Ω) (regΛ : Reg Λ) (n : ℕ) :
    f (stageI regΩ n) = stageI regΛ n := by
  induction n with
  | zero =>
    change f (botI regΩ) = botI regΛ
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨x, hx⟩ := init (botI regΩ) (botI regΛ) hlt
      have hlt' : x < botI regΩ := mono.lt_iff_lt.mp (hx.symm ▸ hlt)
      exact (not_lt_of_ge (botI_le regΩ x)) hlt'
    · exact botI_le regΛ _
  | succ n ih =>
    change f (ImageCore.next^[n + 1] (botI regΩ)) = ImageCore.next^[n + 1] (botI regΛ)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (next_initial_eq mono init regΩ regΛ (stageI_countable regΩ n)).trans (congrArg ImageCore.next ih)

/-- **Invariance of the stage-1 stopping question on `I`:** `S_I = C_I` holds in `Ω` iff it
holds in `Λ`. -/
theorem stageOneI_eq_leastCore_invariant {f : Ω → Λ} (mono : StrictMono f)
    (init : ∀ a p, p < f a → p ∈ Set.range f) (regΩ : Reg Ω) (regΛ : Reg Λ) :
    stageI regΩ 1 = leastCoreI regΩ ↔ stageI regΛ 1 = leastCoreI regΛ := by
  rw [stageI_eq_leastCore_iff_succ_eq regΩ 1, stageI_eq_leastCore_iff_succ_eq regΛ 1,
    ← mono.injective.eq_iff, stageI_initial_eq mono init regΩ regΛ 2,
    stageI_initial_eq mono init regΩ regΛ 1]

end ImageCoreStageInvariance

/-! ### Part 6. Signed `CoordMinimalI`, `S_min_I`, and `PinnedDownI` core reduction on `I` -/

section ImageCoreCoordMinimal

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Coordinatewise strict order on functions restricted to a `Finset Ω`. -/
def CoordLtI (F : Finset Ω) (h₁ h₂ : Ω → Ω) : Prop :=
  (∀ p ∈ F, h₁ p ≤ h₂ p) ∧ ∃ p ∈ F, h₁ p < h₂ p

theorem coordLtI_wf (F : Finset Ω) : WellFounded (CoordLtI F) := by
  classical
  let k := F.card
  let e : Fin k ↪o Ω := F.orderEmbOfFin rfl
  have surj : ∀ p ∈ F, ∃ i : Fin k, e i = p := fun p hp => by
    have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact this
  refine Subrelation.wf (r := InvImage (CoordLt (k := k)) (fun h => h ∘ e)) ?_
    (InvImage.wf (fun h => h ∘ e) (coordLt_wf (k := k)))
  intro h₁ h₂ ⟨hle, p, hp, hlt⟩
  obtain ⟨i, rfl⟩ := surj p hp
  exact ⟨fun j => hle (e j) (Finset.orderEmbOfFin_mem F rfl j), i, hlt⟩

/-- A coordinatewise-minimal unparameterized exact copy of `F` on `I` (preserving both signs
of `Fact`). -/
def CoordMinimalI (reg : Reg Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  Copy (botI reg) F h ∧
    ∀ h', Copy (botI reg) F h' → (∀ p ∈ F, h' p ≤ h p) → ∀ p ∈ F, h' p = h p

/-- Every unparameterized exact copy of `F` bounds a coordinatewise-minimal exact copy. -/
theorem exists_coordMinimalI_le (reg : Reg Ω) (F : Finset Ω) {h₀ : Ω → Ω}
    (ch₀ : Copy (botI reg) F h₀) :
    ∃ h, CoordMinimalI reg F h ∧ ∀ p ∈ F, h p ≤ h₀ p := by
  induction h₀ using (coordLtI_wf F).induction with
  | h h₀ ih =>
    by_cases hmin : ∀ h', Copy (botI reg) F h' → (∀ p ∈ F, h' p ≤ h₀ p) → ∀ p ∈ F, h' p = h₀ p
    · exact ⟨h₀, ⟨ch₀, hmin⟩, fun _ _ => le_rfl⟩
    · push Not at hmin
      obtain ⟨h', ch', hle, p, hp, hne⟩ := hmin
      have hlt : CoordLtI F h' h₀ := ⟨hle, p, hp, lt_of_le_of_ne (hle p hp) hne⟩
      obtain ⟨h, hcm, hle'⟩ := ih h' hlt ch'
      exact ⟨h, hcm, fun q hq => (hle' q hq).trans (hle q hq)⟩

/-- Every coordinatewise-minimal exact copy lies strictly below every `CoreI` point. -/
theorem coordMinimalI_lt_coreI (reg : Reg Ω) {F : Finset Ω} {h : Ω → Ω}
    (hcm : CoordMinimalI reg F h) {c : Ω} (hc : CoreI c) :
    ∀ p ∈ F, h p < c := by
  classical
  obtain ⟨g, cg, hlt⟩ := hc (F.image h)
  have hgh : Copy (botI reg) F (g ∘ h) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq pq
      exact cg.1 _ (Finset.mem_image_of_mem h hp) _ (Finset.mem_image_of_mem h hq)
        (hcm.1.1 p hp q hq pq)
    · intro p _ pbot
      exact absurd pbot (not_lt_of_ge (botI_le reg p))
    · intro ys m sub
      rw [hcm.1.2.2 ys m sub, ← List.map_map]
      exact cg.2.2 (ys.map h) m fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact Finset.mem_image_of_mem h (sub p hp)
  have hle : ∀ p ∈ F, g (h p) ≤ h p := fun p hp => by
    by_cases hpc : h p < c
    · exact (cg.2.1 (h p) (Finset.mem_image_of_mem h hp) hpc).le
    · exact (hlt (h p) (Finset.mem_image_of_mem h hp)).le.trans (not_lt.mp hpc)
  have heq := hcm.2 (g ∘ h) hgh hle
  intro p hp
  rw [← heq p hp]
  exact hlt (h p) (Finset.mem_image_of_mem h hp)

/-- Set of all values attained by coordinatewise-minimal exact copies on `I`. -/
def coordMinSetI (reg : Reg Ω) : Set Ω :=
  {q : Ω | ∃ (F : Finset Ω) (h : Ω → Ω) (p : Ω), p ∈ F ∧ CoordMinimalI reg F h ∧ h p = q}

theorem coordMinSetI_countable (reg : Reg Ω) : (coordMinSetI reg).Countable := by
  have hsub : coordMinSetI reg ⊆ Set.Iio (leastCoreI reg) := by
    rintro q ⟨F, h, p, hp, hcm, rfl⟩
    exact coordMinimalI_lt_coreI reg hcm (leastCoreI_spec reg).2.2.1 p hp
  exact (leastCoreI_spec reg).2.2.2.1.mono hsub

/-- Intermediate bound `S_min_I`: least strict upper bound of all coordinatewise-minimal exact
copy values on `I`. -/
noncomputable def coordMinBoundI (reg : Reg Ω) : Ω :=
  leastStrictBound (reg_to_omegaRegular reg) (coordMinSetI_countable reg)

theorem coordMinimalI_lt_coordMinBoundI (reg : Reg Ω) {F : Finset Ω} {h : Ω → Ω}
    (hcm : CoordMinimalI reg F h) {p : Ω} (hp : p ∈ F) :
    h p < coordMinBoundI reg :=
  leastStrictBound_gt (reg_to_omegaRegular reg) (coordMinSetI_countable reg) (h p)
    ⟨F, h, p, hp, hcm, rfl⟩

/-- `S_I ≤ S_min_I` unconditionally. -/
theorem stageOneI_le_coordMinBoundI (reg : Reg Ω) :
    stageI reg 1 ≤ coordMinBoundI reg := by
  by_contra! hlt
  rcases (Iio_next_eq_leastTopI reg (Iio_botI_countable reg) (coordMinBoundI reg)).mp hlt with
    hbot | ⟨F, t, hne, ht, hle⟩
  · exact (not_lt_of_ge (botI_le reg _)) hbot
  · obtain ⟨h₀, ch₀, h₀le⟩ := ht.1
    obtain ⟨h, hcm, hh₀⟩ := exists_coordMinimalI_le reg F ch₀
    have htop : TopCopyI (botI reg) F ((F.image h).max' (hne.image h)) :=
      ⟨h, hcm.1, fun p hp =>
        Finset.le_max' (F.image h) (h p) (Finset.mem_image_of_mem h hp)⟩
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image h) (hne.image h))
    have ht_le_hp : t ≤ h p := by
      have := ht.2 _ htop
      rwa [← hpeq] at this
    exact (not_lt_of_ge (hle.trans ht_le_hp)) (coordMinimalI_lt_coordMinBoundI reg hcm hp)

/-- `S_min_I ≤ C_I` unconditionally. -/
theorem coordMinBoundI_le_leastCoreI (reg : Reg Ω) :
    coordMinBoundI reg ≤ leastCoreI reg :=
  leastStrictBound_le (reg_to_omegaRegular reg) (coordMinSetI_countable reg) fun q hq => by
    obtain ⟨F, h, p, hp, hcm, rfl⟩ := hq
    exact coordMinimalI_lt_coreI reg hcm (leastCoreI_spec reg).2.2.1 p hp

/-- `q` is the least possible image of `p ∈ F` across all unparameterized exact copies of `F`. -/
def LeastCoordI (reg : Reg Ω) (F : Finset Ω) (p q : Ω) : Prop :=
  p ∈ F ∧ (∃ h, Copy (botI reg) F h ∧ h p = q) ∧ ∀ h, Copy (botI reg) F h → q ≤ h p

/-- `q` is pinned from below by some finite exact-copy constraint on `I`. -/
def PinnedBelowI (reg : Reg Ω) (q : Ω) : Prop :=
  ∃ F p, LeastCoordI reg F p q

/-- Every point strictly below `a` is `PinnedBelowI`. -/
def PinnedDownI (reg : Reg Ω) (a : Ω) : Prop :=
  ∀ q < a, PinnedBelowI reg q

/-- **Signed `PLAll`-free core reduction on `I`:** if every point below `S_min_I` is
`PinnedBelowI`, then `CoreI S_min_I` holds and hence `S_min_I = C_I`. -/
theorem coreI_of_pinnedDownI (reg : Reg Ω) (hdown : PinnedDownI reg (coordMinBoundI reg)) :
    CoreI (coordMinBoundI reg) := by
  classical
  intro F
  let Flow : Finset Ω := F.filter (· < coordMinBoundI reg)
  have hpin : ∀ q ∈ Flow, ∃ (G_q : Finset Ω), q ∈ G_q ∧
      ∀ h', Copy (botI reg) G_q h' → q ≤ h' q := by
    intro q hq
    have hq_lt : q < coordMinBoundI reg := (Finset.mem_filter.mp hq).2
    obtain ⟨F_q, p_q, hp_q, ⟨h_q, ch_q, hqp⟩, hmin_q⟩ := hdown q hq_lt
    refine ⟨F_q.image h_q, hqp ▸ Finset.mem_image_of_mem h_q hp_q, fun h' ch' => ?_⟩
    have hcomp : Copy (botI reg) F_q (h' ∘ h_q) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb ab
        exact ch'.1 _ (Finset.mem_image_of_mem h_q ha) _ (Finset.mem_image_of_mem h_q hb)
          (ch_q.1 a ha b hb ab)
      · intro a _ abot
        exact absurd abot (not_lt_of_ge (botI_le reg a))
      · intro ys m sub
        rw [ch_q.2.2 ys m sub, ← List.map_map]
        exact ch'.2.2 (ys.map h_q) m fun r hr => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
          exact Finset.mem_image_of_mem h_q (sub a ha)
    have := hmin_q (h' ∘ h_q) hcomp
    simpa [Function.comp_apply, hqp] using this
  let G_of : Ω → Finset Ω := fun q => if hq : q ∈ Flow then (hpin q hq).choose else ∅
  let G : Finset Ω := F ∪ Flow.biUnion G_of
  have hF_sub : F ⊆ G := Finset.subset_union_left
  have cid : Copy (botI reg) G id :=
    ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys _ _ => by simp⟩
  obtain ⟨h, hcm, hle⟩ := exists_coordMinimalI_le reg G cid
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    exact hcm.1.1 p (hF_sub hp) q (hF_sub hq) pq
  · intro p hp plt
    have hpFlow : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, plt⟩
    have hGq_sub : G_of p ⊆ G :=
      Finset.Subset.trans (Finset.subset_biUnion_of_mem G_of hpFlow) Finset.subset_union_right
    have hcopy_Gq : Copy (botI reg) (G_of p) h := by
      refine ⟨fun a ha b hb ab => hcm.1.1 a (hGq_sub ha) b (hGq_sub hb) ab,
        fun a _ abot => absurd abot (not_lt_of_ge (botI_le reg a)),
        fun ys m sub => hcm.1.2.2 ys m fun a ha => hGq_sub (sub a ha)⟩
    have hspec := (hpin p hpFlow).choose_spec
    have hge : p ≤ h p := by
      have : G_of p = (hpin p hpFlow).choose := dif_pos hpFlow
      exact hspec.2 h (this ▸ hcopy_Gq)
    exact le_antisymm (hle p (hF_sub hp)) hge
  · intro ys m sub
    exact hcm.1.2.2 ys m fun a ha => hF_sub (sub a ha)
  · intro p hp
    exact coordMinimalI_lt_coordMinBoundI reg hcm (hF_sub hp)

theorem coordMinBoundI_eq_leastCoreI_of_pinnedDownI (reg : Reg Ω)
    (hdown : PinnedDownI reg (coordMinBoundI reg)) :
    coordMinBoundI reg = leastCoreI reg :=
  le_antisymm (coordMinBoundI_le_leastCoreI reg)
    ((leastCoreI_spec reg).2.2.2.2 _ (coreI_of_pinnedDownI reg hdown))

end ImageCoreCoordMinimal

/-! ### Part 7. Abstract Signed Toy-Model Separation (`S_R = ω < C_R = ω + ω`)

Proves that purely abstract order-theoretic exact-copy reflection (without the internal
reflection/self-similarity laws of `E` or `I`) does **not** force stage 1 to equal the core. -/

section ToyModelSeparation

/-- Exact copy for an abstract binary relation `R` on `Ordinal.{0}`, fixing `< a`. -/
def AbsCopy (R : Ordinal.{0} → Ordinal.{0} → Prop) (a : Ordinal.{0})
    (F : Finset Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
  (∀ p ∈ F, p < a → h p = p) ∧
  (∀ p ∈ F, ∀ q ∈ F, R p q ↔ R (h p) (h q))

/-- Abstract `Covers` for `R`: every finite `F` has an exact copy below `b` fixing `< a`. -/
def AbsCovers (R : Ordinal.{0} → Ordinal.{0} → Prop) (a b : Ordinal.{0}) : Prop :=
  ∀ F : Finset Ordinal.{0}, ∃ h, AbsCopy R a F h ∧ ∀ p ∈ F, h p < b

/-- Abstract `Core` for `R`. -/
def AbsCore (R : Ordinal.{0} → Ordinal.{0} → Prop) (a : Ordinal.{0}) : Prop :=
  AbsCovers R a a

/-- Ackermann/Rado-style binary relation on `Ordinal.{0}`:
* `ackRel 0 y` holds iff `ω ≤ y`;
* on `1 ≤ m < n < ω`, `ackRel m n` holds iff bit `m` of `n` is `1`;
* `False` otherwise. -/
def ackRel (x y : Ordinal.{0}) : Prop :=
  (x = 0 ∧ (ω : Ordinal.{0}) ≤ y) ∨
  (∃ m n : ℕ, 1 ≤ m ∧ m < n ∧ x = (m : Ordinal.{0}) ∧ y = (n : Ordinal.{0}) ∧
    Nat.testBit n m = true)

private theorem ackRel_nat_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ackRel (m : Ordinal.{0}) (n : Ordinal.{0}) ↔ Nat.testBit n m = true := by
  constructor
  · rintro (⟨h0, _⟩ | ⟨m', n', _, _, hm', hn', hbit⟩)
    · have : m = 0 := Nat.cast_eq_zero.mp h0
      omega
    · have em : m = m' := Nat.cast_injective hm'
      have en : n = n' := Nat.cast_injective hn'
      rwa [em, en]
  · intro hbit
    exact Or.inr ⟨m, n, hm, hmn, rfl, rfl, hbit⟩

private theorem ackRel_false_of_ge {x y : Ordinal.{0}} (hxy : y ≤ x) : ¬ ackRel x y := by
  rintro (⟨rfl, hy⟩ | ⟨m, n, _, hmn, rfl, rfl, _⟩)
  · exact (not_lt_of_ge hxy) (Ordinal.omega0_pos.trans_le hy)
  · have : n ≤ m := Nat.cast_le.mp hxy
    omega

private theorem ackRel_zero_lt_omega {n : ℕ} : ¬ ackRel 0 (n : Ordinal.{0}) := by
  rintro (⟨_, hle⟩ | ⟨m, _, hm, _, h0, _, _⟩)
  · exact (not_lt_of_ge hle) (Ordinal.natCast_lt_omega0 n)
  · have : m = 0 := Nat.cast_eq_zero.mp h0.symm
    omega

private theorem sum_range_pow_two_lt (B : ℕ) :
    (∑ x ∈ Finset.range B, 2 ^ x) < 2 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

private theorem testBit_sum_pow_two {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f)
    (P : Fin k → Bool) (B : ℕ) (hB : ∀ i : Fin k, f i < B) :
    let N : ℕ := 2 ^ B + ∑ i : Fin k, if P i then 2 ^ (f i) else 0
    (∀ i : Fin k, f i < N) ∧ ∀ i : Fin k, Nat.testBit N (f i) = P i := by
  classical
  intro N
  have hlt_all : ∀ i : Fin k, f i < N := fun i => by
    have h1 : f i < B := hB i
    have h2 : B < 2 ^ B := Nat.lt_two_pow_self
    have h3 : 2 ^ B ≤ N := Nat.le_add_right _ _
    omega
  refine ⟨hlt_all, fun i => ?_⟩
  have hN_div : N / 2 ^ (f i) =
      2 ^ (B - f i) + (∑ j : Fin k, if P j then 2 ^ (f j) else 0) / 2 ^ (f i) := by
    have hdiv : 2 ^ (f i) ∣ 2 ^ B := Nat.pow_dvd_pow 2 (hB i).le
    rw [show N = 2 ^ B + ∑ j : Fin k, if P j then 2 ^ (f j) else 0 from rfl,
      Nat.add_div_of_dvd_right hdiv]
    rw [Nat.pow_div (hB i).le (by norm_num)]
  let lowSum : ℕ := ∑ j ∈ Finset.univ.filter (· < i), if P j then 2 ^ (f j) else 0
  let highSum : ℕ := ∑ j ∈ Finset.univ.filter (i < ·), if P j then 2 ^ (f j) else 0
  have hsplit : (∑ j : Fin k, if P j then 2 ^ (f j) else 0) =
      lowSum + (if P i then 2 ^ (f i) else 0) + highSum := by
    have h1 : (Finset.univ : Finset (Fin k)) =
        insert i (Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hnot : i ∉ Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [h1]
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj]
    ring
  have hlow_lt : lowSum < 2 ^ (f i) := by
    have hsub : (Finset.univ.filter (· < i)).image f ⊆ Finset.range (f i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hf (Finset.mem_filter.mp hj).2)
    calc
      lowSum ≤ ∑ j ∈ Finset.univ.filter (· < i), 2 ^ (f j) :=
            Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
      _ = ∑ x ∈ (Finset.univ.filter (· < i)).image f, 2 ^ x :=
            (Finset.sum_image (fun a _ b _ h => hf.injective h)).symm
      _ ≤ ∑ x ∈ Finset.range (f i), 2 ^ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ < 2 ^ (f i) := sum_range_pow_two_lt (f i)
  have hhigh_dvd : 2 ^ (f i + 1) ∣ highSum := by
    refine Finset.dvd_sum fun j hj => ?_
    have hij : f i + 1 ≤ f j := Nat.succ_le_of_lt (hf (Finset.mem_filter.mp hj).2)
    split_ifs
    · exact Nat.pow_dvd_pow 2 hij
    · exact dvd_zero _
  have hB_ge : 1 ≤ B - f i := by have := hB i; omega
  have h2B_even : 2 ∣ 2 ^ (B - f i) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B - f i ≠ 0)
    rw [hd, Nat.pow_succ]
    exact dvd_mul_left 2 _
  obtain ⟨qH, hqH⟩ := hhigh_dvd
  have hhigh_eq : highSum = 2 ^ (f i) * (2 * qH) := by
    rw [hqH, Nat.pow_succ]; ring
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hN_div, hsplit, hhigh_eq]
  have hpos : 0 < 2 ^ (f i) := Nat.two_pow_pos (f i)
  cases hPi : P i
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [show lowSum + 2 ^ (f i) * (2 * qH) = lowSum + (2 * qH) * 2 ^ (f i) by ring,
      Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
    obtain ⟨qB, hqB⟩ := h2B_even
    rw [hqB, Nat.and_comm]
    have hmod : (2 * qB + 2 * qH) &&& 1 = 0 := by
      rw [show 2 * qB + 2 * qH = 2 * (qB + qH) by ring, Nat.and_one_is_mod]
      omega
    rw [hmod]
    rfl
  · simp only [↓reduceIte]
    rw [show lowSum + 2 ^ (f i) + 2 ^ (f i) * (2 * qH) =
        lowSum + (1 + 2 * qH) * 2 ^ (f i) by ring,
      Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
    obtain ⟨qB, hqB⟩ := h2B_even
    rw [hqB, Nat.and_comm]
    have hmod : (2 * qB + (1 + 2 * qH)) &&& 1 = 1 := by
      rw [show 2 * qB + (1 + 2 * qH) = 2 * (qB + qH) + 1 by ring, Nat.and_one_is_mod]
      omega
    rw [hmod]
    rfl

/-- Every finite subset of `Ordinal.{0}` has an exact `ackRel`-copy strictly below `ω`. -/
theorem ackRel_covers_zero_omega : AbsCovers ackRel 0 (ω : Ordinal.{0}) := by
  classical
  intro F
  -- Build a strictly increasing Nat-valued embedding on F by induction on F.card
  suffices h : ∀ (n : ℕ) (e : Fin n ↪o Ordinal.{0}),
      ∃ g : Fin n → ℕ, (∀ i, 1 ≤ g i) ∧ StrictMono g ∧
        ∀ i j, ackRel (e i) (e j) ↔ ackRel (g i : Ordinal.{0}) (g j : Ordinal.{0}) by
    let e : Fin F.card ↪o Ordinal.{0} := F.orderEmbOfFin rfl
    obtain ⟨g, _, hgmono, hgeq⟩ := h F.card e
    have surj : ∀ p ∈ F, ∃ i : Fin F.card, e i = p := fun p hp => by
      have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact this
    let fn : Ordinal.{0} → Ordinal.{0} := fun p =>
      if hp : p ∈ F then (g (surj p hp).choose : Ordinal.{0}) else 0
    have hfn (i : Fin F.card) : fn (e i) = (g i : Ordinal.{0}) := by
      have hp : e i ∈ F := Finset.orderEmbOfFin_mem F rfl i
      simp only [fn, dif_pos hp]
      rw [e.injective (surj (e i) hp).choose_spec]
    refine ⟨fn, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp q hq pq
      obtain ⟨i, rfl⟩ := surj p hp
      obtain ⟨j, rfl⟩ := surj q hq
      rw [hfn i, hfn j]
      exact Nat.cast_lt.mpr (hgmono (e.strictMono.lt_iff_lt.mp pq))
    · intro p _ hp0
      exact absurd hp0 (not_lt_of_ge zero_le)
    · intro p hp q hq
      obtain ⟨i, rfl⟩ := surj p hp
      obtain ⟨j, rfl⟩ := surj q hq
      rw [hfn i, hfn j]
      exact hgeq i j
    · intro p hp
      obtain ⟨i, rfl⟩ := surj p hp
      rw [hfn i]
      exact Ordinal.natCast_lt_omega0 (g i)
  intro n
  induction n with
  | zero =>
    intro e
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro e
    let e' : Fin n ↪o Ordinal.{0} :=
      ⟨⟨fun i => e (Fin.castSucc i), fun a b hab => Fin.castSucc_injective n (e.injective hab)⟩,
        fun {a b} => e.map_rel_iff⟩
    obtain ⟨g', hg'pos, hg'mono, hg'eq⟩ := ih e'
    let B : ℕ := (Finset.univ.image g').sup id + 1
    have hB : ∀ i : Fin n, g' i < B := fun i => by
      have hle : g' i ≤ (Finset.univ.image g').sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem g' (Finset.mem_univ i))
      omega
    let P : Fin n → Bool := fun i => decide (ackRel (e (Fin.castSucc i)) (e (Fin.last n)))
    let N : ℕ := 2 ^ B + ∑ i : Fin n, if P i then 2 ^ (g' i) else 0
    have hspec := testBit_sum_pow_two g' hg'mono P B hB
    let g : Fin (n + 1) → ℕ := Fin.snoc g' N
    have hN_pos : 1 ≤ N := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      omega
    have hg_pos : ∀ i, 1 ≤ g i := fun i =>
      Fin.lastCases (by simpa [g] using hN_pos) (fun j => by simpa [g] using hg'pos j) i
    have hg_mono : StrictMono g := by
      intro i j hij
      refine Fin.lastCases (motive := fun x => x < j → g x < g j) ?_ (fun i' => ?_) i hij
      · intro hlt
        exact absurd hlt (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases (motive := fun y => i'.castSucc < y → g i'.castSucc < g y) ?_
          (fun j' => ?_) j
        · intro _
          simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
          exact hspec.1 i'
        · intro hlt
          simp only [g, Fin.snoc_castSucc]
          exact hg'mono (Fin.castSucc_lt_castSucc_iff.mp hlt)
    refine ⟨g, hg_pos, hg_mono, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact iff_of_false (ackRel_false_of_ge le_rfl) (ackRel_false_of_ge le_rfl)
      · exact iff_of_false
          (ackRel_false_of_ge (e.strictMono (Fin.castSucc_lt_last j')).le)
          (ackRel_false_of_ge (Nat.cast_le.mpr (hg_mono (Fin.castSucc_lt_last j')).le))
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
        rw [ackRel_nat_iff (hg'pos i') (hspec.1 i'), hspec.2 i']
        simp [P]
      · simp only [g, Fin.snoc_castSucc]
        exact hg'eq i' j'

/-- Stage 1 of `ackRel` is no smaller than `ω`: no finite `n` covers `ackRel` from `0`. -/
theorem ackRel_not_covers_zero_nat (n : ℕ) : ¬ AbsCovers ackRel 0 (n : Ordinal.{0}) := by
  intro hcov
  let F : Finset Ordinal.{0} := (Finset.range (n + 1)).image (fun k : ℕ => (k : Ordinal.{0}))
  obtain ⟨h, ch, hlt⟩ := hcov F
  have hcard : F.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : F.image h ⊆ (Finset.range n).image (fun k : ℕ => (k : Ordinal.{0})) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxn : h x < (n : Ordinal.{0}) := hlt x hx
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (hxn.trans (Ordinal.natCast_lt_omega0 n))
    rw [hm] at hxn ⊢
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.cast_lt.mp hxn), rfl⟩
  have hinj : Set.InjOn h F := fun a ha b hb hab => by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (ne_of_lt (ch.1 a ha b hb h1))
    · exact h1
    · exact absurd hab.symm (ne_of_lt (ch.1 b hb a ha h1))
  have hle : (F.image h).card ≤ ((Finset.range n).image (fun k : ℕ => (k : Ordinal.{0}))).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcard,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
  omega

/-- Stage 2 strictly exceeds stage 1 for `ackRel`: `¬ AbsCore ackRel ω`, witnessed by `{0, ω}`. -/
theorem ackRel_not_core_omega : ¬ AbsCore ackRel (ω : Ordinal.{0}) := by
  intro hcore
  let F : Finset Ordinal.{0} := {0, (ω : Ordinal.{0})}
  obtain ⟨h, ch, hlt⟩ := hcore F
  have h0_mem : (0 : Ordinal.{0}) ∈ F := by simp [F]
  have hw_mem : (ω : Ordinal.{0}) ∈ F := by simp [F]
  have h0_fix : h 0 = 0 := ch.2.1 0 h0_mem Ordinal.omega0_pos
  have hrel : ackRel 0 (ω : Ordinal.{0}) := Or.inl ⟨rfl, le_rfl⟩
  have hrel' : ackRel 0 (h (ω : Ordinal.{0})) := by
    rw [← h0_fix]
    exact (ch.2.2 0 h0_mem (ω : Ordinal.{0}) hw_mem).mp hrel
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (hlt (ω : Ordinal.{0}) hw_mem)
  rw [hm] at hrel'
  exact ackRel_zero_lt_omega hrel'

/-- `ω + ω` is a core point of `ackRel`, so `S_R = ω < C_R ≤ ω + ω`. -/
theorem ackRel_core_omega_add_omega : AbsCore ackRel ((ω : Ordinal.{0}) + ω) := by
  classical
  intro F
  have hexM : ∃ M : ℕ, ∀ p ∈ F, p < (ω : Ordinal.{0}) + ω → p < (ω : Ordinal.{0}) + (M : Ordinal.{0}) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases ha : a < (ω : Ordinal.{0}) + ω
      · by_cases haw : a < (ω : Ordinal.{0})
        · refine ⟨M, fun p hp hlt => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hps
          · exact haw.trans_le le_self_add
          · exact hM p hps hlt
        · have hdiff : a - (ω : Ordinal.{0}) < ω := by
            have hle : (ω : Ordinal.{0}) ≤ a := not_lt.mp haw
            have := Ordinal.add_sub_cancel_of_le hle
            by_contra! hge
            have h1 : (ω : Ordinal.{0}) + ω ≤ (ω : Ordinal.{0}) + (a - ω) :=
              add_le_add_right hge _
            rw [this] at h1
            exact (not_lt_of_ge h1) ha
          obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiff
          have ha_eq : a = (ω : Ordinal.{0}) + (k : Ordinal.{0}) := by
            rw [← hk, Ordinal.add_sub_cancel_of_le (not_lt.mp haw)]
          refine ⟨max M (k + 1), fun p hp hlt => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hps
          · rw [ha_eq]
            exact add_lt_add_right
              (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right M (k + 1)))) _
          · exact (hM p hps hlt).trans_le
              (add_le_add_right (Nat.cast_le.mpr (le_max_left M (k + 1))) _)
      · refine ⟨M, fun p hp hlt => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact absurd hlt ha
        · exact hM p hps hlt
  obtain ⟨M, hM⟩ := hexM
  let Fhi : Finset Ordinal.{0} := F.filter (fun p => (ω : Ordinal.{0}) + ω ≤ p)
  let e : Fin Fhi.card ↪o Ordinal.{0} := Fhi.orderEmbOfFin rfl
  have surj : ∀ p ∈ Fhi, ∃ i : Fin Fhi.card, e i = p := fun p hp => by
    have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact this
  let h : Ordinal.{0} → Ordinal.{0} := fun p =>
    if hp : p ∈ Fhi then (ω : Ordinal.{0}) + ((M + (surj p hp).choose.1 : ℕ) : Ordinal.{0}) else p
  have hhi (i : Fin Fhi.card) :
      h (e i) = (ω : Ordinal.{0}) + ((M + i.1 : ℕ) : Ordinal.{0}) := by
    have hp : e i ∈ Fhi := Finset.orderEmbOfFin_mem Fhi rfl i
    simp only [h, dif_pos hp]
    rw [e.injective (surj (e i) hp).choose_spec]
  have hlow (p : Ordinal.{0}) (hp : p < (ω : Ordinal.{0}) + ω) : h p = p := by
    have hnot : p ∉ Fhi := fun hmem => (not_lt_of_ge (Finset.mem_filter.mp hmem).2) hp
    simp [h, hnot]
  have hge_omega_of_hi : ∀ p ∈ Fhi, (ω : Ordinal.{0}) ≤ h p := fun p hp => by
    obtain ⟨i, rfl⟩ := surj p hp
    rw [hhi i]
    exact le_self_add
  have hlt_ww_of_hi : ∀ p ∈ Fhi, h p < (ω : Ordinal.{0}) + ω := fun p hp => by
    obtain ⟨i, rfl⟩ := surj p hp
    rw [hhi i]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 (M + i.1)) _
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    by_cases hph : (ω : Ordinal.{0}) + ω ≤ p
    · have hqh : (ω : Ordinal.{0}) + ω ≤ q := hph.trans pq.le
      obtain ⟨i, rfl⟩ := surj p (Finset.mem_filter.mpr ⟨hp, hph⟩)
      obtain ⟨j, rfl⟩ := surj q (Finset.mem_filter.mpr ⟨hq, hqh⟩)
      rw [hhi i, hhi j]
      have hij : i.1 < j.1 := e.strictMono.lt_iff_lt.mp pq
      exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
    · rw [hlow p (not_le.mp hph)]
      by_cases hqh : (ω : Ordinal.{0}) + ω ≤ q
      · obtain ⟨j, rfl⟩ := surj q (Finset.mem_filter.mpr ⟨hq, hqh⟩)
        rw [hhi j]
        exact (hM p hp (not_le.mp hph)).trans_le
          (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right M j.1)) _)
      · rw [hlow q (not_le.mp hqh)]
        exact pq
  · intro p _ plt
    exact hlow p plt
  · intro p hp q hq
    by_cases hph : (ω : Ordinal.{0}) + ω ≤ p
    · have hp_ge : (ω : Ordinal.{0}) ≤ p := le_self_add.trans hph
      have hhp_ge : (ω : Ordinal.{0}) ≤ h p := hge_omega_of_hi p (Finset.mem_filter.mpr ⟨hp, hph⟩)
      have h1 : ¬ ackRel p q := by
        rintro (⟨rfl, _⟩ | ⟨m, _, _, _, rfl, _, _⟩)
        · exact (not_lt_of_ge hp_ge) Ordinal.omega0_pos
        · exact (not_lt_of_ge hp_ge) (Ordinal.natCast_lt_omega0 m)
      have h2 : ¬ ackRel (h p) (h q) := by
        rintro (⟨h0, _⟩ | ⟨m, _, _, _, hm, _, _⟩)
        · exact (not_lt_of_ge hhp_ge) (h0 ▸ Ordinal.omega0_pos)
        · exact (not_lt_of_ge hhp_ge) (hm ▸ Ordinal.natCast_lt_omega0 m)
      exact iff_of_false h1 h2
    · rw [hlow p (not_le.mp hph)]
      by_cases hqh : (ω : Ordinal.{0}) + ω ≤ q
      · have hq_ge : (ω : Ordinal.{0}) ≤ q := le_self_add.trans hqh
        have hhq_ge : (ω : Ordinal.{0}) ≤ h q := hge_omega_of_hi q (Finset.mem_filter.mpr ⟨hq, hqh⟩)
        constructor
        · rintro (⟨rfl, _⟩ | ⟨_, n, _, _, _, rfl, _⟩)
          · exact Or.inl ⟨rfl, hhq_ge⟩
          · exact absurd hq_ge (not_le.mpr (Ordinal.natCast_lt_omega0 n))
        · rintro (⟨rfl, _⟩ | ⟨_, n, _, _, _, hn, _⟩)
          · exact Or.inl ⟨rfl, hq_ge⟩
          · exact absurd hhq_ge (not_le.mpr (hn ▸ Ordinal.natCast_lt_omega0 n))
      · rw [hlow q (not_le.mp hqh)]
  · intro p hp
    by_cases hph : (ω : Ordinal.{0}) + ω ≤ p
    · exact hlt_ww_of_hi p (Finset.mem_filter.mpr ⟨hp, hph⟩)
    · rw [hlow p (not_le.mp hph)]
      exact not_le.mp hph

end ToyModelSeparation

/-! ### Part 8. `R1Calculator` corroborations below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

/-- Parameter-raising phenomenon below `ε₀`: in pure `R₁`, `ω^2 + ω ≤₁ ω^2 + ω * 2` holds
while `ω^2 + ω * 2 < ω^2 * 2`, whereas `¬ (ω^2 ≤₁ ω^2 + ω * 2)`? No, `ω^2 ≤₁ ω^2 + 1` holds!
Specifically, we check `ω^2 ≤₁ ω^2 + 1`, `ω^2 + ω ≤₁ ω^2 + ω + 1`, and `¬ (ω^2 + 1 ≤₁ ω^2 + 2)`
via `R1Calculator.intervalCheck` (`by decide`). -/
theorem r1_param_raising_check :
    intervalCheck
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero, by decide⟩
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
        by decide⟩ = true ∧
    intervalCheck
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1
        (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero), by decide⟩
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1
        (ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero)),
        by decide⟩ = true ∧
    intervalCheck
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero),
        by decide⟩
      ⟨ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 2 ONote.zero),
        by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsStageTwoTest

#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.E_lt_iterCore_succ_iff
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.E_lt_stageOne_iff
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOne_is_min1E
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOne_ne_bot
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOne_not_covBy
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.iterCore_invariant
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOne_eq_coreLimit_invariant
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.pinnedBelow_succ
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.least_not_pinnedBelow_isLimit
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageI_eq_leastCore_iff_succ_eq
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOneI_eq_leastCore_iff_covers
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageI_strictMono_or_stabilizes
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.Iio_next_eq_leastTopI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOneI_pos
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOneI_not_covBy
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.leastCoreI_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.next_initial_eq
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageI_initial_eq
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOneI_eq_leastCore_invariant
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.exists_coordMinimalI_le
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.coordMinimalI_lt_coreI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.stageOneI_le_coordMinBoundI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.coordMinBoundI_le_leastCoreI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.coreI_of_pinnedDownI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.coordMinBoundI_eq_leastCoreI_of_pinnedDownI
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.ackRel_covers_zero_omega
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.ackRel_not_covers_zero_nat
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.ackRel_not_core_omega
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.ackRel_core_omega_add_omega
#print axioms LogicUnity.CrossRepo.JointPinsStageTwoTest.r1_param_raising_check

