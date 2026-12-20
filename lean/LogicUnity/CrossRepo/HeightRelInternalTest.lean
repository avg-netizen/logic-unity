import LogicUnity.CrossRepo.HeightRelStopsChainCut
import LogicUnity.CrossRepo.RnBeyondCore
import R1Calculator.Correctness

/-!
# HEIGHT (`C = W`, `Stops` & `Rich`): All-Base `chainCut ρ` Reach Through `chainCut ρ · ω`,
Global Base-1 `RelStops 1 ↔ Stops R`, and All-Base Relative Internal Test

Target: `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, `RoadmapHeight.internal_test`: `Stops` & `Rich`).

### Main Results (all sorry-free, zero `native_decide`, standard axioms only)

1. **All-Base Absorption, Additive Principality, and Divisibility at `chainCut ρ` (arbitrary `AddIndec ρ`):**
   - `firstRoot_add_firstTop_eq`: `firstRoot ρ k + firstTop ρ k = firstTop ρ k` for all `k : ℕ`.
   - `chainCut_isPrincipal_add`: `IsPrincipal (· + ·) (chainCut ρ)`.
   - `chainCut_dvd`: `ρ ∣ chainCut ρ`.

2. **Unconditional All-Base Beyond-`chainCut ρ` Reach Through `chainCut ρ · ω` (arbitrary `AddIndec ρ`):**
   - `chainCut_rel1_add_self`: `rel1 ρ (chainCut ρ) (chainCut ρ + chainCut ρ)`.
   - `chainCut_rel1_mul_nat`: for all `n ≥ 1`, `rel1 ρ (chainCut ρ) (chainCut ρ * (n : O))`.
   - `chainCut_rel1_mul_omega`: `rel1 ρ (chainCut ρ) (chainCut ρ * ω)`.
   - `chainCut_mul_nat_rel1_mul_omega`: for all `n ≥ 1`, `rel1 ρ (chainCut ρ * (n : O)) (chainCut ρ * ω)`.
   - `not_min1_in_chainCut_mul_omega`, `not_relStops_in_chainCut_mul_omega`,
     `not_wall_in_chainCut_mul_omega`: no `Min1 (rel1 ρ)` or `RelStops ρ` in
     `(chainCut ρ, chainCut ρ * ω]`, and no `Wall (rel1 ρ)` in `[chainCut ρ, chainCut ρ * ω)`.
   - `not_rel2_from_chainCut` & `not_rel2_from_chainCut_mul_nat`: no proper `rel2 ρ`-successor
     from `chainCut ρ` or `chainCut ρ * n` (`n ≥ 1`).

3. **Unconditional Global Base-1 `rel1 1 coreBound y` and Global `RelStops 1 ↔ Stops R`:**
   - `rel1_one_coreBound_all`: for every `y ≥ coreBound`, `rel1 1 coreBound y` (no `presents` needed).
   - `relStops_one_upper`: `RelStops 1 L → L ≤ coreBound` for every `L : O`.
   - `relStops_one_iff_stops_global`: `RelStops 1 L ↔ Stops R L` for **every** `L : O`
     (removing the `L ≤ coreBound` hypothesis of `HeightRelStopsChainCut.relStops_one_iff_stops_of_le_coreBound`).
   - `relStops_one_iff_global`: exact global classification of `RelStops 1 L` across all of `Ord`.

4. **All-Base `RelRich ρ` and Relative `RoadmapHeight.internal_test`:**
   - `RelRich ρ L`: `∀ d : ℕ, ∃ t < L, RelativeChainTop ρ d t`.
   - `relRich_iff`: `RelRich ρ L ↔ chainCut ρ ≤ L` (all `0 < ρ`).
   - `relRich_one_iff_rich`: `RelRich 1 L ↔ Rich R L` (all `L : O`).
   - `relInternal_test_of_le_mul_omega`: for every `AddIndec ρ` and `L ≤ chainCut ρ * ω`,
     `chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L`.
   - `relInternal_test_one`: for every `L : O`, `coreBound = L ↔ RelRich 1 L ∧ RelStops 1 L`.
   - `relInternal_test_global_of_chainCut_rel1_all`: exact reduction of the unrestricted all-base
     internal test to `∀ y ≥ chainCut ρ, rel1 ρ (chainCut ρ) y`.
   - `relRich_infOp_iff` & `chainCut_eq_infOp_internal_test_of_le_mul_omega`: relative `C = W`
     (`chainCut τ = infOp τ`) internal test for every Wilken base `τ ∈ E₁`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightRelInternalTest

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall
  (O A rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl proper_rel1_dvd)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2
  (AddIndec IsRhoClosed IsRhoEmb IsRhoCovering fOp lemma_2_2_3_f0 lemma_2_2_4_union)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 Wall)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainLast nativeChain_le_last relRoot relRoot_le rel2_refl RelativeChainTop
   relative_first_between relative_first_trans relative_first_limit
   relative_fOp_shift_grid relative_fOp_below_grid relative_grid_tail_closed_iff
   relative_split_tail_closed relative_grid_restart)
open LogicUnity.CrossRepo.DotWilkenHeightPure (carlson_pure)
open LogicUnity.CrossRepo.RelativeMinShift
  (rel2_eq_of_min1 no_rel1_across_min1 no_rel2_across_min1 min1_shift)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (relKappa)
open LogicUnity.CrossRepo.RelativeEdgeStops (addIndec_one)
open LogicUnity.CrossRepo.DotLinkSixRelativeWall (least_relative_chain_is_witnessed_wall)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains
  (firstTop firstTop_spec firstRoot firstTop_one_eq_native)
open LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
  (indexCut chainCut top_lt_cut chainCut_minimum base_one_cuts chainCut_is_least_all_lengths)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops)
open LogicUnity.CrossRepo.HeightRelStopsThirdEps (min1_of_relStops)
open LogicUnity.CrossRepo.HeightRelStopsChainCut
  (relStops_chainCut relStops_le_chainCut_iff relLh_firstRoot_eq_firstTop
   firstRoot_lt_firstTop_and_not_relStops_firstTop firstRoot_stops_spec iSup_firstRoot_eq_chainCut
   relStops_one_iff_stops_of_le_coreBound chainCut_le_infOp_iff_forall_firstTop_lt)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff)

/-! ### Section 1: All-Base Absorption, Additive Principality, and Divisibility at `chainCut ρ` -/

section AllBaseAbsorption

/-- **All-base absorption law:** for every `AddIndec ρ` and every chain length `k : ℕ`,
`firstRoot ρ k + firstTop ρ k = firstTop ρ k`. -/
theorem firstRoot_add_firstTop_eq {ρ : O} (p : AddIndec ρ) (k : ℕ) :
    firstRoot ρ k + firstTop ρ k = firstTop ρ k := by
  let r := firstRoot ρ k
  let t := firstTop ρ k
  have hspec := firstTop_spec p.pos k
  have hwall := least_relative_chain_is_witnessed_wall p.pos hspec
  have hr_lt_t : r < t := (firstRoot_lt_firstTop_and_not_relStops_firstTop p k).1
  have hr_min : Min1 (rel1 ρ) r := (firstRoot_stops_spec p k).2.1
  have hr1_t : rel1 ρ r t := hwall.1.1
  have hr_dvd : ρ ∣ r := proper_rel1_dvd p.pos hr_lt_t hr1_t
  obtain ⟨f, hS, hE, hlast⟩ := hspec.1
  have h0_lt_last : (0 : Fin (k + 2)) < nativeChainLast (n := k) := by
    change 0 < k + 1
    exact Nat.succ_pos k
  have hf0_lt_t : f 0 < t := by
    change f 0 < firstTop ρ k
    rw [← hlast]; exact hS h0_lt_last
  have hf0_rel2_t : rel2 ρ (f 0) t := by
    change rel2 ρ (f 0) (firstTop ρ k)
    rw [← hlast]; exact hE 0 (nativeChainLast (n := k)) (nativeChain_le_last 0)
  have hr_le_f0 : r ≤ f 0 := relRoot_le (rel2_le_rel1 hf0_rel2_t)
  have hr_lt_f0 : r < f 0 := by
    refine lt_of_le_of_ne hr_le_f0 ?_
    intro heq
    have hrt : rel2 ρ r t := heq ▸ hf0_rel2_t
    exact hr_lt_t.ne (rel2_eq_of_min1 p.pos hr_min hrt)
  let g : Fin (k + 2) → O := fun i => f i - r
  have hg_add : ∀ i, r + g i = f i := fun i =>
    Ordinal.add_sub_cancel_of_le (hr_lt_f0.le.trans (hS.monotone (Fin.zero_le i)))
  have hg_pos : ∀ i, 0 < g i := fun i =>
    (add_lt_add_iff_left r).1 (by
      rw [add_zero, hg_add i]
      exact hr_lt_f0.trans_le (hS.monotone (Fin.zero_le i)))
  have hg_strict : StrictMono g := fun i j hij =>
    (add_lt_add_iff_left r).1 (by rw [hg_add i, hg_add j]; exact hS hij)
  have hg_rel2 : ∀ i j, i ≤ j → rel2 ρ (g i) (g j) := fun i j hij => by
    have hshift := (min1_shift p.pos hr_dvd hr_min (g j) (g i) (hg_pos i)).2
    rw [hg_add i, hg_add j] at hshift
    exact hshift.1 (hE i j hij)
  have hTop : RelativeChainTop ρ k (t - r) :=
    ⟨g, hg_strict, hg_rel2, by simp [g, hlast, t]⟩
  have ht_le_sub : t ≤ t - r := hspec.2 hTop
  have hsub_eq : t - r = t := le_antisymm (Ordinal.sub_le_self t r) ht_le_sub
  calc
    r + t = r + (t - r) := by rw [hsub_eq]
    _ = t := Ordinal.add_sub_cancel_of_le hr_lt_t.le

/-- `chainCut ρ` is additively principal for every `AddIndec ρ`. -/
theorem chainCut_isPrincipal_add {ρ : O} (p : AddIndec ρ) :
    IsPrincipal (· + ·) (chainCut ρ) := by
  intro a b ha hb
  rw [← iSup_firstRoot_eq_chainCut p] at ha
  obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.1 ha
  obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.1 hb
  let k := max k₁ k₂
  have ha' : a < firstRoot ρ k :=
    hk₁.trans_le ((HeightRelStopsChainCut.firstRoot_strictMono p).monotone (le_max_left k₁ k₂))
  have hb' : b < firstTop ρ k :=
    hk₂.trans_le ((DotLinkSixRelativeChainCut.top_strictMono p.pos).monotone (le_max_right k₁ k₂))
  have h1 : a + b ≤ firstRoot ρ k + b := add_le_add ha'.le le_rfl
  have h2 : firstRoot ρ k + b < firstRoot ρ k + firstTop ρ k :=
    (add_lt_add_iff_left (firstRoot ρ k)).2 hb'
  rw [firstRoot_add_firstTop_eq p k] at h2
  exact (h1.trans_lt h2).trans (top_lt_cut p.pos k)

/-- `chainCut ρ` is positive for every `AddIndec ρ`. -/
theorem chainCut_pos {ρ : O} (p : AddIndec ρ) : (0 : O) < chainCut ρ :=
  (zero_le (a := firstTop ρ 0)).trans_lt (top_lt_cut p.pos 0)

/-- `ρ ∣ chainCut ρ` for every `AddIndec ρ`. -/
theorem chainCut_dvd {ρ : O} (p : AddIndec ρ) : ρ ∣ chainCut ρ := by
  have hdvd : ∀ k : ℕ, ρ ∣ firstRoot ρ k := fun k => by
    have hwall := least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos k)
    exact proper_rel1_dvd p.pos (firstRoot_lt_firstTop_and_not_relStops_firstTop p k).1 hwall.1.1
  choose q hq using hdvd
  refine ⟨⨆ k : ℕ, q k, ?_⟩
  rw [← iSup_firstRoot_eq_chainCut p]
  have hmul : ρ * (⨆ k : ℕ, q k) = ⨆ k : ℕ, ρ * q k :=
    (Ordinal.isNormal_mul_right p.pos).map_iSup Ordinal.bddAbove_of_small
  rw [show (⨆ k : ℕ, firstRoot ρ k) = ⨆ k : ℕ, ρ * q k from iSup_congr hq]
  exact hmul.symm

end AllBaseAbsorption

/-! ### Section 2: Unconditional All-Base Beyond-`chainCut ρ` Reach Through `chainCut ρ · ω` -/

section BeyondChainCutAllBase

/-- **Unconditional all-base reach past `chainCut ρ`:** for every `AddIndec ρ`,
`rel1 ρ (chainCut ρ) (chainCut ρ + chainCut ρ)`. -/
theorem chainCut_rel1_add_self {ρ : O} (p : AddIndec ρ) :
    rel1 ρ (chainCut ρ) (chainCut ρ + chainCut ρ) := by
  let c := chainCut ρ
  have hc_dvd : ρ ∣ c := chainCut_dvd p
  have hc_min : Min1 (rel1 ρ) c := chainCut_minimum p
  refine rel1_spec.2 ⟨le_self_add, ?_⟩
  intro X Y hX hY hcl
  have hX_bound : ∃ k₁ : ℕ, ∀ x ∈ X, x < firstRoot ρ k₁ := by
    by_cases hne : X.Nonempty
    · let m := X.max' hne
      have hm : m < c := hX m (Finset.max'_mem X hne)
      rw [show c = ⨆ d : ℕ, firstRoot ρ d from (iSup_firstRoot_eq_chainCut p).symm] at hm
      obtain ⟨k₁, hk₁⟩ := Ordinal.lt_iSup_iff.1 hm
      exact ⟨k₁, fun x hx => (Finset.le_max' X x hx).trans_lt hk₁⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  have hY_bound : ∃ k₂ : ℕ, ∀ y ∈ Y, y - c < firstTop ρ k₂ := by
    by_cases hne : Y.Nonempty
    · let m := Y.max' hne
      have hm : m < c + c := (hY m (Finset.max'_mem Y hne)).2
      have hm_le : c ≤ m := (hY m (Finset.max'_mem Y hne)).1
      have hsub : m - c < c := by
        apply (add_lt_add_iff_left c).1
        rwa [Ordinal.add_sub_cancel_of_le hm_le]
      obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.1 hsub
      refine ⟨k₂, fun y hy => ?_⟩
      have hyle : y - c ≤ m - c := by
        apply (add_le_add_iff_left c).1
        rw [Ordinal.add_sub_cancel_of_le (hY y hy).1, Ordinal.add_sub_cancel_of_le hm_le]
        exact Finset.le_max' Y y hy
      exact hyle.trans_lt hk₂
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hne⟩
  obtain ⟨k₁, hk₁⟩ := hX_bound
  obtain ⟨k₂, hk₂⟩ := hY_bound
  let k := max k₁ k₂
  let r := firstRoot ρ k
  let t := firstTop ρ k
  have hX_r : ∀ x ∈ X, x < r := fun x hx =>
    (hk₁ x hx).trans_le ((HeightRelStopsChainCut.firstRoot_strictMono p).monotone (le_max_left k₁ k₂))
  have hY_t : ∀ y ∈ Y, y - c < t := fun y hy =>
    (hk₂ y hy).trans_le ((DotLinkSixRelativeChainCut.top_strictMono p.pos).monotone (le_max_right k₁ k₂))
  have hr_lt_t : r < t := (firstRoot_lt_firstTop_and_not_relStops_firstTop p k).1
  have hr_min : Min1 (rel1 ρ) r := (firstRoot_stops_spec p k).2.1
  have hwall := least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos k)
  have hr1_t : rel1 ρ r t := hwall.1.1
  have hr_dvd : ρ ∣ r := proper_rel1_dvd p.pos hr_lt_t hr1_t
  have hrt_add : r + t = t := firstRoot_add_firstTop_eq p k
  let g : O → O := fun z => if z < c then z else r + (z - c)
  have hgX : ∀ x ∈ X, g x = x := fun x hx => if_pos (hX x hx)
  have hgY : ∀ y ∈ Y, g y = r + (y - c) := fun y hy => if_neg (hY y hy).1.not_gt
  have hY_lt_t : ∀ y ∈ Y, g y < t := fun y hy => by
    rw [hgY y hy, ← hrt_add]
    exact (add_lt_add_iff_left r).2 (hY_t y hy)
  have hY_lt_c : ∀ y ∈ Y, g y < c := fun y hy =>
    (hY_lt_t y hy).trans (top_lt_cut p.pos k)
  have hsep : ∀ x ∈ X, ∀ y ∈ Y, x < g y := fun x hx y hy => by
    rw [hgY y hy]
    exact (hX_r x hx).trans_le le_self_add
  have hcov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(X ∪ Y) : Set O) g := by
    refine ⟨hcl, ⟨?_, ?_⟩, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hgX u huX, hgX v hvX]; exact huv
      · rw [hgX u huX]; exact hsep u huX v hvY
      · exact absurd ((hY u huY).1.trans_lt (huv.trans (hX v hvX))) (lt_irrefl c)
      · rw [hgY u huY, hgY v hvY]
        apply (add_lt_add_iff_left r).2
        apply (add_lt_add_iff_left c).1
        rwa [Ordinal.add_sub_cancel_of_le (hY u huY).1, Ordinal.add_sub_cancel_of_le (hY v hvY).1]
    · intro u hu v hv i hi
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hgX u huX, hgX v hvX]
      · rw [hgX u huX, hgY v hvY]
        have h1 : fOp ρ i u < c := relative_fOp_below_grid p.pos hc_dvd hi (hX u huX)
        have h2 : fOp ρ i u < r := relative_fOp_below_grid p.pos hr_dvd hi (hX_r u huX)
        exact iff_of_false (h1.trans_le (hY v hvY).1).ne (h2.trans_le le_self_add).ne
      · rw [hgY u huY, hgX v hvX]
        have h1 : c ≤ fOp ρ i u := by
          rw [← Ordinal.add_sub_cancel_of_le (hY u huY).1, relative_fOp_shift_grid p.pos hc_dvd]
          exact le_self_add
        have h2 : r ≤ fOp ρ i (r + (u - c)) := by
          rw [relative_fOp_shift_grid p.pos hr_dvd]
          exact le_self_add
        exact iff_of_false ((hX v hvX).trans_le h1).ne.symm ((hX_r v hvX).trans_le h2).ne.symm
      · rw [hgY u huY, hgY v hvY]
        have huE : c + (u - c) = u := Ordinal.add_sub_cancel_of_le (hY u huY).1
        have hvE : c + (v - c) = v := Ordinal.add_sub_cancel_of_le (hY v hvY).1
        have hL : fOp ρ i u = c + fOp ρ i (u - c) := by
          conv_lhs => rw [← huE]
          exact relative_fOp_shift_grid p.pos hc_dvd i (u - c)
        rw [hL, relative_fOp_shift_grid p.pos hr_dvd]
        conv_lhs => rw [← hvE]
        rw [add_right_inj, add_right_inj]
    · intro u hu v hv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hgX u huX, hgX v hvX]; exact ⟨id, id⟩
      · exact ⟨fun h => (no_rel1_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim,
               fun h => (no_rel2_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim⟩
      · exact ⟨fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel1_le h))).elim,
               fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel2_le h))).elim⟩
      · rw [hgY u huY, hgY v hvY]
        have huE : c + (u - c) = u := Ordinal.add_sub_cancel_of_le (hY u huY).1
        have hvE : c + (v - c) = v := Ordinal.add_sub_cancel_of_le (hY v hvY).1
        rcases eq_zero_or_pos (u - c) with hu0 | hu_pos
        · constructor
          · intro _
            rw [hu0, add_zero]
            exact relative_first_between le_self_add (by rw [← hgY v hvY]; exact (hY_lt_t v hvY).le) hr1_t
          · intro h2
            have hu_eq_c : u = c := by rw [← huE, hu0, add_zero]
            subst hu_eq_c
            have hv_eq_c : c = v := rel2_eq_of_min1 p.pos hc_min h2
            subst hv_eq_c
            exact rel2_refl ρ _
        · have hsc := min1_shift p.pos hc_dvd hc_min (v - c) (u - c) hu_pos
          have hsr := min1_shift p.pos hr_dvd hr_min (v - c) (u - c) hu_pos
          rw [huE, hvE] at hsc
          exact ⟨fun h1 => hsr.1.2 (hsc.1.1 h1), fun h2 => hsr.2.2 (hsc.2.1 h2)⟩
  exact ⟨g, ⟨hcov, hgX⟩, hsep, hY_lt_c, fun _ _ => trivial⟩

private theorem chainCut_mul_succ_eq (ρ : O) (n : ℕ) :
    chainCut ρ * ((n + 1 : ℕ) : O) = chainCut ρ + chainCut ρ * (n : O) := by
  have hcomm : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by
    norm_cast; omega
  rw [← hcomm, mul_add, mul_one]

/-- Step law: for every `AddIndec ρ` and every `n : ℕ`,
`rel1 ρ (chainCut ρ * (n + 1)) (chainCut ρ * (n + 2))`. -/
theorem chainCut_mul_nat_step {ρ : O} (p : AddIndec ρ) :
    ∀ n : ℕ, rel1 ρ (chainCut ρ * ((n + 1 : ℕ) : O)) (chainCut ρ * ((n + 2 : ℕ) : O))
  | 0 => by
    have h1 : chainCut ρ * ((1 : ℕ) : O) = chainCut ρ := by simp
    have h2 : chainCut ρ * ((2 : ℕ) : O) = chainCut ρ + chainCut ρ := by
      rw [chainCut_mul_succ_eq ρ 1]; simp
    rw [h1, h2]
    exact chainCut_rel1_add_self p
  | n + 1 => by
    rw [chainCut_mul_succ_eq ρ (n + 1), chainCut_mul_succ_eq ρ (n + 2)]
    have hpos : (0 : O) < chainCut ρ * ((n + 1 : ℕ) : O) :=
      mul_pos (chainCut_pos p) (by exact_mod_cast Nat.succ_pos n)
    exact (min1_shift p.pos (chainCut_dvd p) (chainCut_minimum p)
      (chainCut ρ * ((n + 2 : ℕ) : O)) (chainCut ρ * ((n + 1 : ℕ) : O)) hpos).1.2
      (chainCut_mul_nat_step p n)

/-- For every `AddIndec ρ` and every `n : ℕ` with `1 ≤ n`,
`rel1 ρ (chainCut ρ) (chainCut ρ * (n : O))`. -/
theorem chainCut_rel1_mul_nat {ρ : O} (p : AddIndec ρ) :
    ∀ {n : ℕ}, 1 ≤ n → rel1 ρ (chainCut ρ) (chainCut ρ * (n : O))
  | 0, h => absurd h (by decide)
  | 1, _ => by simpa using rel1_refl ρ (chainCut ρ)
  | n + 2, _ =>
    relative_first_trans p.pos
      (chainCut_rel1_mul_nat p (Nat.succ_le_succ (Nat.zero_le n)))
      (chainCut_mul_nat_step p n)

/-- For every `AddIndec ρ` and `1 ≤ m ≤ n`,
`rel1 ρ (chainCut ρ * m) (chainCut ρ * n)`. -/
theorem chainCut_mul_nat_rel1_mul_nat {ρ : O} (p : AddIndec ρ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    rel1 ρ (chainCut ρ * (m : O)) (chainCut ρ * (n : O)) := by
  induction n with
  | zero => exact absurd (hm.trans hmn) (by decide)
  | succ k ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · exact rel1_refl ρ _
    · have hmk : m ≤ k := Nat.lt_succ_iff.1 hlt
      have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos 0) (hm.trans hmk)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      exact relative_first_trans p.pos (ih hmk) (chainCut_mul_nat_step p j)

/-- **Unconditional all-base reach to `chainCut ρ * ω`:** for every `AddIndec ρ`,
`rel1 ρ (chainCut ρ) (chainCut ρ * ω)`. -/
theorem chainCut_rel1_mul_omega {ρ : O} (p : AddIndec ρ) :
    rel1 ρ (chainCut ρ) (chainCut ρ * ω) := by
  have hlim : IsSuccLimit (chainCut ρ * ω) :=
    Ordinal.isSuccLimit_mul_left (relStops_chainCut p).1 Ordinal.omega0_pos
  have hlt : chainCut ρ < chainCut ρ * ω := by
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ (chainCut_pos p)).2 Ordinal.one_lt_omega0
  refine relative_first_limit hlim hlt ?_
  intro y hy1 hy2
  have hmul : chainCut ρ * ω = ⨆ n : ℕ, chainCut ρ * (n : O) := by simp
  rw [hmul, Ordinal.lt_iSup_iff] at hy2
  obtain ⟨n, hn⟩ := hy2
  have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hle : y ≤ chainCut ρ * ((n + 1 : ℕ) : O) :=
    hn.le.trans (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) (chainCut ρ))
  exact relative_first_between hy1 hle (chainCut_rel1_mul_nat p hn1)

/-- For every `AddIndec ρ` and every `n ≥ 1`,
`rel1 ρ (chainCut ρ * (n : O)) (chainCut ρ * ω)`. -/
theorem chainCut_mul_nat_rel1_mul_omega {ρ : O} (p : AddIndec ρ) {n : ℕ} (hn : 1 ≤ n) :
    rel1 ρ (chainCut ρ * (n : O)) (chainCut ρ * ω) := by
  have hlim : IsSuccLimit (chainCut ρ * ω) :=
    Ordinal.isSuccLimit_mul_left (relStops_chainCut p).1 Ordinal.omega0_pos
  have hlt : chainCut ρ * (n : O) < chainCut ρ * ω :=
    (mul_lt_mul_iff_right₀ (chainCut_pos p)).2 (Ordinal.natCast_lt_omega0 n)
  refine relative_first_limit hlim hlt ?_
  intro y hy1 hy2
  have hmul : chainCut ρ * ω = ⨆ k : ℕ, chainCut ρ * (k : O) := by simp
  rw [hmul, Ordinal.lt_iSup_iff] at hy2
  obtain ⟨k, hk⟩ := hy2
  let m := max n k
  have hle : y ≤ chainCut ρ * (m : O) :=
    hk.le.trans (mul_le_mul_right (by exact_mod_cast le_max_right n k) (chainCut ρ))
  exact relative_first_between hy1 hle (chainCut_mul_nat_rel1_mul_nat p hn (le_max_left n k))

/-- **No `Min1 (rel1 ρ)` in `(chainCut ρ, chainCut ρ * ω]` (unconditional, all `AddIndec ρ`).** -/
theorem not_min1_in_chainCut_mul_omega {ρ L : O} (p : AddIndec ρ)
    (hlo : chainCut ρ < L) (hhi : L ≤ chainCut ρ * ω) :
    ¬ Min1 (rel1 ρ) L := fun hmin =>
  hmin (chainCut ρ) hlo (relative_first_between hlo.le hhi (chainCut_rel1_mul_omega p))

/-- **No `RelStops ρ` in `(chainCut ρ, chainCut ρ * ω]` (unconditional, all `AddIndec ρ`).** -/
theorem not_relStops_in_chainCut_mul_omega {ρ L : O} (p : AddIndec ρ)
    (hlo : chainCut ρ < L) (hhi : L ≤ chainCut ρ * ω) :
    ¬ RelStops ρ L := fun hS =>
  not_min1_in_chainCut_mul_omega p hlo hhi (min1_of_relStops hS)

/-- **No `Wall (rel1 ρ)` in `[chainCut ρ, chainCut ρ * ω)` (unconditional, all `AddIndec ρ`).** -/
theorem not_wall_in_chainCut_mul_omega {ρ H : O} (p : AddIndec ρ)
    (hlo : chainCut ρ ≤ H) (hhi : H < chainCut ρ * ω) :
    ¬ Wall (rel1 ρ) H := fun hW =>
  hW (chainCut ρ) hlo (chainCut ρ * ω) hhi (chainCut_rel1_mul_omega p)

/-- **No proper `rel2 ρ`-successor from `chainCut ρ` (unconditional, all `AddIndec ρ`).** -/
theorem not_rel2_from_chainCut {ρ y : O} (p : AddIndec ρ) (hy : chainCut ρ < y) :
    ¬ rel2 ρ (chainCut ρ) y := fun h2 =>
  hy.ne (rel2_eq_of_min1 p.pos (chainCut_minimum p) h2)

/-- **No proper `rel2 ρ`-successor from `chainCut ρ * n` (`n ≥ 1`, all `AddIndec ρ`).** -/
theorem not_rel2_from_chainCut_mul_nat {ρ : O} (p : AddIndec ρ) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {y : O}, chainCut ρ * (n : O) < y → ¬ rel2 ρ (chainCut ρ * (n : O)) y
  | 0, h, _, _ => absurd h (by decide)
  | 1, _, y, hy => by
    rw [Nat.cast_one, mul_one] at hy ⊢
    exact not_rel2_from_chainCut p hy
  | n + 2, _, y, hy => by
    intro h2
    have hle : chainCut ρ ≤ y :=
      (le_mul_of_one_le_right zero_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))).trans hy.le
    let b := y - chainCut ρ
    have hb_eq : chainCut ρ + b = y := Ordinal.add_sub_cancel_of_le hle
    have hmul : chainCut ρ * ((n + 2 : ℕ) : O) = chainCut ρ + chainCut ρ * ((n + 1 : ℕ) : O) :=
      chainCut_mul_succ_eq ρ (n + 1)
    have hlt : chainCut ρ * ((n + 1 : ℕ) : O) < b := by
      apply (add_lt_add_iff_left (chainCut ρ)).1
      rwa [← hmul, hb_eq]
    have hpos : (0 : O) < chainCut ρ * ((n + 1 : ℕ) : O) :=
      mul_pos (chainCut_pos p) (by exact_mod_cast Nat.succ_pos n)
    rw [hmul, ← hb_eq] at h2
    have h2' := (min1_shift p.pos (chainCut_dvd p) (chainCut_minimum p) b
      (chainCut ρ * ((n + 1 : ℕ) : O)) hpos).2.1 h2
    exact not_rel2_from_chainCut_mul_nat p (Nat.succ_le_succ (Nat.zero_le n)) hlt h2'

end BeyondChainCutAllBase

/-! ### Section 3: Unconditional Global Base-1 `rel1 1 coreBound y` and Global `RelStops 1 ↔ Stops R` -/

section BaseOneGlobal

/-- Every finite set of ordinals has an exact `(≤, rel1 1, rel2 1)`-isomorphic copy strictly
below `coreBound` (unconditional, via `carlson_pure` and `exists_minimal_copy_in_core`). -/
theorem finset_copy_in_core_rel1 (F : Finset O) :
    ∃ g : O → O, (∀ x ∈ F, g x < coreBound) ∧
      (∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y) ∧
      (∀ x ∈ F, ∀ y ∈ F, rel1 1 (g x) (g y) ↔ rel1 1 x y) ∧
      (∀ x ∈ F, ∀ y ∈ F, rel2 1 (g x) (g y) ↔ rel2 1 x y) := by
  let m := F.card
  let e : Fin m ≃o F := F.orderIsoOfFin rfl
  let U : Finset ℚ := Finset.univ.image (fun i : Fin m => (i.val : ℚ))
  let toOrd : ℚ → O := fun q =>
    if hq : ∃ i : Fin m, (i.val : ℚ) = q then (e (Classical.choose hq)).1 else 0
  have toOrd_eq : ∀ i : Fin m, toOrd (i.val : ℚ) = (e i).1 := fun i => by
    have hq : ∃ j : Fin m, (j.val : ℚ) = (i.val : ℚ) := ⟨i, rfl⟩
    simp only [toOrd, dif_pos hq]
    have hval : (Classical.choose hq).val = i.val := by
      exact_mod_cast Classical.choose_spec hq
    exact congrArg Subtype.val (congrArg e (Fin.ext hval))
  have toOrd_lt : ∀ x ∈ U, ∀ y ∈ U, (toOrd x < toOrd y ↔ x < y) := by
    intro x hx y hy
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨j, -, rfl⟩
    rw [toOrd_eq i, toOrd_eq j]
    constructor
    · intro hlt
      have hij : i < j := e.lt_iff_lt.1 (Subtype.mk_lt_mk.2 hlt)
      exact_mod_cast hij
    · intro hlt
      have hij : i < j := by exact_mod_cast hlt
      exact Subtype.mk_lt_mk.1 (e.lt_iff_lt.2 hij)
  have toOrd_le : ∀ x ∈ U, ∀ y ∈ U, (toOrd x ≤ toOrd y ↔ x ≤ y) := by
    intro x hx y hy
    rw [← not_lt, ← not_lt, toOrd_lt y hy x hx]
  have hPatOrd := Alexander313.Carlson.Str.ofOrdinals_isPattern F
  let P : Alexander313.Carlson.Str ℚ :=
    { U := U
      r₁ := fun x y => Alexander313.Carlson.R1 (toOrd x) (toOrd y)
      r₂ := fun x y => Alexander313.Carlson.R2 (toOrd x) (toOrd y) }
  have hmem : ∀ x ∈ U, toOrd x ∈ F := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, -, rfl⟩
    rw [toOrd_eq i]
    exact (e i).2
  have hP : P.IsPattern :=
    { le₁ := fun x hx y hy h1 => (toOrd_le x hx y hy).1 (hPatOrd.le₁ _ (hmem x hx) _ (hmem y hy) h1)
      sub₂ := fun x hx y hy h2 => hPatOrd.sub₂ _ (hmem x hx) _ (hmem y hy) h2
      refl₁ := fun x hx => hPatOrd.refl₁ _ (hmem x hx)
      refl₂ := fun x hx => hPatOrd.refl₂ _ (hmem x hx)
      trans₁ := fun x hx y hy z hz h1 h2 =>
        hPatOrd.trans₁ _ (hmem x hx) _ (hmem y hy) _ (hmem z hz) h1 h2
      trans₂ := fun x hx y hy z hz h1 h2 =>
        hPatOrd.trans₂ _ (hmem x hx) _ (hmem y hy) _ (hmem z hz) h1 h2
      convex₁ := fun x hx y hy z hz hxy hyz h1 =>
        hPatOrd.convex₁ _ (hmem x hx) _ (hmem y hy) _ (hmem z hz)
          ((toOrd_le x hx y hy).2 hxy) ((toOrd_le y hy z hz).2 hyz) h1
      respect₂ := fun x hx y hy z hz hxy hyz h2 h1 =>
        hPatOrd.respect₂ _ (hmem x hx) _ (hmem y hy) _ (hmem z hz)
          ((toOrd_le x hx y hy).2 hxy) ((toOrd_le y hy z hz).2 hyz) h2 h1 }
  obtain ⟨h, hiso, hlt, -⟩ := Alexander313.Carlson.exists_minimal_copy_in_core P hP
  let g : O → O := fun x =>
    if hx : x ∈ F then h ((e.symm ⟨x, hx⟩).val : ℚ) else 0
  have hidx_mem : ∀ x (hx : x ∈ F), ((e.symm ⟨x, hx⟩).val : ℚ) ∈ P.U := fun x hx =>
    Finset.mem_image.2 ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have htoOrd_self : ∀ x (hx : x ∈ F), toOrd ((e.symm ⟨x, hx⟩).val : ℚ) = x := fun x hx => by
    rw [toOrd_eq (e.symm ⟨x, hx⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [g, dif_pos hx]
    exact hlt _ (hidx_mem x hx)
  · intro x hx y hy hxy
    simp only [g, dif_pos hx, dif_pos hy]
    have hij : ((e.symm ⟨x, hx⟩).val : ℚ) < ((e.symm ⟨y, hy⟩).val : ℚ) := by
      have : e.symm ⟨x, hx⟩ < e.symm ⟨y, hy⟩ := e.symm.lt_iff_lt.2 (Subtype.mk_lt_mk.2 hxy)
      exact_mod_cast this
    exact hiso.2.1 _ (hidx_mem x hx) _ (hidx_mem y hy) hij
  · intro x hx y hy
    simp only [g, dif_pos hx, dif_pos hy, (carlson_pure _ _).1]
    have hrel := (hiso.2.2 _ (hidx_mem x hx) _ (hidx_mem y hy)).1
    simpa [Alexander313.Carlson.Str.ofOrdinals, P, htoOrd_self x hx, htoOrd_self y hy] using hrel.symm
  · intro x hx y hy
    simp only [g, dif_pos hx, dif_pos hy, (carlson_pure _ _).2]
    have hrel := (hiso.2.2 _ (hidx_mem x hx) _ (hidx_mem y hy)).2
    simpa [Alexander313.Carlson.Str.ofOrdinals, P, htoOrd_self x hx, htoOrd_self y hy] using hrel.symm

/-- **Unconditional base-1 global reach from `coreBound` (`υ₁ <₁ ∞` in Carlson's `rel1 1`):**
for every ordinal `y ≥ coreBound`, `rel1 1 coreBound y`. -/
theorem rel1_one_coreBound_all {y : O} (hy : coreBound ≤ y) :
    rel1 1 coreBound y := by
  have hc_eq : chainCut 1 = coreBound :=
    (base_one_cuts LogicUnity.CrossRepo.R3FirstBound.S2_presents addIndec_one).2
  have hc_min : Min1 (rel1 1) coreBound := hc_eq ▸ chainCut_minimum addIndec_one
  have hc_add : IsPrincipal (· + ·) coreBound := hc_eq ▸ chainCut_isPrincipal_add addIndec_one
  have hc_pos : (0 : O) < coreBound := hc_eq ▸ chainCut_pos addIndec_one
  refine rel1_spec.2 ⟨hy, ?_⟩
  intro X Y hX hY hcl
  have hX_bound : ∃ d : ℕ, ∀ x ∈ X, x < firstTop 1 d := by
    by_cases hne : X.Nonempty
    · let m := X.max' hne
      have hm : m < chainCut 1 := hc_eq.symm ▸ hX m (Finset.max'_mem X hne)
      obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 hm
      exact ⟨d, fun x hx => (Finset.le_max' X x hx).trans_lt hd⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨d, hd⟩ := hX_bound
  let H := firstTop 1 d
  have hH_lt : H < coreBound := hc_eq ▸ top_lt_cut zero_lt_one d
  have hH_wall : Wall (rel1 1) H := by
    have hwl := (least_relative_chain_is_witnessed_wall zero_lt_one (firstTop_spec zero_lt_one d)).1
    have hr_min : Min1 (rel1 1) (firstRoot 1 d) := (firstRoot_stops_spec addIndec_one d).2.1
    have hr_lt : firstRoot 1 d < H := (firstRoot_lt_firstTop_and_not_relStops_firstTop addIndec_one d).1
    intro u hu y hy hr
    rcases lt_or_ge u (firstRoot 1 d) with hlt | hge
    · exact no_rel1_across_min1 hr_min hlt (hr_lt.le.trans hy.le) hr
    · have hru : rel1 1 (firstRoot 1 d) u := relative_first_between hge hu hwl.1
      exact hy.not_ge (hwl.2 (relative_first_trans zero_lt_one hru hr))
  let F := insert (0 : O) Y
  obtain ⟨g, hg_lt, hg_mono, hg_r1, hg_r2⟩ := finset_copy_in_core_rel1 F
  have hg_pos : ∀ z ∈ Y, 0 < g z := fun z hz =>
    (zero_le (a := g 0)).trans_lt
      (hg_mono 0 (Finset.mem_insert_self 0 Y) z (Finset.mem_insert_of_mem hz)
        (hc_pos.trans_le (hY z hz).1))
  let f : O → O := fun z => if z < coreBound then z else H + g z
  have hfX : ∀ x ∈ X, f x = x := fun x hx => if_pos (hX x hx)
  have hfY : ∀ z ∈ Y, f z = H + g z := fun z hz => if_neg (hY z hz).1.not_gt
  have hsep : ∀ x ∈ X, ∀ z ∈ Y, x < f z := fun x hx z hz => by
    rw [hfY z hz]
    exact (hd x hx).trans (lt_add_of_pos_right H (hg_pos z hz))
  have hY_lt : ∀ z ∈ Y, f z < coreBound := fun z hz => by
    rw [hfY z hz]
    exact hc_add hH_lt (hg_lt z (Finset.mem_insert_of_mem hz))
  have hcov : IsRhoCovering 1 (rel1 1) (rel2 1) (↑(X ∪ Y) : Set O) f := by
    refine ⟨hcl, ⟨?_, ?_⟩, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hfX u huX, hfX v hvX]; exact huv
      · rw [hfX u huX]; exact hsep u huX v hvY
      · exact absurd ((hY u huY).1.trans_lt (huv.trans (hX v hvX))) (lt_irrefl coreBound)
      · rw [hfY u huY, hfY v hvY]
        exact (add_lt_add_iff_left H).2
          (hg_mono u (Finset.mem_insert_of_mem huY) v (Finset.mem_insert_of_mem hvY) huv)
    · intro u hu v hv i hi
      have hi0 : i = 0 := Order.lt_one_iff.1 hi
      subst hi0
      have hfOp1 : ∀ z : O, fOp 1 0 z = z := fun z => by
        rw [(RnCarlson2016Part1Sec2.fOp_zero_eq_self_iff_dvd zero_lt_one).2 (one_dvd z)]
      rw [hfOp1, hfOp1]
      constructor
      · intro heq; rw [heq]
      · intro heq
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exfalso
          have hf_lt : f u < f v := by
            rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
            · rw [hfX u huX, hfX v hvX]; exact hlt
            · rw [hfX u huX]; exact hsep u huX v hvY
            · exact absurd ((hY u huY).1.trans_lt (hlt.trans (hX v hvX))) (lt_irrefl coreBound)
            · rw [hfY u huY, hfY v hvY]
              exact (add_lt_add_iff_left H).2
                (hg_mono u (Finset.mem_insert_of_mem huY) v (Finset.mem_insert_of_mem hvY) hlt)
          exact hf_lt.ne heq
        · rfl
        · exfalso
          have hf_lt : f v < f u := by
            rcases Finset.mem_union.1 hv with hvX | hvY <;> rcases Finset.mem_union.1 hu with huX | huY
            · rw [hfX v hvX, hfX u huX]; exact hgt
            · rw [hfX v hvX]; exact hsep v hvX u huY
            · exact absurd ((hY v hvY).1.trans_lt (hgt.trans (hX u huX))) (lt_irrefl coreBound)
            · rw [hfY v hvY, hfY u huY]
              exact (add_lt_add_iff_left H).2
                (hg_mono v (Finset.mem_insert_of_mem hvY) u (Finset.mem_insert_of_mem huY) hgt)
          exact hf_lt.ne heq.symm
    · intro u hu v hv
      rcases Finset.mem_union.1 hu with huX | huY <;> rcases Finset.mem_union.1 hv with hvX | hvY
      · rw [hfX u huX, hfX v hvX]; exact ⟨id, id⟩
      · exact ⟨fun h => (no_rel1_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim,
               fun h => (no_rel2_across_min1 hc_min (hX u huX) (hY v hvY).1 h).elim⟩
      · exact ⟨fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel1_le h))).elim,
               fun h => ((hX v hvX).not_ge ((hY u huY).1.trans (rel2_le h))).elim⟩
      · rw [hfY u huY, hfY v hvY]
        have hres := relative_grid_restart zero_lt_one (one_dvd H) hH_wall (g u) (g v)
        have h1 := hg_r1 u (Finset.mem_insert_of_mem huY) v (Finset.mem_insert_of_mem hvY)
        have h2 := hg_r2 u (Finset.mem_insert_of_mem huY) v (Finset.mem_insert_of_mem hvY)
        exact ⟨fun h => hres.1.2 (h1.2 h), fun h => hres.2.2 (h2.2 h)⟩
  exact ⟨f, ⟨hcov, hfX⟩, hsep, hY_lt, fun _ _ => trivial⟩

/-- **Unconditional global upper bound for `RelStops 1`:**
every ordinal `L` satisfying `RelStops 1 L` satisfies `L ≤ coreBound`. -/
theorem relStops_one_upper (L : O) (hS : RelStops 1 L) : L ≤ coreBound := by
  by_contra! hlt
  obtain ⟨y, hcy, _, hnr⟩ := hS coreBound hlt
  exact hnr (rel1_one_coreBound_all hcy.le)

/-- **Unconditional global base-1 equivalence `RelStops 1 ↔ Stops R`:**
for **every** ordinal `L : O` (removing the `L ≤ coreBound` hypothesis of
`HeightRelStopsChainCut.relStops_one_iff_stops_of_le_coreBound`),
`RelStops 1 L ↔ Stops R L`. -/
theorem relStops_one_iff_stops_global {R : Rows} (hR : presents (· ≤ 2) false R) (L : O) :
    RelStops 1 L ↔ Stops R L := by
  constructor
  · intro hS
    exact (relStops_one_iff_stops_of_le_coreBound hR (relStops_one_upper L hS)).1 hS
  · intro hS
    exact (relStops_one_iff_stops_of_le_coreBound hR (RoadmapHeight.stops_upper hR L hS)).2 hS

/-- **Exact global classification of `RelStops 1 L` across all of `Ord`:**
for every `L : O`, `RelStops 1 L` holds iff `L = 0`, `L = coreBound`, or `L = relKappa 1 ξ`
for a unique limit ordinal `ξ < A`. -/
theorem relStops_one_iff_global (L : O) :
    RelStops 1 L ↔
      L = 0 ∨ L = coreBound ∨
        ∃! ξ : O, ξ < A ∧ IsSuccLimit ξ ∧ relKappa 1 ξ = L := by
  have hcuts := base_one_cuts LogicUnity.CrossRepo.R3FirstBound.S2_presents addIndec_one
  constructor
  · intro hS
    have hle : L ≤ chainCut 1 := hcuts.2.symm ▸ relStops_one_upper L hS
    have h := (relStops_le_chainCut_iff addIndec_one hle).1 hS
    simpa [hcuts.1, hcuts.2] using h
  · rintro (rfl | rfl | ⟨ξ, ⟨hξA, hξlim, rfl⟩, huniq⟩)
    · exact (relStops_le_chainCut_iff addIndec_one zero_le).2 (.inl rfl)
    · rw [← hcuts.2]
      exact (relStops_chainCut addIndec_one).2.2
    · have hξcut : ξ < indexCut 1 addIndec_one := hcuts.1.symm ▸ hξA
      have hle : relKappa 1 ξ ≤ chainCut 1 := by
        have hK := DotLinkSixRelativeChainCut.kappa_indexCut_eq_chainCut addIndec_one
        rw [← hK.2]
        exact RelativeKappaWallRecurrence.relKappa_mono hK.1 hξcut.le
      refine (relStops_le_chainCut_iff addIndec_one hle).2 (.inr (.inr ?_))
      refine ⟨ξ, ⟨hξcut, hξlim, rfl⟩, ?_⟩
      rintro ξ' ⟨hξ'cut, hξ'lim, hK'⟩
      exact huniq ξ' ⟨hcuts.1 ▸ hξ'cut, hξ'lim, hK'⟩

end BaseOneGlobal

/-! ### Section 4: All-Base `RelRich ρ`, Relative Internal Test, and Wilken Base `τ ∈ E₁` Bridge -/

section RelativeInternalTest

/-- **All-base richness predicate:** `L` contains a `rel2 ρ`-chain top of every finite length `d`. -/
def RelRich (ρ L : O) : Prop :=
  ∀ d : ℕ, ∃ t < L, RelativeChainTop ρ d t

/-- **Exact characterization of `RelRich ρ` (all `0 < ρ`):**
`RelRich ρ L ↔ chainCut ρ ≤ L`. -/
theorem relRich_iff {ρ : O} (p : 0 < ρ) (L : O) :
    RelRich ρ L ↔ chainCut ρ ≤ L := by
  have hleast := chainCut_is_least_all_lengths p
  constructor
  · intro hR
    exact hleast.2 hR
  · intro hle d
    exact ⟨firstTop ρ d, (top_lt_cut p d).trans_le hle, (firstTop_spec p d).1⟩

/-- **Exact global base-1 equivalence `RelRich 1 ↔ Rich R`:**
for every `L : O`, `RelRich 1 L ↔ Rich R L`. -/
theorem relRich_one_iff_rich {R : Rows} (hR : presents (· ≤ 2) false R) (L : O) :
    RelRich 1 L ↔ Rich R L := by
  rw [relRich_iff zero_lt_one, (base_one_cuts hR addIndec_one).2, rich_iff hR]

/-- **Unconditional all-base relative internal test through `chainCut ρ * ω`:**
for every `AddIndec ρ` and every `L ≤ chainCut ρ * ω`,
`chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L`. -/
theorem relInternal_test_of_le_mul_omega {ρ L : O} (p : AddIndec ρ)
    (hL : L ≤ chainCut ρ * ω) :
    chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L := by
  constructor
  · rintro rfl
    exact ⟨(relRich_iff p.pos _).2 le_rfl, (relStops_chainCut p).2.2⟩
  · rintro ⟨hR, hS⟩
    have hge : chainCut ρ ≤ L := (relRich_iff p.pos L).1 hR
    rcases hge.eq_or_lt with heq | hlt
    · exact heq
    · exact (not_relStops_in_chainCut_mul_omega p hlt hL hS).elim

/-- **Unconditional global base-1 internal test (all `L : O`, no `presents` needed):**
`coreBound = L ↔ RelRich 1 L ∧ RelStops 1 L`. -/
theorem relInternal_test_one (L : O) :
    coreBound = L ↔ RelRich 1 L ∧ RelStops 1 L := by
  have hc_eq : chainCut 1 = coreBound :=
    (base_one_cuts LogicUnity.CrossRepo.R3FirstBound.S2_presents addIndec_one).2
  constructor
  · rintro rfl
    exact ⟨(relRich_iff zero_lt_one _).2 hc_eq.le, hc_eq ▸ (relStops_chainCut addIndec_one).2.2⟩
  · rintro ⟨hR, hS⟩
    exact le_antisymm (hc_eq ▸ (relRich_iff zero_lt_one L).1 hR) (relStops_one_upper L hS)

/-- **Exact conditional global reduction for arbitrary `AddIndec ρ`:**
if `chainCut ρ` reaches every `y ≥ chainCut ρ` in `rel1 ρ`, then `RelStops ρ L → L ≤ chainCut ρ`
and `chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L` hold globally for every `L : O`. -/
theorem relStops_upper_of_chainCut_rel1_all {ρ : O}
    (hall : ∀ y, chainCut ρ ≤ y → rel1 ρ (chainCut ρ) y) (L : O) (hS : RelStops ρ L) :
    L ≤ chainCut ρ := by
  by_contra! hlt
  obtain ⟨y, hcy, _, hnr⟩ := hS (chainCut ρ) hlt
  exact hnr (hall y hcy.le)

theorem relInternal_test_global_of_chainCut_rel1_all {ρ : O} (p : AddIndec ρ)
    (hall : ∀ y, chainCut ρ ≤ y → rel1 ρ (chainCut ρ) y) (L : O) :
    chainCut ρ = L ↔ RelRich ρ L ∧ RelStops ρ L := by
  constructor
  · rintro rfl
    exact ⟨(relRich_iff p.pos _).2 le_rfl, (relStops_chainCut p).2.2⟩
  · rintro ⟨hR, hS⟩
    exact le_antisymm ((relRich_iff p.pos L).1 hR)
      (relStops_upper_of_chainCut_rel1_all hall L hS)

/-- **Wilken base `τ ∈ E₁` richness characterization at `infOp τ`:**
`RelRich τ (infOp τ) ↔ chainCut τ ≤ infOp τ ↔ ∀ d : ℕ, firstTop τ d < infOp τ`. -/
theorem relRich_infOp_iff {τ : O} (p : AddIndec τ) :
    RelRich τ (infOp τ) ↔ chainCut τ ≤ infOp τ ∧ ∀ d : ℕ, firstTop τ d < infOp τ := by
  rw [relRich_iff p.pos]
  exact ⟨fun h => ⟨h, (chainCut_le_infOp_iff_forall_firstTop_lt p).1 h⟩, fun h => h.1⟩

/-- **Wilken base `τ ∈ E₁` relative `C = W` internal test on `[0, chainCut τ * ω]`:**
whenever `infOp τ ≤ chainCut τ * ω`, `chainCut τ = infOp τ ↔ RelRich τ (infOp τ) ∧ RelStops τ (infOp τ)`. -/
theorem chainCut_eq_infOp_internal_test_of_le_mul_omega {τ : O} (p : AddIndec τ)
    (hbound : infOp τ ≤ chainCut τ * ω) :
    chainCut τ = infOp τ ↔ RelRich τ (infOp τ) ∧ RelStops τ (infOp τ) :=
  relInternal_test_of_le_mul_omega p hbound

end RelativeInternalTest

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private abbrev NFNote := {x : ONote // x.NF}

private def nOne : NFNote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NFNote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NFNote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NFNote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nFive : NFNote := ⟨.oadd .zero 5 .zero, by decide⟩
private def nOmega : NFNote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaFour : NFNote := ⟨.oadd nFour.val 1 .zero, by decide⟩
private def nOmegaCubePlusOmega : NFNote := ⟨.oadd nThree.val 1 nOmega.val, by decide⟩
private def nOmegaPowOmegaFour : NFNote := ⟨.oadd nOmegaFour.val 1 .zero, by decide⟩
private def nOmegaPowOmegaCubePlusOmega : NFNote := ⟨.oadd nOmegaCubePlusOmega.val 1 .zero, by decide⟩

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω⁴)) = ω^(ω⁴) + ω⁴ + 4`. -/
theorem r1calc_omegaPow_omegaFour_endpoint :
    endpoint nOmegaPowOmegaFour.val =
      .oadd nOmegaFour.val 1 (.oadd nFour.val 1 nFour.val) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω⁴)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaFour_interval :
    intervalCheck nOmegaPowOmegaFour
      ⟨.oadd nOmegaFour.val 1 (.oadd nFour.val 1 nFour.val), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaFour
      ⟨.oadd nOmegaFour.val 1 (.oadd nFour.val 1 nFive.val), by decide⟩ = false := by
  decide

/-- Verified `< ε₀` endpoint: `endpoint (ω^(ω³ + ω)) = ω^(ω³ + ω) + ω³ + ω + 1`. -/
theorem r1calc_omegaPow_omegaCube_plus_omega_endpoint :
    endpoint nOmegaPowOmegaCubePlusOmega.val =
      .oadd nOmegaCubePlusOmega.val 1 (.oadd nThree.val 1 (.oadd nOne.val 1 nOne.val)) := by
  decide

/-- Verified `< ε₀` interval check at `ω^(ω³ + ω)` (true at endpoint, false one step past). -/
theorem r1calc_omegaPow_omegaCube_plus_omega_interval :
    intervalCheck nOmegaPowOmegaCubePlusOmega
      ⟨.oadd nOmegaCubePlusOmega.val 1 (.oadd nThree.val 1 (.oadd nOne.val 1 nOne.val)), by decide⟩ = true ∧
    intervalCheck nOmegaPowOmegaCubePlusOmega
      ⟨.oadd nOmegaCubePlusOmega.val 1 (.oadd nThree.val 1 (.oadd nOne.val 1 nTwo.val)), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms firstRoot_add_firstTop_eq
#print axioms chainCut_isPrincipal_add
#print axioms chainCut_pos
#print axioms chainCut_dvd
#print axioms chainCut_rel1_add_self
#print axioms chainCut_mul_nat_step
#print axioms chainCut_rel1_mul_nat
#print axioms chainCut_mul_nat_rel1_mul_nat
#print axioms chainCut_rel1_mul_omega
#print axioms chainCut_mul_nat_rel1_mul_omega
#print axioms not_min1_in_chainCut_mul_omega
#print axioms not_relStops_in_chainCut_mul_omega
#print axioms not_wall_in_chainCut_mul_omega
#print axioms not_rel2_from_chainCut
#print axioms not_rel2_from_chainCut_mul_nat
#print axioms finset_copy_in_core_rel1
#print axioms rel1_one_coreBound_all
#print axioms relStops_one_upper
#print axioms relStops_one_iff_stops_global
#print axioms relStops_one_iff_global
#print axioms relRich_iff
#print axioms relRich_one_iff_rich
#print axioms relInternal_test_of_le_mul_omega
#print axioms relInternal_test_one
#print axioms relStops_upper_of_chainCut_rel1_all
#print axioms relInternal_test_global_of_chainCut_rel1_all
#print axioms relRich_infOp_iff
#print axioms chainCut_eq_infOp_internal_test_of_le_mul_omega
#print axioms r1calc_omegaPow_omegaFour_endpoint
#print axioms r1calc_omegaPow_omegaFour_interval
#print axioms r1calc_omegaPow_omegaCube_plus_omega_endpoint
#print axioms r1calc_omegaPow_omegaCube_plus_omega_interval

end LogicUnity.CrossRepo.HeightRelInternalTest
