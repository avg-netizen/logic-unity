import LogicUnity.CrossRepo.RoadmapHeight
import LogicUnity.CrossRepo.HeightWitnessSplit
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.RnLimitAtoms
import R1Calculator

/-!
# HEIGHT: Exact `BoundedReach` & Hard-Wall Characterization of `coreBound`,
Strict `<₂`-Chain Hierarchy, Cofinality `ℵ₀`, and `upsilonSeg` / `infOp` Calibration

Advances active `ROADMAP.md` target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`),
strictly complementary to `HeightWitnessSplit` (A-R1451), `HeightUniformLevels`
(`2026-12-17 18:41`), and `HeightCoreThetaDichotomy` (`2026-12-17 18:47`):

1. **Exact `BoundedReach`, `IsLh`, and hard-wall characterization of `coreBound`
   (unconditional in pure `R₂`):**
   - `le_coreBound_iff_forall_boundedReach`: for *every* ordinal `L`,
     `L ≤ coreBound ↔ ∀ x < L, BoundedReach (R 1) x`.
   - `coreBound_eq_sInf_not_boundedReach`: `coreBound = sInf {x | ¬ BoundedReach (R 1) x}`.
   - `le_coreBound_iff_forall_exists_isLh` and `isLh_lt_coreBound`: `L ≤ coreBound` iff every
     `x < L` has a greatest `R 1`-reach endpoint `IsLh (R 1) x H` (which then lies `< coreBound`).
   - `coreBound_eq_iSup_hardWalls`: `coreBound = ⨆ H : {H // HardWall R H}, H.1`.
   - **Strict separation of `Stops` / `Min1` from `L ≤ coreBound` at a limit ordinal:**
     for `L := ε_ 0 * (ω + 1)`, we prove unconditionally `IsSuccLimit L`, `L < coreBound`,
     `∀ x < L, BoundedReach (R 1) x`, yet `¬ Min1 (R 1) L` and `¬ Stops R L`.

2. **Strict `<₂`-chain hierarchy `chainValue (d + 2)` and exact cofinality `ℵ₀`
   (unconditional in pure `R₂` and `Wilken2021`):**
   - `chainValue_le_top_of_chain`: `chainValue n` is the exact minimum top of an `n`-point
     `<₂`-chain (`n > 0`).
   - `chainValue_strictMono`: `d ↦ chainValue (d + 2)` is strictly increasing.
   - `chainValue_hardWall`, `chainValue_succ_min1`, `chainValue_succ_openWall`:
     every `chainValue (d + 2)` is a hard wall and `chainValue (d + 2) + 1` is `Min1` / `OpenWall`.
   - `coreBound_eq_iSup_chainValue_succ`: `coreBound = ⨆ d : ℕ, (chainValue (d + 2) + 1)`.
   - `cof_iSup_nat_of_strictMono`: any strict `ℕ`-supremum in `Ordinal.{0}` has cofinality `ℵ₀`.
   - `cof_coreBound_eq_aleph0`, `cof_oneInf_eq_aleph0`, `cof_thetaSup_eq_aleph0`:
     `coreBound.cof = ℵ₀`, `(oneInf stdΩ).cof = ℵ₀`, and `(thetaSup stdΩ n j).cof = ℵ₀` (`j < n`).

3. **Uniform-in-`d` `bigTheta` / `svoStep` / `upsilonSeg` / `infOp` calibration for `HEIGHT`:**
   - `coreBound_le_oneInf_iff_exists_bigTheta`:
     `coreBound ≤ oneInf stdΩ ↔ ∀ d : ℕ, ∃ n k : ℕ, chainValue (d + 2) < bigTheta stdΩ (n + 1) k 0`.
   - `theta_std_two_zero_opow_nat_lt_chainValue`: unconditionally for every `d : ℕ`,
     `theta stdΩ 2 0 (stdΩ 1 ^ (d + 1)) < chainValue (d + 2)`.
   - `oneInf_std_eq_upsilon_one`: `oneInf stdΩ = upsilon 1`.
   - `coreBound_lt_oneInf_iff_upsilonSeg_zero` and `oneInf_le_coreBound_iff_upsilonSeg_ne_zero`
     (unconditional).
   - `canonicalAnswer_two_isE1` and `canonicalAnswer_two_lt_oneInf_iff_infOp`:
     unconditionally `canonicalAnswer 2 < oneInf stdΩ ↔ infOp (canonicalAnswer 2) = oneInf stdΩ`.
   - `coreBound_lt_oneInf_iff_infOp_of_isE1`: conditional on `IsE1 coreBound` (which holds
     whenever `canonicalAnswer 2 = coreBound`),
     `coreBound < oneInf stdΩ ↔ infOp coreBound = oneInf stdΩ`.

4. **`R1Calculator` kernel checks (`by decide`) below `ε₀`:**
   `ω ^ ω` (endpoint `ω ^ ω + ω + 1`, `intervalCheck (ω ^ ω) (ω ^ ω + ω) = true`) and
   `ω ^ (ω + 2)` (`endpoint` and `intervalCheck`).
-/

namespace LogicUnity.CrossRepo.HeightChainReachUpsilon

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Cardinal (aleph0)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.HeightWitnessSplit (min1_of_openWall min1_succ_of_hardWall
  eps_omega_le_coreBound native_pair_below_eps_omega)
open LogicUnity.CrossRepo.HeightThetaSvo (theta_std_two_zero_opow_nat)
open LogicUnity.CrossRepo.RnKappaIndex (Laws Closed Wall Min1 IsLh BoundedReach
  exists_lh_iff_boundedReach laws closed canonical_hardWall canonical_lt_coreBound)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows2_rows1)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of coreBound_rowOne_all
  hardWall_lt_coreBound hardWall_add_one)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainCode chainCode_size chainCode_second
  chainCode_pattern chainValue chainCanon chainValue_spec)
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnRow1Exactness
open LogicUnity.CrossRepo.RnCarlsonRecurrence (canonicalAnswer_two_epsilon)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (svoStep_lt_chainValue)
open LogicUnity.CrossRepo.Wilken2021
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR0 : presents (· ≤ 2) false rows := RnWilken313.presents_rows

/-! ### 1. Exact `BoundedReach`, `IsLh`, and hard-wall characterization of `coreBound` -/

section BoundedReachCore

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

theorem boundedReach_of_lt_coreBound {x : O} (hx : x < coreBound) : BoundedReach (R 1) x :=
  ⟨coreBound, hx, coreBound_min1_of hR x hx⟩

theorem not_boundedReach_coreBound : ¬ BoundedReach (R 1) coreBound := by
  rintro ⟨c, hc, hnr⟩
  exact hnr (coreBound_rowOne_all hR hc.le)

/-- **Exact `BoundedReach` characterization of `L ≤ coreBound`** (for arbitrary ordinals `L`,
without any limit hypothesis). -/
theorem le_coreBound_iff_forall_boundedReach (L : O) :
    L ≤ coreBound ↔ ∀ x < L, BoundedReach (R 1) x := by
  constructor
  · intro hL x hx
    exact boundedReach_of_lt_coreBound hR (hx.trans_le hL)
  · intro hall
    by_contra hlt
    exact not_boundedReach_coreBound hR (hall coreBound (lt_of_not_ge hlt))

/-- `coreBound` is the least ordinal with unbounded row-1 reach. -/
theorem coreBound_eq_sInf_not_boundedReach :
    coreBound = sInf {x : O | ¬ BoundedReach (R 1) x} := by
  apply le_antisymm
  · refine le_csInf ⟨coreBound, not_boundedReach_coreBound hR⟩ fun x hx => ?_
    by_contra hlt
    exact hx (boundedReach_of_lt_coreBound hR (lt_of_not_ge hlt))
  · exact csInf_le' (not_boundedReach_coreBound hR)

/-- `L ≤ coreBound` iff every `x < L` has a greatest row-1 reach endpoint `lh₁(x)`. -/
theorem le_coreBound_iff_forall_exists_isLh (L : O) :
    L ≤ coreBound ↔ ∀ x < L, ∃ H, IsLh (R 1) x H := by
  rw [le_coreBound_iff_forall_boundedReach hR L]
  constructor
  · intro h x hx
    exact (exists_lh_iff_boundedReach hR).2 (h x hx)
  · intro h x hx
    exact (exists_lh_iff_boundedReach hR).1 (h x hx)

/-- Every `lh₁(x)` for `x < coreBound` lies strictly below `coreBound`. -/
theorem isLh_lt_coreBound {x H : O} (hx : x < coreBound) (hH : IsLh (R 1) x H) :
    H < coreBound := by
  by_contra hge
  exact coreBound_min1_of hR x hx (rows1_between hR hx.le (le_of_not_gt hge) hH.1)

/-- `coreBound` is the exact supremum of all hard walls in pure `R₂`. -/
theorem coreBound_eq_iSup_hardWalls :
    coreBound = ⨆ H : {H : O // HardWall R H}, H.1 := by
  haveI : Small.{0} {H : O // HardWall R H} :=
    small_of_injective (f := fun H : {H : O // HardWall R H} =>
      (⟨H.1, hardWall_lt_coreBound hR H.2⟩ : Set.Iio coreBound))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  apply le_antisymm
  · apply le_of_forall_lt
    intro x hx
    obtain ⟨w, hw, hxw⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hx
    rw [← RnKappaIndex.canonicalRange_two_eq] at hw
    have hHw : HardWall R w := canonical_hardWall hR ⟨w, hw⟩
    have hHsucc : HardWall R (w + 1) := hardWall_add_one hR hHw
    have hlt : x < w + 1 := hxw.trans_lt (lt_add_one w)
    exact hlt.trans_le (Ordinal.le_iSup (fun H : {H : O // HardWall R H} => H.1) ⟨w + 1, hHsucc⟩)
  · exact Ordinal.iSup_le fun H => (hardWall_lt_coreBound hR H.2).le

/-- **Strict separation of `Stops` / `Min1` from `L ≤ coreBound` at a limit ordinal:**
at `L := ε_ 0 * (ω + 1)`, we have `IsSuccLimit L`, `L < coreBound`, and
`∀ x < L, BoundedReach (R 1) x`, yet `¬ Min1 (R 1) L` and `¬ Stops R L`. -/
theorem separation_stops_lt_coreBound :
    let L : O := ε_ 0 * (ω + 1)
    IsSuccLimit L ∧ L < coreBound ∧ (∀ x < L, BoundedReach (R 1) x) ∧
      ¬ Min1 (R 1) L ∧ ¬ Stops R L := by
  intro L
  have heps_pos : (0 : O) < ε_ 0 := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have heps_lim : IsSuccLimit (ε_ 0) := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 heps_pos.ne'
  have hL_eq : L = ε_ 0 * ω + ε_ 0 := by
    dsimp [L]
    rw [mul_add, mul_one]
  have hL_lim : IsSuccLimit L := by
    rw [hL_eq]
    exact Ordinal.isSuccLimit_add _ heps_lim
  obtain ⟨_, hL_lt_epsw, hpair⟩ := native_pair_below_eps_omega hR 0
  have hL_lt_core : L < coreBound := hL_lt_epsw.trans_le (eps_omega_le_coreBound hR)
  have hr1 : R 1 (ε_ 0 * ω) L := rows2_rows1 hR hpair
  have hlt_start : ε_ 0 * ω < L := by
    rw [hL_eq]
    simp [heps_pos]
  have hnot_min1 : ¬ Min1 (R 1) L := fun hm => hm (ε_ 0 * ω) hlt_start hr1
  have hnot_stops : ¬ Stops R L := by
    intro hs
    obtain ⟨y, hxy, hyL, hnr⟩ := hs (ε_ 0 * ω) hlt_start
    exact hnr (rows1_between hR hxy.le hyL.le hr1)
  exact ⟨hL_lim, hL_lt_core, (le_coreBound_iff_forall_boundedReach hR L).1 hL_lt_core.le,
    hnot_min1, hnot_stops⟩

end BoundedReachCore

/-! ### 2. Strict `<₂`-chain hierarchy `chainValue (d + 2)` and exact cofinality `ℵ₀` -/

section ChainHierarchyAndCofinality

/-- `chainValue n` is the exact minimum top of any `n`-point `<₂`-chain (`n > 0`). -/
theorem chainValue_le_top_of_chain {n : ℕ} (hn : 0 < n)
    (f : Fin n → O) (hmono : StrictMono f)
    (hrel : ∀ i j, i ≤ j → rows 2 (f i) (f j)) :
    chainValue n ≤ f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hp : pattern 2 (chainCode n) := chainCode_pattern hn
  have hsz : size (chainCode n) = n := chainCode_size n
  let g : Fin (size (chainCode n)) → O := fun i => f ⟨i.val, by omega⟩
  have hg_mono : StrictMono g := fun i j hij => hmono (Fin.mk_lt_mk.2 hij)
  have hcov : covers rows 2 (chainCode n) g := by
    refine ⟨hg_mono, ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (hR0.1 _ _).mpr (hg_mono.monotone ((rel_zero_iff ..).mp hij))
    · have hle : (⟨i.val, by omega⟩ : Fin n) ≤ ⟨j.val, by omega⟩ :=
        rel_le hp (by decide) i.isLt j.isLt hpos hk hij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact rows2_rows1 hR0 (hrel _ _ hle)
      · exact hrel _ _ hle
  let last : Fin (size (chainCode n)) := ⟨size (chainCode n) - 1, Nat.sub_lt hp.1 (by decide)⟩
  have hgr : IsGreatest (Set.range g) (g last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hg_mono.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hbound := (codeValue_valueIs hR0 hp).2 ⟨g, hcov, hgr⟩
  rw [codeValue_eq_canonical hR0 hp] at hbound
  have hlast_eq : g last = f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    dsimp [g, last]
    congr 1
    exact Fin.ext (by simp [hsz])
  rwa [hlast_eq] at hbound

/-- For every `d : ℕ`, `chainValue (d + 2) < chainValue (d + 3)`. -/
theorem chainValue_lt_succ (d : ℕ) : chainValue (d + 2) < chainValue (d + 3) := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, _⟩ :=
    chainValue_spec hR0 (N := d + 3) (by omega)
  have hsz : size (chainCode (d + 3)) = d + 3 := chainCode_size (d + 3)
  let g : Fin (d + 2) → O := fun i => f ⟨i.val, by rw [hsz]; omega⟩
  have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
  have hg_rel : ∀ i j, i ≤ j → rows 2 (g i) (g j) := fun i j hij =>
    hf_rel 2 (by decide) ⟨i.val, by rw [hsz]; omega⟩ ⟨j.val, by rw [hsz]; omega⟩
      ((chainCode_second (N := d + 3) (by omega) (by omega)).2 hij)
  have hle : chainValue (d + 2) ≤ g ⟨d + 1, by omega⟩ :=
    chainValue_le_top_of_chain (by omega) g hg_mono hg_rel
  have hlt : g ⟨d + 1, by omega⟩ < f ⟨d + 2, by rw [hsz]; omega⟩ :=
    hf_mono (Fin.mk_lt_mk.2 (by omega))
  have htop : f ⟨d + 2, by rw [hsz]; omega⟩ ≤ chainValue (d + 3) :=
    hf_max ⟨⟨d + 2, by rw [hsz]; omega⟩, rfl⟩
  exact (hle.trans_lt hlt).trans_le htop

/-- The `<₂`-chain canonical value sequence `d ↦ chainValue (d + 2)` is strictly increasing. -/
theorem chainValue_strictMono : StrictMono (fun d : ℕ => chainValue (d + 2)) :=
  strictMono_nat_of_lt_succ chainValue_lt_succ

/-- Every `chainValue (d + 2)` is a hard wall in pure `R₂`. -/
theorem chainValue_hardWall (d : ℕ) : HardWall rows (chainValue (d + 2)) :=
  canonical_hardWall hR0 (chainCanon (N := d + 2) (by omega))

/-- Every `chainValue (d + 2) + 1` is `≤₁`-minimal in pure `R₂`. -/
theorem chainValue_succ_min1 (d : ℕ) : Min1 (rows 1) (chainValue (d + 2) + 1) :=
  min1_succ_of_hardWall (chainValue_hardWall d)

/-- Every `chainValue (d + 2) + 1` is an open wall in pure `R₂`. -/
theorem chainValue_succ_openWall (d : ℕ) : OpenWall rows (chainValue (d + 2) + 1) := by
  intro u hu y hy h
  exact chainValue_hardWall d u (Order.lt_add_one_iff.1 hu) y ((lt_add_one _).trans_le hy) h

/-- `coreBound = ⨆ d : ℕ, chainValue (d + 2)`. -/
theorem coreBound_eq_iSup_chainValue : coreBound = ⨆ d : ℕ, chainValue (d + 2) := by
  apply le_antisymm
  · rw [← rich_iff hR0]
    intro n hn
    obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, _⟩ :=
      chainValue_spec hR0 (N := n + 1) (by omega)
    have hsz : size (chainCode (n + 1)) = n + 1 := chainCode_size (n + 1)
    let g : Fin n → O := fun i => f ⟨i.val, by omega⟩
    have hg_mono : StrictMono g := fun i j hij => hf_mono (Fin.mk_lt_mk.2 hij)
    have htop : f ⟨n, by omega⟩ ≤ ⨆ d : ℕ, chainValue (d + 2) := by
      have hle : f ⟨n, by omega⟩ ≤ chainValue (n + 1) := hf_max ⟨⟨n, by omega⟩, rfl⟩
      have hcv : chainValue (n + 1) = chainValue ((n - 1) + 2) := congrArg chainValue (by omega)
      exact hle.trans (hcv.le.trans (Ordinal.le_iSup (fun d : ℕ => chainValue (d + 2)) (n - 1)))
    refine ⟨g, hg_mono, fun i => ?_, fun i j hij => ?_⟩
    · exact (hf_mono (Fin.mk_lt_mk.2 i.isLt)).trans_le htop
    · exact hf_rel 2 (by decide) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((chainCode_second (N := n + 1) (by omega) (by omega)).2 hij)
  · exact Ordinal.iSup_le fun d => (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).le

/-- `coreBound` is the supremum of the strictly increasing `ℕ`-sequence of `Min1` / `OpenWall`
points `d ↦ chainValue (d + 2) + 1`. -/
theorem coreBound_eq_iSup_chainValue_succ :
    coreBound = ⨆ d : ℕ, (chainValue (d + 2) + 1) := by
  apply le_antisymm
  · rw [coreBound_eq_iSup_chainValue]
    exact Ordinal.iSup_le fun d =>
      (lt_add_one (chainValue (d + 2))).le.trans
        (Ordinal.le_iSup (fun k : ℕ => chainValue (k + 2) + 1) d)
  · exact Ordinal.iSup_le fun d =>
      (RnUnmarkedCore313.add_one_lt_coreBound
        (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega)))).le

/-- Any strictly increasing `ℕ`-sequence in `Ordinal.{0}` has supremum of cofinality `ℵ₀`. -/
theorem cof_iSup_nat_of_strictMono {f : ℕ → O} (hf : StrictMono f) :
    (⨆ n : ℕ, f n).cof = ℵ₀ := by
  have hlt : ∀ n : ℕ, f n < ⨆ k : ℕ, f k := fun n =>
    (hf (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n + 1))
  have hlim : IsSuccLimit (⨆ n : ℕ, f n) := by
    refine Ordinal.isSuccLimit_iff.2 ⟨((zero_le : (0 : O) ≤ f 0).trans_lt (hlt 0)).ne', fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha.lt
    exact ha.2 hn (hlt n)
  apply le_antisymm
  · by_contra! hgt
    have hlt_cof : Cardinal.lift.{0, 0} (#ℕ) < (Ordinal.lift.{0, 0} (⨆ n : ℕ, f n)).cof := by
      simpa using hgt
    exact lt_irrefl _ (Ordinal.lift_iSup_lt_of_lt_cof hlt_cof hlt)
  · exact (Cardinal.isRegular_cof hlim).aleph0_le

/-- Unconditionally in pure `R₂`, `coreBound` has cofinality `ℵ₀`. -/
theorem cof_coreBound_eq_aleph0 : coreBound.cof = ℵ₀ := by
  rw [coreBound_eq_iSup_chainValue]
  exact cof_iSup_nat_of_strictMono chainValue_strictMono

/-- For every `n > 0` and `j < n`, `bigTheta stdΩ n k j` is strictly increasing in `k`. -/
private theorem bigTheta_lt_succ_k_local {n j : ℕ} (hj : j < n) (k : ℕ) :
    bigTheta stdΩ n k j < bigTheta stdΩ n (k + 1) j := by
  suffices H : ∀ d j, j + 1 + d = n → bigTheta stdΩ n k j < bigTheta stdΩ n (k + 1) j by
    exact H (n - (j + 1)) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjd
    have hlt : bigTheta stdΩ n k j < stdΩ (j + 1) := (bigTheta_collapse stdLadder (by omega) k).1
    rw [bigTheta_top (by omega)] at hlt
    rw [bigTheta_top (by omega), bigTheta_top (by omega), Function.iterate_succ_apply']
    exact lt_theta (by omega) stdLadder hlt
  | succ d ih =>
    intro j hjd
    have hlt_jn : j + 1 < n := by omega
    have hprev : bigTheta stdΩ n k (j + 1) < bigTheta stdΩ n (k + 1) (j + 1) := ih (j + 1) (by omega)
    have hcol_k := bigTheta_collapse stdLadder (by omega : j + 1 < n) k
    have hcol_succ := bigTheta_collapse stdLadder (by omega : j < n) (k + 1)
    rw [bigTheta_of_lt hlt_jn, bigTheta_of_lt hlt_jn]
    rw [bigTheta_of_lt hlt_jn] at hcol_succ
    exact theta_lt_theta (by omega) hprev hcol_succ.1
      (hcol_k.2 j (Nat.lt_succ_self j) _ _)
      (by
        have hcol_jk := (bigTheta_collapse stdLadder (by omega : j < n) k).1
        rwa [bigTheta_of_lt hlt_jn] at hcol_jk)

/-- Unconditionally, every Wilken tower level `thetaSup stdΩ n j` (`j < n`) has cofinality `ℵ₀`. -/
theorem cof_thetaSup_eq_aleph0 {n j : ℕ} (hj : j < n) :
    (thetaSup stdΩ n j).cof = ℵ₀ := by
  unfold thetaSup
  exact cof_iSup_nat_of_strictMono (strictMono_nat_of_lt_succ (bigTheta_lt_succ_k_local hj))

/-- Unconditionally, `oneInf stdΩ` has cofinality `ℵ₀`. -/
theorem cof_oneInf_eq_aleph0 : (oneInf stdΩ).cof = ℵ₀ := by
  unfold oneInf
  refine cof_iSup_nat_of_strictMono (strictMono_nat_of_lt_succ fun n => ?_)
  exact thetaSup_lt_succ stdLadder (Nat.succ_pos n)

end ChainHierarchyAndCofinality

/-! ### 3. Uniform-in-`d` `bigTheta` / `svoStep` / `upsilonSeg` / `infOp` calibration for `HEIGHT` -/

section BigThetaAndUpsilon

/-- **Fine `bigTheta` tower formulation of `C ≤ W`:** `coreBound ≤ oneInf stdΩ` iff every
`(d + 2)`-point `<₂`-chain value lies strictly below some individual Wilken tower term
`bigTheta stdΩ (n + 1) k 0`. -/
theorem coreBound_le_oneInf_iff_exists_bigTheta :
    coreBound ≤ oneInf stdΩ ↔
      ∀ d : ℕ, ∃ n k : ℕ, chainValue (d + 2) < bigTheta stdΩ (n + 1) k 0 := by
  constructor
  · intro h d
    have hlt : chainValue (d + 2) < oneInf stdΩ :=
      (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega))).trans_le h
    unfold oneInf at hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hlt
    unfold thetaSup at hn
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hn
    exact ⟨n, k, hk⟩
  · intro h
    rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun d => ?_
    obtain ⟨n, k, hnk⟩ := h d
    have h1 : bigTheta stdΩ (n + 1) k 0 ≤ thetaSup stdΩ (n + 1) 0 :=
      Ordinal.le_iSup (fun i => bigTheta stdΩ (n + 1) i 0) k
    have h2 : thetaSup stdΩ (n + 1) 0 ≤ oneInf stdΩ :=
      Ordinal.le_iSup (fun m => thetaSup stdΩ (m + 1) 0) n
    exact hnk.le.trans (h1.trans h2)

/-- **Uniform level-2 lower bound on `<₂`-chains:** for every `d : ℕ`,
`theta stdΩ 2 0 (stdΩ 1 ^ ((d + 1 : ℕ) : O)) < chainValue (d + 2)`. -/
theorem theta_std_two_zero_opow_nat_lt_chainValue (d : ℕ) :
    theta stdΩ 2 0 (stdΩ 1 ^ ((d + 1 : ℕ) : O)) < chainValue (d + 2) := by
  rw [theta_std_two_zero_opow_nat d]
  exact svoStep_lt_chainValue d

/-- `oneInf stdΩ = upsilon 1`. -/
theorem oneInf_std_eq_upsilon_one : oneInf stdΩ = upsilon 1 := by
  rw [upsilon_one, ← baseΩ_one, infOp]

/-- `infOp 1 = oneInf stdΩ`. -/
theorem infOp_one_eq_oneInf_std : infOp 1 = oneInf stdΩ := by
  rw [infOp, baseΩ_one]

/-- **Unconditional `upsilonSeg` calibration of `C < W`:**
`coreBound < oneInf stdΩ ↔ upsilonSeg coreBound = (0, 0)`. -/
theorem coreBound_lt_oneInf_iff_upsilonSeg_zero :
    coreBound < oneInf stdΩ ↔ upsilonSeg coreBound = (0, 0) := by
  rw [oneInf_std_eq_upsilon_one, upsilonSeg_eq_zero_iff]

/-- **Unconditional `upsilonSeg` calibration of `W ≤ C`:**
`oneInf stdΩ ≤ coreBound ↔ upsilonSeg coreBound ≠ (0, 0)`. -/
theorem oneInf_le_coreBound_iff_upsilonSeg_ne_zero :
    oneInf stdΩ ≤ coreBound ↔ upsilonSeg coreBound ≠ (0, 0) := by
  rw [← not_lt, coreBound_lt_oneInf_iff_upsilonSeg_zero]

/-- `canonicalAnswer 2` is an epsilon number, hence lies in Wilken's `E₁`. -/
theorem canonicalAnswer_two_isE1 : IsE1 (canonicalAnswer 2) :=
  Or.inr canonicalAnswer_two_epsilon

/-- **Unconditional `infOp` calibration of `A < W`:**
`canonicalAnswer 2 < oneInf stdΩ ↔ infOp (canonicalAnswer 2) = oneInf stdΩ`. -/
theorem canonicalAnswer_two_lt_oneInf_iff_infOp :
    canonicalAnswer 2 < oneInf stdΩ ↔ infOp (canonicalAnswer 2) = oneInf stdΩ := by
  have h1 : (1 : O) ≤ canonicalAnswer 2 :=
    (one_lt_of_eps canonicalAnswer_two_epsilon).le
  constructor
  · intro hlt
    rw [← infOp_one_eq_oneInf_std] at hlt ⊢
    exact infOp_eq_of_mem_Ico (Or.inl rfl) canonicalAnswer_two_isE1 h1 hlt
  · intro heq
    have hlt : canonicalAnswer 2 < infOp (canonicalAnswer 2) :=
      lt_infOp canonicalAnswer_two_isE1
    rwa [heq] at hlt

/-- **Conditional `infOp` calibration of `C < W`:** assuming `IsE1 coreBound`
(e.g., `ω ^ coreBound = coreBound`), `coreBound < oneInf stdΩ ↔ infOp coreBound = oneInf stdΩ`. -/
theorem coreBound_lt_oneInf_iff_infOp_of_isE1 (hE : IsE1 coreBound) :
    coreBound < oneInf stdΩ ↔ infOp coreBound = oneInf stdΩ := by
  have h1 : (1 : O) ≤ coreBound := by simpa using (natCast_lt_coreBound 1).le
  constructor
  · intro hlt
    rw [← infOp_one_eq_oneInf_std] at hlt ⊢
    exact infOp_eq_of_mem_Ico (Or.inl rfl) hE h1 hlt
  · intro heq
    have hlt : coreBound < infOp coreBound := lt_infOp hE
    rwa [heq] at hlt

/-- `canonicalAnswer 2 = coreBound` implies `IsE1 coreBound`. -/
theorem isE1_coreBound_of_eq_canonicalAnswer (h : canonicalAnswer 2 = coreBound) :
    IsE1 coreBound :=
  h ▸ canonicalAnswer_two_isE1

end BigThetaAndUpsilon

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def onote1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def onote2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def onoteOmega : ONote := ONote.oadd onote1 1 ONote.zero
private def onoteOmegaAdd2 : ONote := ONote.oadd onote1 1 onote2
private def onoteOmegaPowOmega : ONote := ONote.oadd onoteOmega 1 ONote.zero
private def onoteOmegaPowOmegaAddOmega : ONote := ONote.oadd onoteOmega 1 onoteOmega
private def onoteOmegaPowOmegaAddOmegaAdd1 : ONote :=
  ONote.oadd onoteOmega 1 (ONote.oadd onote1 1 onote1)
private def onoteOmegaPowOmegaAdd2 : ONote := ONote.oadd onoteOmegaAdd2 1 ONote.zero
private def onoteOmegaPowOmegaAdd2Endpoint : ONote :=
  ONote.oadd onoteOmegaAdd2 1 (ONote.oadd onote1 1 (ONote.oadd ONote.zero 3 ONote.zero))

/-- Below `ε₀`, `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1calc_endpoint_omega_pow_omega :
    endpoint onoteOmegaPowOmega = onoteOmegaPowOmegaAddOmegaAdd1 := by
  decide

/-- Below `ε₀`, `ω ^ ω ≤₁ ω ^ ω + ω`, corroborating that the limit ordinal `ω ^ ω + ω < ε₀`
is not `≤₁`-minimal and fails `Stops`. -/
theorem r1calc_interval_omega_pow_omega_add_omega :
    intervalCheck ⟨onoteOmegaPowOmega, by decide⟩
      ⟨onoteOmegaPowOmegaAddOmega, by decide⟩ = true := by
  decide

/-- Below `ε₀`, `endpoint (ω ^ (ω + 2)) = ω ^ (ω + 2) + ω + 3`. -/
theorem r1calc_endpoint_omega_pow_omega_add2 :
    endpoint onoteOmegaPowOmegaAdd2 = onoteOmegaPowOmegaAdd2Endpoint := by
  decide

/-- Below `ε₀`, `ω ^ (ω + 2) ≤₁ ω ^ (ω + 2) + ω + 3`. -/
theorem r1calc_interval_omega_pow_omega_add2 :
    intervalCheck ⟨onoteOmegaPowOmegaAdd2, by decide⟩
      ⟨onoteOmegaPowOmegaAdd2Endpoint, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightChainReachUpsilon

#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.le_coreBound_iff_forall_boundedReach
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_eq_sInf_not_boundedReach
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.le_coreBound_iff_forall_exists_isLh
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.isLh_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_eq_iSup_hardWalls
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.separation_stops_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.chainValue_le_top_of_chain
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.chainValue_strictMono
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.chainValue_hardWall
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.chainValue_succ_min1
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.chainValue_succ_openWall
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_eq_iSup_chainValue_succ
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.cof_coreBound_eq_aleph0
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.cof_thetaSup_eq_aleph0
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.cof_oneInf_eq_aleph0
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_le_oneInf_iff_exists_bigTheta
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.theta_std_two_zero_opow_nat_lt_chainValue
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.oneInf_std_eq_upsilon_one
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_lt_oneInf_iff_upsilonSeg_zero
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.canonicalAnswer_two_lt_oneInf_iff_infOp
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.coreBound_lt_oneInf_iff_infOp_of_isE1
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.r1calc_endpoint_omega_pow_omega
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.r1calc_interval_omega_pow_omega_add_omega
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.r1calc_endpoint_omega_pow_omega_add2
#print axioms LogicUnity.CrossRepo.HeightChainReachUpsilon.r1calc_interval_omega_pow_omega_add2
