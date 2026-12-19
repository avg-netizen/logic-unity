import LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary
import LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
import LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen
import LogicUnity.CrossRepo.HeightStopsThroughChain3
import LogicUnity.CrossRepo.HeightStopsNextEpsTower
import LogicUnity.CrossRepo.HeightStopsExactSmallMuTail
import LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity
import LogicUnity.CrossRepo.HeightRichChain3Tower
import R1Calculator

/-!
# HEIGHT (`Stops` + `Rich`): Unconditional `Stops` Through the `nBase` Fan-Landmark Tower,
`nextEpsLimit`-Closure of `nativeChainIndex 1`, and Exact `H` vs `BHO` Trichotomy

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally in
pure `R₂` (`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Unconditional `Stops` strictly beyond `φ(ω, 0, 0)` and `nextEpsLimit (φ(ω, 0, 0))` through
   the entire `nBase R n` fan-landmark tower, plus `nextEpsLimit`-closure of `nativeChainIndex 1`:**
   - `isEpsLimit_nBase`: every native fan landmark `nBase R n` (`n : ℕ`) is an epsilon limit
     (`IsEpsLimit (nBase R n)`).
   - `nextEpsLimit_phiOmega00_le_nBase_one`:
     `φ(ω, 0, 0) < nextEpsLimit (φ(ω, 0, 0)) ≤ nBase R 1 < nativeChainIndex 1`.
   - `nextEpsLimit_nBase_le_succ` & `nextEpsLimit_lt_nativeChainIndex_one`:
     for every `n : ℕ`, `nextEpsLimit (nBase R n) ≤ nBase R (n + 1) < nativeChainIndex 1`,
     and hence for EVERY `α < nativeChainIndex 1`, `nextEpsLimit α < nativeChainIndex 1`.
   - `stops_and_band_closed_nextEpsLimit_phiOmega00`: unconditionally, `nextEpsLimit (φ(ω, 0, 0))`
     satisfies `Stops`, `OpenWall`, `Min1`, `kappaVal = id`, `TerminalCapClosed`, band closure,
     and `< nativeChainIndex 1 < coreBound` (strictly extending `HeightStopsTernaryVeblen`).
   - `stops_and_band_closed_nBase`, `stops_and_band_closed_nextEpsLimit_nBase`, and
     `stops_profile_of_eps_le_nBase`: the full `Stops` + `OpenWall` + `Min1` + `κ`-fixity +
     `TerminalCapClosed` + band-closure profile holds unconditionally at every `nBase R n`,
     every `nextEpsLimit (nBase R n)`, and every epsilon `β ≤ nBase R n`.

2. **Exact `H := nativeChainIndex 1` vs `BHO := towerID 1` `HEIGHT` (`Stops` + `Rich`) trichotomy:**
   - `stops_profile_BHO_of_BHO_le_H`: `BHO ≤ H → Stops R BHO ∧ OpenWall R BHO ∧ Min1 (R 1) BHO ∧
     kappaVal R BHO = BHO ∧ TerminalCapClosed R BHO ∧ BHO < coreBound`.
   - `stops_BHO_nextEps_equivalences_of_BHO_le_H`: under `BHO ≤ H`, `BHO < H` is equivalent to each
     of `Stops R (nextEps BHO)`, `OpenWall R (nextEps BHO)`, `Min1 (R 1) (nextEps BHO)`,
     `kappaVal R (nextEps BHO) = nextEps BHO`, and
     `kappaVal R (nextEps BHO) ≠ fixedOps.kappa [] (nextEps BHO)` (and implies
     `nextEpsLimit BHO < H`, `Stops R (nextEpsLimit BHO)`, and
     `kappaVal R (nextEpsLimit BHO) = nextEpsLimit BHO`).
   - `nativeChainIndex_one_eq_BHO_iff_le_and_not_stops_nextEps`: pure-`Stops` characterization of
     exact first-host matching (`H = BHO ↔ BHO ≤ H ∧ ¬ Stops R (nextEps BHO)`).
   - `stops_and_rich_BHO_trichotomy`: complete unconditional 3-way classification of `HEIGHT`
     (`Stops`, `Rich`, `kappaVal`, `chainValue 3`, Wilken `κ`, and fan-landmark surplus/deficit)
     across `H = BHO`, `BHO < H`, and `H < BHO`.

3. **Direct `HEIGHT` ↔ `WILKEN-BRIDGE` paired-cofinality corollaries:**
   - `chainValue_three_lt_BHO_implies_late_native_surplus`
   - `stops_BHO_nextEps_of_BHO_le_implies_late_wilken_deficit`
   - `stops_BHO_and_not_nextEps_iff_cut_interleaving`
   - `stops_at_BHO_and_nextEps_jump_of_unbounded_matching_landmarks`

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsFanTowerBHOBridge

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A towerID_eq_thetaSup)
open LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
  (nBase wBase nBase_lt_host nBase_sup nBase_strict wBase_lt_host wBase_sup wBase_strict
   early_all_late_native_minima_surplus late_all_late_wilken_minima_deficit
   same_hosts_iff_cut_interleaving same_hosts_of_unbounded_matching_landmarks)
open LogicUnity.CrossRepo.DotWilkenBridgePairedFanLandmarks (fanCut native_fan_minimum_cut_and_wall)
open LogicUnity.CrossRepo.DotWilkenBridgeFirstHostFanSupremum (minimum_fan_host)
open LogicUnity.CrossRepo.DotWilkenBridgeExactRelativeGridFan (rootPower)
open LogicUnity.CrossRepo.DotWilkenBridgeBeyondTernary
  (afterTernary second_native_landmark_strictly_beyond_ternary
   first_epsilon_limit_after_ternary_le_all_higher_native_landmarks)
open LogicUnity.CrossRepo.DotWilkenBridgeBHOKappaJump
  (BHO_nextEps_wilken_kappa BHO_nextEps_kappa_agreement_iff_host
   first_epsilon_kappa_disagreement_of_host_ne)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixedOps)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal le_kappaVal)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.RnTernaryVeblen (phiOmega00)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit nextEps_mono)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit isEpsLimit_nextEpsLimit lt_nextEpsLimit nextEpsLimit_le_of_isEpsLimit
   isEpsLimit_of_omega_lt_muVal)
open LogicUnity.CrossRepo.HeightStopsTernaryVeblen
  (kappa_fixed_of_eps_le_nativeChainIndex_one stops_profile_of_eps_le_nativeChainIndex_one
   mu_wall_band_closed_of_eps_lt_nativeChainIndex_one)
open LogicUnity.CrossRepo.HeightStopsThroughChain3
  (not_min1_nextEps_nativeChainIndex_one not_openWall_nextEps_nativeChainIndex_one
   not_stops_nextEps_nativeChainIndex_one)
open LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus (exact_kappa_and_stops_alpha1Plus)
open LogicUnity.CrossRepo.HeightStopsExactSmallMuTail (nextEpsLimit_lt_towerID_one)
open LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity (stops_towerID_succ_eps_classification)
open LogicUnity.CrossRepo.HeightRichChain3Tower (chainValue_three_lt_towerID_succ_iff)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps nativeChainRoot_interleaves_chainValue)

/-! ### 1. Unconditional `Stops` through the `nBase` fan-landmark tower & `nextEpsLimit`-closure of `nativeChainIndex 1` -/

section FanTowerStops

/-- `DotWilkenBridgeBeyondTernary.afterTernary k` is definitionally `nextEps^[k] phiOmega00`. -/
theorem afterTernary_eq_nextEps_iter (k : ℕ) :
    afterTernary k = nextEps^[k] phiOmega00 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [afterTernary, ih, Function.iterate_succ_apply']

/-- The supremum of `afterTernary` equals `nextEpsLimit phiOmega00`. -/
theorem iSup_afterTernary_eq_nextEpsLimit :
    (⨆ k : ℕ, afterTernary k) = nextEpsLimit phiOmega00 := by
  simp only [afterTernary_eq_nextEps_iter]
  rfl

private theorem omega_lt_fanCut (a : O) (n : ℕ) : (ω : O) < fanCut a n := by
  change (ω : O) < (ω : O) ^ ((ω : O) ^ rootPower a n + 1)
  nth_rw 1 [← Ordinal.opow_one (ω : O)]
  apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
  have h1 : (1 : O) ≤ (ω : O) ^ rootPower a n := by
    simpa only [Ordinal.opow_zero] using
      Ordinal.opow_le_opow_right Ordinal.omega0_pos (zero_le : (0 : O) ≤ rootPower a n)
  exact h1.trans_lt (lt_add_one _)

/-- Every native fan landmark `nBase R n` (`n : ℕ`) is an epsilon limit (`IsEpsLimit`),
because its native `μ`-value equals `fanCut (nBase R n) n > ω`. -/
theorem isEpsLimit_nBase {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    IsEpsLimit (nBase R n) := by
  have hM := minimum_fan_host hR (n + 1)
  have haA : nBase R n < A := hM.1.1.1
  have hE : (ω : O) ^ nBase R n = nBase R n := hM.1.1.2.1
  have hQ : muVal R (nBase R n) = fanCut (nBase R n) n :=
    (native_fan_minimum_cut_and_wall hR n).1
  exact isEpsLimit_of_omega_lt_muVal hR haA hE (hQ ▸ omega_lt_fanCut (nBase R n) n)

/-- Strictly beyond `φ(ω, 0, 0)`: `φ(ω, 0, 0) < nextEpsLimit (φ(ω, 0, 0)) ≤ nBase R 1 < nativeChainIndex 1`. -/
theorem nextEpsLimit_phiOmega00_le_nBase_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    phiOmega00 < nextEpsLimit phiOmega00 ∧
      nextEpsLimit phiOmega00 ≤ nBase R 1 ∧
      nBase R 1 < nativeChainIndex 1 := by
  refine ⟨lt_nextEpsLimit phiOmega00, ?_, nBase_lt_host hR 1⟩
  rw [← iSup_afterTernary_eq_nextEpsLimit]
  exact first_epsilon_limit_after_ternary_le_all_higher_native_landmarks hR le_rfl

/-- Every native fan landmark `nBase R n` has `nextEpsLimit (nBase R n) ≤ nBase R (n + 1) < nativeChainIndex 1`. -/
theorem nextEpsLimit_nBase_le_succ {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nextEpsLimit (nBase R n) ≤ nBase R (n + 1) ∧ nBase R (n + 1) < nativeChainIndex 1 :=
  ⟨nextEpsLimit_le_of_isEpsLimit (isEpsLimit_nBase hR (n + 1))
    (nBase_strict hR (Nat.lt_succ_self n)), nBase_lt_host hR (n + 1)⟩

private theorem nextEps_iter_mono {α β : O} (h : α ≤ β) (k : ℕ) :
    nextEps^[k] α ≤ nextEps^[k] β := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact nextEps_mono ih

/-- Monotonicity of `nextEpsLimit`. -/
theorem nextEpsLimit_mono {α β : O} (h : α ≤ β) : nextEpsLimit α ≤ nextEpsLimit β :=
  Ordinal.iSup_le fun k => (nextEps_iter_mono h k).trans (Ordinal.le_iSup (fun j => nextEps^[j] β) k)

/-- **Unconditional `nextEpsLimit`-closure of `nativeChainIndex 1`:**
for every `α < nativeChainIndex 1`, `nextEpsLimit α < nativeChainIndex 1`. -/
theorem nextEpsLimit_lt_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (hα : α < nativeChainIndex 1) :
    nextEpsLimit α < nativeChainIndex 1 := by
  rw [← nBase_sup hR] at hα
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hα
  exact (nextEpsLimit_mono hn.le).trans_lt
    ((nextEpsLimit_nBase_le_succ hR n).1.trans_lt (nextEpsLimit_nBase_le_succ hR n).2)

private theorem full_band_profile_of_eps_lt_H {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ_lt : β < nativeChainIndex 1) (hep : (ω : O) ^ β = β) :
    β < coreBound ∧
      kappaVal R β = β ∧
      TerminalCapClosed R β ∧
      Min1 (R 1) β ∧
      OpenWall R β ∧
      Stops R β ∧
      muVal R β < nextEps β ∧
      lhVal β < nextEps β ∧
      kappaVal R (nextEps β) = nextEps β := by
  have hprof := stops_profile_of_eps_le_nativeChainIndex_one hR hβ_lt.le hep
  have htc : TerminalCapClosed R β :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hprof.1 hep).1 hprof.2.1
  have hband := mu_wall_band_closed_of_eps_lt_nativeChainIndex_one hR hβ_lt hep
  have hne_le : nextEps β ≤ nativeChainIndex 1 :=
    nextEps_le_of_lt_eps hβ_lt (nativeChainIndex_isEps hR 1)
  have hkne : kappaVal R (nextEps β) = nextEps β :=
    kappa_fixed_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps β)
  exact ⟨hprof.2.2.2.2.2.1, hprof.2.1, htc, hprof.2.2.1, hprof.2.2.2.1, hprof.2.2.2.2.1,
    hband.1, hband.2.1, hkne⟩

/-- **Unconditional `Stops` and band closure at `nextEpsLimit (φ(ω, 0, 0))`:**
strictly lifts `HeightStopsTernaryVeblen.stops_phiOmega00` past the entire `ω`-tower of epsilons
above `φ(ω, 0, 0)` and their limit `nextEpsLimit (φ(ω, 0, 0))`. -/
theorem stops_and_band_closed_nextEpsLimit_phiOmega00 {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let E := nextEpsLimit phiOmega00
    phiOmega00 < E ∧
      E < nativeChainIndex 1 ∧
      E < coreBound ∧
      kappaVal R E = E ∧
      TerminalCapClosed R E ∧
      Min1 (R 1) E ∧
      OpenWall R E ∧
      Stops R E ∧
      muVal R E < nextEps E ∧
      lhVal E < nextEps E ∧
      kappaVal R (nextEps E) = nextEps E := by
  intro E
  have h1 := nextEpsLimit_phiOmega00_le_nBase_one hR
  have hE_lt : E < nativeChainIndex 1 := h1.2.1.trans_lt h1.2.2
  exact ⟨h1.1, hE_lt, full_band_profile_of_eps_lt_H hR hE_lt (isEpsLimit_nextEpsLimit phiOmega00).1⟩

/-- **Unconditional `Stops` and band closure at EVERY native fan landmark `nBase R n` (`n : ℕ`):** -/
theorem stops_and_band_closed_nBase {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := nBase R n
    IsEpsLimit a ∧
      a < nativeChainIndex 1 ∧
      a < coreBound ∧
      kappaVal R a = a ∧
      TerminalCapClosed R a ∧
      Min1 (R 1) a ∧
      OpenWall R a ∧
      Stops R a ∧
      muVal R a < nextEps a ∧
      lhVal a < nextEps a ∧
      kappaVal R (nextEps a) = nextEps a := by
  intro a
  have hlim := isEpsLimit_nBase hR n
  have hlt := nBase_lt_host hR n
  exact ⟨hlim, hlt, full_band_profile_of_eps_lt_H hR hlt hlim.1⟩

/-- **Unconditional `Stops` and band closure at `nextEpsLimit (nBase R n)` for every `n : ℕ`.** -/
theorem stops_and_band_closed_nextEpsLimit_nBase {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let E := nextEpsLimit (nBase R n)
    nBase R n < E ∧
      E ≤ nBase R (n + 1) ∧
      E < nativeChainIndex 1 ∧
      E < coreBound ∧
      kappaVal R E = E ∧
      TerminalCapClosed R E ∧
      Min1 (R 1) E ∧
      OpenWall R E ∧
      Stops R E ∧
      muVal R E < nextEps E ∧
      lhVal E < nextEps E ∧
      kappaVal R (nextEps E) = nextEps E := by
  intro E
  have h1 := nextEpsLimit_nBase_le_succ hR n
  have hlt : E < nativeChainIndex 1 := h1.1.trans_lt h1.2
  exact ⟨lt_nextEpsLimit _, h1.1, hlt,
    full_band_profile_of_eps_lt_H hR hlt (isEpsLimit_nextEpsLimit _).1⟩

/-- Every epsilon `β ≤ nBase R n` satisfies the full `Stops` + `OpenWall` + `Min1` + `κ`-fixity
+ `TerminalCapClosed` + band-closure profile unconditionally. -/
theorem stops_profile_of_eps_le_nBase {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {β : O} (hβ : β ≤ nBase R n) (hep : (ω : O) ^ β = β) :
    β < nativeChainIndex 1 ∧
      β < coreBound ∧
      kappaVal R β = β ∧
      TerminalCapClosed R β ∧
      Min1 (R 1) β ∧
      OpenWall R β ∧
      Stops R β ∧
      muVal R β < nextEps β ∧
      lhVal β < nextEps β ∧
      kappaVal R (nextEps β) = nextEps β := by
  have hlt : β < nativeChainIndex 1 := hβ.trans_lt (nBase_lt_host hR n)
  exact ⟨hlt, full_band_profile_of_eps_lt_H hR hlt hep⟩

end FanTowerStops

/-! ### 2. Exact `H := nativeChainIndex 1` vs `BHO := towerID 1` `HEIGHT` (`Stops` + `Rich`) Trichotomy -/

section BHOTri

private theorem isEps_towerID_one : (ω : O) ^ towerID 1 = towerID 1 := by
  rw [towerID_eq_thetaSup 1]
  exact HeightTowerLocChains.isEps_thetaSup 1

private theorem nativeChainIndex_one_lt_chainValue_three {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    nativeChainIndex 1 < chainValue 3 :=
  (le_kappaVal hR (nativeChainIndex_lt_A 1)).trans_lt
    (nativeChainRoot_interleaves_chainValue hR 1).1

/-- If `BHO = towerID 1 ≤ nativeChainIndex 1`, then `BHO` unconditionally satisfies the full
`Stops` + `OpenWall` + `Min1` + `κ`-fixity + `TerminalCapClosed` + `< coreBound` profile. -/
theorem stops_profile_BHO_of_BHO_le_H {R : Rows} (hR : presents (· ≤ 2) false R)
    (hBHO : towerID 1 ≤ nativeChainIndex 1) :
    towerID 1 < A ∧
      kappaVal R (towerID 1) = towerID 1 ∧
      TerminalCapClosed R (towerID 1) ∧
      Min1 (R 1) (towerID 1) ∧
      OpenWall R (towerID 1) ∧
      Stops R (towerID 1) ∧
      towerID 1 < coreBound := by
  have h := stops_profile_of_eps_le_nativeChainIndex_one hR hBHO isEps_towerID_one
  have htc : TerminalCapClosed R (towerID 1) :=
    (kappaVal_eq_self_iff_terminalCapClosed hR h.1 isEps_towerID_one).1 h.2.1
  exact ⟨h.1, h.2.1, htc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Exact equivalence at `nextEps BHO` when `BHO ≤ nativeChainIndex 1`:**
under `towerID 1 ≤ nativeChainIndex 1`, strict delay `towerID 1 < nativeChainIndex 1` is
equivalent to each of `Stops R (nextEps BHO)`, `OpenWall`, `Min1`, `κ`-fixity, and
disagreement with Wilken's `κ` at `nextEps BHO` (and implies `nextEpsLimit BHO < H`,
`Stops R (nextEpsLimit BHO)`, and `kappaVal R (nextEpsLimit BHO) = nextEpsLimit BHO`). -/
theorem stops_BHO_nextEps_equivalences_of_BHO_le_H {R : Rows}
    (hR : presents (· ≤ 2) false R) (hBHO : towerID 1 ≤ nativeChainIndex 1) :
    let BHO := towerID 1
    (BHO < nativeChainIndex 1 ↔ Stops R (nextEps BHO)) ∧
    (BHO < nativeChainIndex 1 ↔ OpenWall R (nextEps BHO)) ∧
    (BHO < nativeChainIndex 1 ↔ Min1 (R 1) (nextEps BHO)) ∧
    (BHO < nativeChainIndex 1 ↔ kappaVal R (nextEps BHO) = nextEps BHO) ∧
    (BHO < nativeChainIndex 1 ↔ kappaVal R (nextEps BHO) ≠ fixedOps.kappa [] (nextEps BHO)) ∧
    (BHO < nativeChainIndex 1 →
      nextEpsLimit BHO < nativeChainIndex 1 ∧
      Stops R (nextEpsLimit BHO) ∧
      kappaVal R (nextEpsLimit BHO) = nextEpsLimit BHO) := by
  intro BHO
  have hH_ep : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
    nativeChainIndex_isEps hR 1
  have hα := exact_kappa_and_stops_alpha1Plus hR
  have h1 : BHO < nativeChainIndex 1 ↔ Stops R (nextEps BHO) := by
    constructor
    · intro hlt
      have hne_le : nextEps BHO ≤ nativeChainIndex 1 := nextEps_le_of_lt_eps hlt hH_ep
      exact (stops_profile_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps BHO)).2.2.2.2.1
    · intro hst
      refine hBHO.lt_of_ne ?_
      intro heq
      exact not_stops_nextEps_nativeChainIndex_one hR (by simpa only [← heq] using hst)
  have h2 : BHO < nativeChainIndex 1 ↔ OpenWall R (nextEps BHO) := by
    constructor
    · intro hlt
      have hne_le : nextEps BHO ≤ nativeChainIndex 1 := nextEps_le_of_lt_eps hlt hH_ep
      exact (stops_profile_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps BHO)).2.2.2.1
    · intro how
      refine hBHO.lt_of_ne ?_
      intro heq
      exact not_openWall_nextEps_nativeChainIndex_one hR (by simpa only [← heq] using how)
  have h3 : BHO < nativeChainIndex 1 ↔ Min1 (R 1) (nextEps BHO) := by
    constructor
    · intro hlt
      have hne_le : nextEps BHO ≤ nativeChainIndex 1 := nextEps_le_of_lt_eps hlt hH_ep
      exact (stops_profile_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps BHO)).2.2.1
    · intro hmin
      refine hBHO.lt_of_ne ?_
      intro heq
      exact not_min1_nextEps_nativeChainIndex_one hR (by simpa only [← heq] using hmin)
  have h4 : BHO < nativeChainIndex 1 ↔ kappaVal R (nextEps BHO) = nextEps BHO := by
    constructor
    · intro hlt
      have hne_le : nextEps BHO ≤ nativeChainIndex 1 := nextEps_le_of_lt_eps hlt hH_ep
      exact (stops_profile_of_eps_le_nativeChainIndex_one hR hne_le (nextEps_isEps BHO)).2.1
    · intro hfix
      refine hBHO.lt_of_ne ?_
      intro heq
      have hsq : kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO := by
        simpa only [← heq] using hα.2.1
      have hgt : nextEps BHO < nextEps BHO * nextEps BHO := by
        have h1e := (admissible_epsilon (nextEps_isEps BHO)).1
        simpa only [mul_one] using mul_lt_mul_of_pos_left h1e (zero_lt_one.trans h1e)
      exact hgt.ne (hfix.symm.trans hsq)
  have h5 : BHO < nativeChainIndex 1 ↔ kappaVal R (nextEps BHO) ≠ fixedOps.kappa [] (nextEps BHO) := by
    have hagree : kappaVal R (nextEps BHO) = fixedOps.kappa [] (nextEps BHO) ↔
        nativeChainIndex 1 = BHO := BHO_nextEps_kappa_agreement_iff_host hR hBHO
    exact ⟨fun hlt heq => hlt.ne (hagree.1 heq).symm,
      fun hne => hBHO.lt_of_ne (fun heq => hne (hagree.2 heq.symm))⟩
  have h6 : BHO < nativeChainIndex 1 →
      nextEpsLimit BHO < nativeChainIndex 1 ∧
      Stops R (nextEpsLimit BHO) ∧
      kappaVal R (nextEpsLimit BHO) = nextEpsLimit BHO := by
    intro hlt
    have hL_lt : nextEpsLimit BHO < nativeChainIndex 1 :=
      nextEpsLimit_lt_nativeChainIndex_one hR hlt
    have hprof := stops_profile_of_eps_le_nativeChainIndex_one hR hL_lt.le
      (isEpsLimit_nextEpsLimit BHO).1
    exact ⟨hL_lt, hprof.2.2.2.2.1, hprof.2.1⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Pure-`Stops` characterization of exact first-host matching (`nativeChainIndex 1 = towerID 1`):**
`nativeChainIndex 1 = towerID 1 ↔ towerID 1 ≤ nativeChainIndex 1 ∧ ¬ Stops R (nextEps (towerID 1))`. -/
theorem nativeChainIndex_one_eq_BHO_iff_le_and_not_stops_nextEps {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    nativeChainIndex 1 = towerID 1 ↔
      towerID 1 ≤ nativeChainIndex 1 ∧ ¬ Stops R (nextEps (towerID 1)) := by
  constructor
  · intro heq
    have hle : towerID 1 ≤ nativeChainIndex 1 := heq.ge
    refine ⟨hle, fun hst => ?_⟩
    exact ((stops_BHO_nextEps_equivalences_of_BHO_le_H hR hle).1.2 hst).ne' heq
  · rintro ⟨hle, hnst⟩
    refine le_antisymm ?_ hle
    by_contra! hlt
    exact hnst ((stops_BHO_nextEps_equivalences_of_BHO_le_H hR hle).1.1 hlt)

/-- **Complete unconditional 3-way `HEIGHT` (`Stops` + `Rich`) trichotomy at `BHO = towerID 1`:**
- **Branch 1 (`nativeChainIndex 1 = BHO`):** exact first-host match — `Stops R BHO`, `kappaVal R BHO = BHO`,
  `TerminalCapClosed R BHO`, `BHO < coreBound`, `BHO < chainValue 3`, `¬ Stops R (nextEps BHO)`,
  `kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO = fixedOps.kappa [] (nextEps BHO)`, and
  `Stops R (nextEps BHO * nextEps BHO)`.
- **Branch 2 (`BHO < nativeChainIndex 1`):** delayed native host — `nextEpsLimit BHO < nativeChainIndex 1`,
  `Stops` at `BHO`, `nextEps BHO`, and `nextEpsLimit BHO`,
  `kappaVal R (nextEps BHO) = nextEps BHO ≠ fixedOps.kappa [] (nextEps BHO)`,
  `BHO < chainValue 3`, and eventually `muVal R (wBase n) < muBase 1 (wBase n)`.
- **Branch 3 (`nativeChainIndex 1 < BHO`):** early native host — `nextEpsLimit (nativeChainIndex 1) < BHO`,
  `chainValue 3 < BHO`, `¬ Stops R (nextEps (nativeChainIndex 1))`,
  `kappaVal R (nextEps (nativeChainIndex 1)) ≠ fixedOps.kappa [] (nextEps (nativeChainIndex 1))`,
  eventually `muBase 1 (nBase R n) < muVal R (nBase R n)`, and `Stops R BHO` satisfies the exact
  3-way preimage rigidity classification. -/
theorem stops_and_rich_BHO_trichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let H := nativeChainIndex 1
    let BHO := towerID 1
    (H = BHO ∧
      Stops R BHO ∧
      kappaVal R BHO = BHO ∧
      TerminalCapClosed R BHO ∧
      BHO < coreBound ∧
      BHO < chainValue 3 ∧
      ¬ Stops R (nextEps BHO) ∧
      kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO ∧
      kappaVal R (nextEps BHO) = fixedOps.kappa [] (nextEps BHO) ∧
      Stops R (nextEps BHO * nextEps BHO)) ∨
    (BHO < H ∧
      nextEpsLimit BHO < H ∧
      Stops R BHO ∧
      Stops R (nextEps BHO) ∧
      Stops R (nextEpsLimit BHO) ∧
      kappaVal R (nextEps BHO) = nextEps BHO ∧
      kappaVal R (nextEps BHO) ≠ fixedOps.kappa [] (nextEps BHO) ∧
      BHO < chainValue 3 ∧
      (∃ k, ∀ n ≥ k, muVal R (wBase n) < muBase 1 (wBase n))) ∨
    (H < BHO ∧
      nextEpsLimit H < BHO ∧
      chainValue 3 < BHO ∧
      ¬ Stops R (nextEps H) ∧
      kappaVal R (nextEps H) ≠ fixedOps.kappa [] (nextEps H) ∧
      (∃ k, ∀ n ≥ k, muBase 1 (nBase R n) < muVal R (nBase R n)) ∧
      (Stops R BHO ↔
        BHO = coreBound ∨
        (BHO < A ∧ kappaVal R BHO = BHO) ∨
        (∃! ξ : O, ξ < A ∧ ξ < BHO ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧ H < ξ ∧ kappaVal R ξ = BHO))) := by
  intro H BHO
  rcases lt_trichotomy H BHO with hlt | heq | hgt
  · right; right
    have hL : nextEpsLimit H < BHO := nextEpsLimit_lt_towerID_one hlt
    have hcv : chainValue 3 < BHO := (chainValue_three_lt_towerID_succ_iff hR 0).2 hlt
    have hne : H ≠ BHO := hlt.ne
    have hdis := (first_epsilon_kappa_disagreement_of_host_ne hR hne).1
    have hmin : min (nextEps H) (nextEps BHO) = nextEps H :=
      min_eq_left (nextEps_mono hlt.le)
    rw [hmin] at hdis
    have hsurp := early_all_late_native_minima_surplus hR hlt
    have hcls := stops_towerID_succ_eps_classification hR 0
    exact ⟨hlt, hL, hcv, not_stops_nextEps_nativeChainIndex_one hR, hdis.2.2, hsurp, hcls⟩
  · left
    have hle : BHO ≤ H := heq.ge
    have hprof := stops_profile_BHO_of_BHO_le_H hR hle
    have hcv : BHO < chainValue 3 := by
      rw [← heq]
      exact nativeChainIndex_one_lt_chainValue_three hR
    have hα := exact_kappa_and_stops_alpha1Plus hR
    have hnst : ¬ Stops R (nextEps BHO) := by
      simpa only [← heq] using not_stops_nextEps_nativeChainIndex_one hR
    have hsq : kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO := by
      simpa only [← heq] using hα.2.1
    have hwk : kappaVal R (nextEps BHO) = fixedOps.kappa [] (nextEps BHO) :=
      (BHO_nextEps_kappa_agreement_iff_host hR hle).2 heq
    have hst_sq : Stops R (nextEps BHO * nextEps BHO) := by
      simpa only [← heq] using hα.2.2.2.2.2.2.2.2
    exact ⟨heq, hprof.2.2.2.2.2.1, hprof.2.1, hprof.2.2.1, hprof.2.2.2.2.2.2, hcv, hnst,
      hsq, hwk, hst_sq⟩
  · right; left
    have hle : BHO ≤ H := hgt.le
    have hprof := stops_profile_BHO_of_BHO_le_H hR hle
    have heqv := stops_BHO_nextEps_equivalences_of_BHO_le_H hR hle
    have h6 := heqv.2.2.2.2.2 hgt
    have hcv : BHO < chainValue 3 := hgt.trans (nativeChainIndex_one_lt_chainValue_three hR)
    have hdef := late_all_late_wilken_minima_deficit hR hgt
    exact ⟨hgt, h6.1, hprof.2.2.2.2.2.1, heqv.1.1 hgt, h6.2.1, heqv.2.2.2.1.1 hgt,
      heqv.2.2.2.2.1.1 hgt, hcv, hdef⟩

end BHOTri

/-! ### 3. Direct `HEIGHT` ↔ `WILKEN-BRIDGE` Paired-Cofinality Corollaries -/

section PairedCofinalityBridge

/-- `Rich` placement `chainValue 3 < BHO` directly forces an eventual native fan-landmark surplus
`muBase 1 (nBase R n) < muVal R (nBase R n)`. -/
theorem chainValue_three_lt_BHO_implies_late_native_surplus {R : Rows}
    (hR : presents (· ≤ 2) false R) (hcv : chainValue 3 < towerID 1) :
    ∃ k, ∀ n ≥ k, muBase 1 (nBase R n) < muVal R (nBase R n) :=
  early_all_late_native_minima_surplus hR ((chainValue_three_lt_towerID_succ_iff hR 0).1 hcv)

/-- Under `BHO ≤ nativeChainIndex 1`, `Stops R (nextEps BHO)` directly forces an eventual
Wilken fan-landmark deficit `muVal R (wBase n) < muBase 1 (wBase n)`. -/
theorem stops_BHO_nextEps_of_BHO_le_implies_late_wilken_deficit {R : Rows}
    (hR : presents (· ≤ 2) false R) (hBHO : towerID 1 ≤ nativeChainIndex 1)
    (hst : Stops R (nextEps (towerID 1))) :
    ∃ k, ∀ n ≥ k, muVal R (wBase n) < muBase 1 (wBase n) :=
  late_all_late_wilken_minima_deficit hR
    ((stops_BHO_nextEps_equivalences_of_BHO_le_H hR hBHO).1.2 hst)

/-- Exact equivalence between the `Stops` switch at `BHO → nextEps BHO` and mutual cofinal
interleaving of the native fan landmarks `nBase R n` and Wilken's fan landmarks `wBase n`. -/
theorem stops_BHO_and_not_nextEps_iff_cut_interleaving {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (towerID 1 ≤ nativeChainIndex 1 ∧ ¬ Stops R (nextEps (towerID 1))) ↔
      ((∀ n, ∃ m, nBase R n < wBase m) ∧ (∀ n, ∃ m, wBase n < nBase R m)) :=
  (nativeChainIndex_one_eq_BHO_iff_le_and_not_stops_nextEps hR).symm.trans
    (same_hosts_iff_cut_interleaving hR)

/-- Unboundedly many matching fan landmarks `nBase R m = wBase m` suffice for exact first-host
matching `nativeChainIndex 1 = BHO`, `Stops R BHO`, `¬ Stops R (nextEps BHO)`, and exact
`kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO = fixedOps.kappa [] (nextEps BHO)`. -/
theorem stops_at_BHO_and_nextEps_jump_of_unbounded_matching_landmarks {R : Rows}
    (hR : presents (· ≤ 2) false R) (hmatch : ∀ n, ∃ m ≥ n, nBase R m = wBase m) :
    let BHO := towerID 1
    nativeChainIndex 1 = BHO ∧
      Stops R BHO ∧
      kappaVal R BHO = BHO ∧
      ¬ Stops R (nextEps BHO) ∧
      kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO ∧
      kappaVal R (nextEps BHO) = fixedOps.kappa [] (nextEps BHO) := by
  intro BHO
  have heq : nativeChainIndex 1 = BHO := same_hosts_of_unbounded_matching_landmarks hR hmatch
  have hle : BHO ≤ nativeChainIndex 1 := heq.ge
  have hprof := stops_profile_BHO_of_BHO_le_H hR hle
  have hα := exact_kappa_and_stops_alpha1Plus hR
  refine ⟨heq, hprof.2.2.2.2.2.1, hprof.2.1, ?_, ?_,
    (BHO_nextEps_kappa_agreement_iff_host hR hle).2 heq⟩
  · simpa only [← heq] using not_stops_nextEps_nativeChainIndex_one hR
  · simpa only [← heq] using hα.2.1

end PairedCofinalityBridge

/-! ### 4. `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaSqAddOne : NONote := ⟨.oadd nTwo.val 1 nOne.val, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 2)) = ω ^ (ω ^ 2) + ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaSq :
    endpoint (.oadd nOmegaSq.val 1 .zero) =
      .oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val) := by
  decide

/-- Below `ε₀`: `ω ^ (ω ^ 2) ≤₁ ω ^ (ω ^ 2) + ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaSq_at_wall :
    intervalCheck ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ (ω ^ 2) ≤₁ ω ^ (ω ^ 2) + ω ^ 2 + 3)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaSq_past_wall :
    intervalCheck ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nThree.val), by decide⟩ = false := by
  decide

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 2 + 1)) = ω ^ (ω ^ 2 + 1) + ω ^ 2 + 3` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaSqAddOne :
    endpoint (.oadd nOmegaSqAddOne.val 1 .zero) =
      .oadd nOmegaSqAddOne.val 1 (.oadd nTwo.val 1 nThree.val) := by
  decide

/-- Below `ε₀`: `ω ^ (ω ^ 2 + 1) ≤₁ ω ^ (ω ^ 2 + 1) + ω ^ 2 + 3` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaSqAddOne_at_wall :
    intervalCheck ⟨.oadd nOmegaSqAddOne.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaSqAddOne.val 1 (.oadd nTwo.val 1 nThree.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ (ω ^ 2 + 1) ≤₁ ω ^ (ω ^ 2 + 1) + ω ^ 2 + 4)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaSqAddOne_past_wall :
    intervalCheck ⟨.oadd nOmegaSqAddOne.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaSqAddOne.val 1 (.oadd nTwo.val 1 nFour.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms afterTernary_eq_nextEps_iter
#print axioms iSup_afterTernary_eq_nextEpsLimit
#print axioms isEpsLimit_nBase
#print axioms nextEpsLimit_phiOmega00_le_nBase_one
#print axioms nextEpsLimit_nBase_le_succ
#print axioms nextEpsLimit_mono
#print axioms nextEpsLimit_lt_nativeChainIndex_one
#print axioms stops_and_band_closed_nextEpsLimit_phiOmega00
#print axioms stops_and_band_closed_nBase
#print axioms stops_and_band_closed_nextEpsLimit_nBase
#print axioms stops_profile_of_eps_le_nBase
#print axioms stops_profile_BHO_of_BHO_le_H
#print axioms stops_BHO_nextEps_equivalences_of_BHO_le_H
#print axioms nativeChainIndex_one_eq_BHO_iff_le_and_not_stops_nextEps
#print axioms stops_and_rich_BHO_trichotomy
#print axioms chainValue_three_lt_BHO_implies_late_native_surplus
#print axioms stops_BHO_nextEps_of_BHO_le_implies_late_wilken_deficit
#print axioms stops_BHO_and_not_nextEps_iff_cut_interleaving
#print axioms stops_at_BHO_and_nextEps_jump_of_unbounded_matching_landmarks
#print axioms r1calc_endpoint_omegaPowOmegaSq
#print axioms r1calc_interval_omegaPowOmegaSq_at_wall
#print axioms r1calc_interval_omegaPowOmegaSq_past_wall
#print axioms r1calc_endpoint_omegaPowOmegaSqAddOne
#print axioms r1calc_interval_omegaPowOmegaSqAddOne_at_wall
#print axioms r1calc_interval_omegaPowOmegaSqAddOne_past_wall

end LogicUnity.CrossRepo.HeightStopsFanTowerBHOBridge
