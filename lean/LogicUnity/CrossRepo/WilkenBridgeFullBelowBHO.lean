import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRelativeChi
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.HeightStopsFanTowerBHOBridge
import R1Calculator

/-!
# WILKEN-BRIDGE & HEIGHT: Unconditional Native `μ` Lower Bound Below and At `BHO`,
Unconditional `nativeChainIndex 1 ≤ BHO`, and Unconditional `HEIGHT Rich` for 3-Chains

Proves unconditionally for every `R : Rows` with `presents (· ≤ 2) false R`:
1. **`muBase_le_muVal_below_BHO`**: for every epsilon `a < towerID 1` (`BHO = thetaSup stdΩ 2 0`)
   with `a ≤ nativeChainIndex 1`, `muBase 1 a ≤ muVal R a`.
2. **`muBase_le_muVal_at_BHO`**: if `towerID 1 ≤ nativeChainIndex 1`, then
   `nextEps (towerID 1) = muBase 1 (towerID 1) ≤ muVal R (towerID 1)`.
3. **`nativeChainIndex_one_le_BHO`**: unconditionally `nativeChainIndex 1 ≤ towerID 1`
   (eliminating the `BHO < H` branch of `stops_and_rich_BHO_trichotomy`).
4. **`chainValue_three_lt_thetaSup_three`**: unconditionally
   `chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`
   (closing `HEIGHT (Rich)` for 3-chains unconditionally in ZFC).
5. **`BHO_dichotomy`**: collapses `HeightStopsFanTowerBHOBridge.stops_and_rich_BHO_trichotomy`
   to the exact 2-case dichotomy `H = BHO` vs `H < BHO`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO

open Ordinal Order OriginalProblems.Patterns Proofs.N61 Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnCarlsonRow2Recurrence (muVal omega0_le_muVal)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A
  towerID_eq_thetaSup towerID_lt_W)
open DotWilkenHeightTowerDescent (nest_epsilon_generic iota_nest_shift_rel)
open NativeMuFirstLevel (nativeChainIndex_one_isLeast_mu chainValue_three)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage
open DotWilkenBridgeEpsilonHullCharts DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeEpsilonHullWalls
open DotWilkenBridgeRelativeWallAdd (relativeWallIndex)
open DotWilkenBridgeGridCoordinates (SuccGrid)
open DotWilkenBridgeNativeRelativeChi (native_relative_wall_ge_index relativeWall_succGrid_iff_chi)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open WilkenBridgeGeneralRoomClimbing (strict_at_succ_code_of_normal_fixed
  strict_at_limit_code_of_normal_fixed strict_step_to_succ_opow)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightRichWilkenMuTowerExact (thetaSup_baseΩ_one_eq_nextEps nest_baseΩ_one_eq_nextEps
  muBase_one_towerID_one arg0_lt_nest_of_lt_towerID muBase_one_lt_nextEps_of_lt_towerID_one
  nextEps_towerID_one_mul_lt_thetaSup_three
  chainValue_three_lt_thetaSup_three_of_muBase_le_muVal_at_BHO)
open HeightStopsFanTowerBHOBridge (stops_and_rich_BHO_trichotomy)
open HeightTowerLocChains (thetaSup_eq_thetaLim_nest thetaSup_isTheta0 isEps_thetaSup
  nest_lt_thetaLimSup thetaSup_lt_oneInf)
open RoadmapHeight (Stops)
open RnChainVeblenCube (chainValue)

noncomputable section
set_option maxHeartbeats 200000

local notation "Ω₁" => stdΩ 1

/-! ### Section 1: `SuccGrid`, `chi` under base multiplication, and unconditional limit room-climbing -/

theorem strict_of_le_of_succGrid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e : O} (aA : a < A) (E : (ω : O) ^ a = a) (L : IsSuccLimit e)
    (hle : (ω : O) ^ e ≤ muVal R a)
    (hsg : SuccGrid a (relativeWallIndex a (a * e))) :
    (ω : O) ^ e < muVal R a :=
  lt_of_le_of_ne hle fun heq =>
    terminal_limit_no_successor_grid hR aA E L heq hsg

theorem step_of_le_of_succGrid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e : O} (aA : a < A) (E : (ω : O) ^ a = a) (L : IsSuccLimit e)
    (hle : (ω : O) ^ e ≤ muVal R a)
    (hsg : SuccGrid a (relativeWallIndex a (a * e))) :
    (ω : O) ^ (e + 1) ≤ muVal R a :=
  strict_step_to_succ_opow hR aA E (strict_of_le_of_succGrid hR aA E L hle hsg)

theorem nextEps_lt_baseΩ_one {a : O} (E : IsEps a) : nextEps a < baseΩ a 1 := by
  rw [← thetaSup_baseΩ_one_eq_nextEps E]
  exact thetaSup_lt (baseLadder (.inr E : IsE1 a)) (Nat.succ_pos 0)

theorem chi_mul_base_of_limit {a x : O} (E : IsEps a)
    (hx0 : 0 < x) (hx_lt : x < nextEps a) (hxL : IsSuccLimit x) :
    chi (baseΩ a) (a * x) = chi (baseΩ a) x := by
  have hM := baseLadder (.inr E : IsE1 a)
  have hE0 : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact E
  have hne : x ≠ 0 := hx0.ne'
  have hte_eq : (ω : O) ^ logend x = (lastSplit x).2 := opow_logend hne
  have hsplit : (lastSplit x).1 + (lastSplit x).2 = x := (lastSplit_spec hne).1.symm
  have hlog_ne : logend x ≠ 0 := by
    intro h0
    have hlast1 : (lastSplit x).2 = 1 := ((logend_eq_zero_iff).1 h0).resolve_left hne
    set p := (lastSplit x).1
    have hsplit1 : p + 1 = x := by rw [← hlast1, hsplit]
    have hlt : p < x := by rw [← hsplit1]; exact lt_add_one p
    exact (hxL.add_one_lt hlt).ne hsplit1
  have hmul : a * x = a * (lastSplit x).1 + (ω : O) ^ (a + logend x) := by
    conv_lhs => rw [← hsplit]
    rw [mul_add, ← hte_eq, opow_add, E]
  have hlog_le : logend x ≤ x := logend_le_self x
  have hne_lt1 : nextEps a < baseΩ a 1 := nextEps_lt_baseΩ_one E
  have hae_lt : a + logend x < baseΩ a 1 :=
    (principal_of_eps (nextEps_isEps a) (lt_nextEps a) (hlog_le.trans_lt hx_lt)).trans hne_lt1
  have hlog_lt1 : logend x < baseΩ a 1 := (hlog_le.trans_lt hx_lt).trans hne_lt1
  rw [hmul, chi_add hM (a * (lastSplit x).1) (opow_pos (a + logend x) omega0_pos).ne',
    chi_opow hM hE0 hae_lt, chi_add hM a hlog_ne, ← chi_opow hM hE0 hlog_lt1, hte_eq]
  have hspec := lastSplit_spec hne
  have htE : tEnd x = (lastSplit x).2 := by
    have h1 := tEnd_add (lastSplit x).1 hspec.2.2.1
    rw [hsplit] at h1
    rw [h1, tEnd_of_principal hspec.2.1 hspec.2.2.1]
  rw [← htE, ← chi_tEnd hM hne]

/-- Unconditional limit-exponent room-climbing: removes the `no_succ` side condition
from `strict_at_limit_code_of_normal_fixed` by combining `terminal_limit_no_successor_grid`
with `linked_successor_grid`. -/
theorem strict_at_any_limit_code_of_normal_fixed {R : Rows} (hR : presents (· ≤ 2) false R)
    (F : O → O) (FN : IsNormal F) (FE : ∀ i, (ω : O) ^ F i = F i)
    {k : O} (Ek : (ω : O) ^ k = k) (k1 : 1 < k) (kF : ∀ i, k < F i)
    (t_e t_ξ : Code)
    (teF : ∀ i, Fits (F i) k t_e)
    (tξF : ∀ i, Fits (F i) k t_ξ)
    (tξ_eq : ∀ b, (ω : O) ^ b = b → k ≤ b → atBase b t_ξ = (ω : O) ^ (atBase b t_e))
    (te_lim : ∀ b, (ω : O) ^ b = b → k ≤ b → IsSuccLimit (atBase b t_e))
    (FH : ∀ i, F i ≤ nativeChainIndex 1 → atBase (F i) t_ξ ≤ muVal R (F i))
    {a : O} (fix : F a = a) (ah : a ≤ nativeChainIndex 1) :
    atBase a t_ξ < muVal R a := by
  have Ea : (ω : O) ^ a = a := by simpa only [fix] using FE a
  have ka : k < a := by simpa only [fix] using kF a
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have H : (ω : O) ^ (atBase a t_e) ≤ muVal R a := by
    rw [← tξ_eq a Ea ka.le]
    simpa only [fix] using FH a (fix.trans_le ah)
  by_cases hsg : SuccGrid a (relativeWallIndex a (a * atBase a t_e))
  · rw [tξ_eq a Ea ka.le]
    exact strict_of_le_of_succGrid hR aA Ea (te_lim a Ea ka.le) H hsg
  · refine strict_at_limit_code_of_normal_fixed hR F FN FE k1 kF t_e t_ξ teF tξF
      tξ_eq te_lim ?_ FH fix ah
    intro b Eb kb hsg_b
    apply hsg
    let S : Setup a b k := ⟨Ea, Eb, Ek, ka.le, kb⟩
    have hte_a : Fits a k t_e := by simpa only [fix] using teF a
    have Le : Linked a b k (atBase a t_e) (atBase b t_e) := ⟨t_e, hte_a, rfl, rfl⟩
    have Lw : Linked a b k (relativeWallIndex a (a * atBase a t_e))
        (relativeWallIndex b (b * atBase b t_e)) :=
      linked_wall S (linked_mul_mark S Le)
    have hmul_lt : a * atBase a t_e < nextEps a := by
      have Saa : Setup a a k := ⟨Ea, Ea, Ek, ka.le, ka.le⟩
      exact (linked_lt_next Saa (linked_mul_mark Saa ⟨t_e, hte_a, rfl, rfl⟩)).1
    have hpos_a : 0 < relativeWallIndex a (a * atBase a t_e) := by
      have ha0 : 0 < a := zero_lt_one.trans (k1.trans ka)
      have he0 : 0 < atBase a t_e := (te_lim a Ea ka.le).bot_lt
      exact (mul_pos ha0 he0).trans_le (native_relative_wall_ge_index Ea hmul_lt)
    exact (linked_successor_grid S Lw hpos_a).2 hsg_b

/-! ### Section 2: Uniform `Code` operations, `iotaT` realization, `chi` invariance, and `IT_mulOmega` -/

theorem uniform_opow {k : O} (Ek : (ω : O) ^ k = k) {t : Code} (ht : Fits k k t) :
    ∃ v : Code, Fits k k v ∧
      ∀ b, (ω : O) ^ b = b → k ≤ b → atBase b v = (ω : O) ^ (atBase b t) := by
  let Skk : Setup k k k := ⟨Ek, Ek, Ek, le_rfl, le_rfl⟩
  obtain ⟨v, hv, hvk, _⟩ := linked_opow Skk ⟨t, ht, rfl, rfl⟩
  refine ⟨v, hv, fun b Eb kb => ?_⟩
  let Skb : Setup k b k := ⟨Ek, Eb, Ek, le_rfl, kb⟩
  have h1 : Linked k b k ((ω : O) ^ atBase k t) ((ω : O) ^ atBase b t) :=
    linked_opow Skb ⟨t, ht, rfl, rfl⟩
  have h2 : Linked k b k (atBase k v) (atBase b v) := ⟨v, hv, rfl, rfl⟩
  exact (linked_eq Skb h2 h1).1 hvk

theorem uniform_add {k : O} (Ek : (ω : O) ^ k = k) {t u : Code}
    (ht : Fits k k t) (hu : Fits k k u) :
    ∃ v : Code, Fits k k v ∧
      ∀ b, (ω : O) ^ b = b → k ≤ b → atBase b v = atBase b t + atBase b u := by
  let Skk : Setup k k k := ⟨Ek, Ek, Ek, le_rfl, le_rfl⟩
  obtain ⟨v, hv, hvk, _⟩ := linked_add Skk ⟨t, ht, rfl, rfl⟩ ⟨u, hu, rfl, rfl⟩
  refine ⟨v, hv, fun b Eb kb => ?_⟩
  let Skb : Setup k b k := ⟨Ek, Eb, Ek, le_rfl, kb⟩
  have h1 : Linked k b k (atBase k t + atBase k u) (atBase b t + atBase b u) :=
    linked_add Skb ⟨t, ht, rfl, rfl⟩ ⟨u, hu, rfl, rfl⟩
  have h2 : Linked k b k (atBase k v) (atBase b v) := ⟨v, hv, rfl, rfl⟩
  exact (linked_eq Skb h2 h1).1 hvk

theorem thetaLim_baseΩ_zero_of_lt_nextEps {b η : O} (Eb : IsEps b) (hη : η < nextEps b) :
    thetaLim (baseΩ b) 0 η = (ω : O) ^ (b + η) := by
  have hM := baseLadder (.inr Eb : IsE1 b)
  have hE0 : (ω : O) ^ baseΩ b 0 = baseΩ b 0 := by rw [baseΩ_zero]; exact Eb
  have hη1 : η < baseΩ b 1 := hη.trans (nextEps_lt_baseΩ_one Eb)
  rw [thetaLim_zero_eq_opow hM η hη1]
  have hlog : log ω (baseΩ b 0) = b := by
    rw [log_Omega0_eps hE0, baseΩ_zero]
  rw [hlog, expoT_of_not_tail]
  rintro ⟨δ, n, hδ, hbδ, hδη⟩
  rw [Eb] at hbδ
  have hle : δ ≤ η := hδη.symm ▸ le_self_add
  exact (nextEps_le_of_lt_eps hbδ hδ).not_gt (hle.trans_lt hη)

/-- Uniform `EpsilonHull.Code` realization of `iotaT stdΩ (baseΩ b)` for every `y`
whose image at `k` lies below `nextEps k`. -/
theorem exists_code_of_IT {k : O} (Ek : IsEps k) (hkW : k < oneInf stdΩ)
    {n : ℕ} {y yk : O} (hIT : IT stdΩ (baseΩ k) n y yk) (hyk : yk < nextEps k) :
    ∃ t : Code, Fits k k t ∧
      ∀ b, IsEps b → k ≤ b → b < oneInf stdΩ →
        atBase b t = iotaT stdΩ (baseΩ b) y := by
  have hk0 : 0 < k := zero_lt_one.trans (one_lt_of_eps Ek)
  have hMk := baseLadder (.inr Ek : IsE1 k)
  have hki : baseΩ k 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hkW
  induction hIT with
  | @par ξ hξ =>
    have hξk : ξ < k := by simpa only [baseΩ_zero] using hξ
    refine ⟨Code.low ξ, Fits.low hξk, fun b Eb kb hbW => ?_⟩
    have hMb := baseLadder (.inr Eb : IsE1 b)
    have hbi : baseΩ b 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hbW
    have hξb : ξ < baseΩ b 0 := by rw [baseΩ_zero]; exact hξk.trans_le kb
    exact (iotaT_eq stdLadder hMb hbi (IT.par hξb)).symm
  | @add _ _ x q x' q' _ _ _ _ _ hx hqIT _ ihx ihq =>
    have hx'_lt : x' < nextEps k := lt_of_le_of_lt le_self_add hyk
    have hq'_lt : q' < nextEps k := lt_of_le_of_lt le_add_self hyk
    obtain ⟨tx, htx, hx_eq⟩ := ihx hx'_lt
    obtain ⟨tq, htq, hq_eq⟩ := ihq hq'_lt
    obtain ⟨tv, htv, hv_eq⟩ := uniform_add Ek htx htq
    refine ⟨tv, htv, fun b Eb kb hbW => ?_⟩
    have hMb := baseLadder (.inr Eb : IsE1 b)
    have hbi : baseΩ b 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hbW
    have hblo : stdΩ 0 ≤ baseΩ b 0 := by
      rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Eb).le
    have hx_tr_k : TRestr stdΩ k x := by simpa only [baseΩ_zero] using hx.tsub stdLadder hMk hki
    have hq_tr_k : TRestr stdΩ k q := by simpa only [baseΩ_zero] using hqIT.tsub stdLadder hMk hki
    have hx_tr_b : TRestr stdΩ (baseΩ b 0) x :=
      ⟨hx_tr_k.1, hx_tr_k.2.trans_le (by rw [baseΩ_zero]; exact kb)⟩
    have hq_tr_b : TRestr stdΩ (baseΩ b 0) q :=
      ⟨hq_tr_k.1, hq_tr_k.2.trans_le (by rw [baseΩ_zero]; exact kb)⟩
    rw [hv_eq b Eb kb, hx_eq b Eb kb hbW, hq_eq b Eb kb hbW,
      ← iotaT_add stdLadder hMb hbi hblo hx_tr_b hq_tr_b]
  | @theta n j ξ ξ' hξ hξIT ihξ =>
    cases j with
    | zero =>
      have hξ'_lt : ξ' < nextEps k := by
        by_contra! hge
        have hpow : nextEps k ≤ (ω : O) ^ ξ' := by
          rw [← nextEps_isEps k]
          exact opow_le_opow_right omega0_pos hge
        rcases lt_or_ge ξ' (baseΩ k 1) with hlt1 | hge1
        · exact (hpow.trans (opow_le_thetaLim hMk hlt1)).not_gt hyk
        · have hdom : ξ' < thetaLimSup (baseΩ k) 1 := IT.dom stdLadder hMk hki hξIT hξ
          obtain ⟨heps, hgt⟩ := (thetaLim_epsilon_iff hMk hdom).2 hge1
          rw [baseΩ_zero] at hgt
          exact (nextEps_le_of_lt_eps hgt heps).not_gt hyk
      obtain ⟨tξ, htξ, hξ_eq⟩ := ihξ hξ'_lt
      obtain ⟨tadd, htadd, hadd_eq⟩ := uniform_add Ek Fits.mark htξ
      obtain ⟨tpow, htpow, hpow_eq⟩ := uniform_opow Ek htadd
      refine ⟨tpow, htpow, fun b Eb kb hbW => ?_⟩
      have hMb := baseLadder (.inr Eb : IsE1 b)
      have hbi : baseΩ b 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hbW
      have hblo : stdΩ 0 ≤ baseΩ b 0 := by
        rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Eb).le
      have hξ_tr_k : TRestr stdΩ k ξ := by simpa only [baseΩ_zero] using hξIT.tsub stdLadder hMk hki
      have hξ_tr_b : TRestr stdΩ (baseΩ b 0) ξ :=
        ⟨hξ_tr_k.1, hξ_tr_k.2.trans_le (by rw [baseΩ_zero]; exact kb)⟩
      obtain ⟨nb, ξb, hITb⟩ := IT.total stdLadder hMb hbi hblo hξ_tr_b
      have hξb_eq : ξb = atBase b tξ := by
        rw [hξ_eq b Eb kb hbW, iotaT_eq stdLadder hMb hbi hITb]
      have hξb_lt : atBase b tξ < nextEps b := by
        let Sbb : Setup b b k := ⟨Eb, Eb, Ek, kb, kb⟩
        exact (linked_lt_next Sbb ⟨tξ, moves Ek Eb hk0 le_rfl kb htξ, rfl, rfl⟩).1
      rw [hpow_eq b Eb kb, hadd_eq b Eb kb]
      change (ω : O) ^ (b + atBase b tξ) = _
      rw [← thetaLim_baseΩ_zero_of_lt_nextEps Eb hξb_lt, ← hξb_eq]
      exact (iotaT_eq stdLadder hMb hbi (IT.theta hξ hITb)).symm
    | succ j' =>
      exfalso
      have h1 : baseΩ k 1 ≤ baseΩ k (j' + 1) := by
        clear hξ hyk ihξ hξIT
        induction j' with
        | zero => exact le_rfl
        | succ m ihm => exact ihm.trans (hMk.lt_succ (m + 1)).le
      have h2 : baseΩ k (j' + 1) ≤ thetaLim (baseΩ k) (j' + 1) ξ' :=
        Omega_le_thetaLim hMk (j' + 1) ξ'
      exact (nextEps_lt_baseΩ_one Ek).not_ge (h1.trans (h2.trans hyk.le))

/-- `chi (baseΩ b) (atBase b t)` is independent of the epsilon base `b ≥ k`. -/
theorem chi_atBase_invar {k b : O} (Ek : IsEps k) (Eb : IsEps b) (kb : k ≤ b)
    {t : Code} (ht : Fits k k t) :
    chi (baseΩ b) (atBase b t) = chi (baseΩ k) (atBase k t) := by
  have hk0 : 0 < k := zero_lt_one.trans (one_lt_of_eps Ek)
  have hMk := baseLadder (.inr Ek : IsE1 k)
  have hMb := baseLadder (.inr Eb : IsE1 b)
  have hEk0 : (ω : O) ^ baseΩ k 0 = baseΩ k 0 := by rw [baseΩ_zero]; exact Ek
  have hEb0 : (ω : O) ^ baseΩ b 0 = baseΩ b 0 := by rw [baseΩ_zero]; exact Eb
  let Skb : Setup k b k := ⟨Ek, Eb, Ek, le_rfl, kb⟩
  induction ht with
  | @low c h =>
    have h1 : c < baseΩ k 0 := by rw [baseΩ_zero]; exact h
    have h2 : c < baseΩ b 0 := by rw [baseΩ_zero]; exact h.trans_le kb
    simp only [atBase, chi_of_lt h1, chi_of_lt h2]
  | mark =>
    simp only [atBase]
    have h1 : chi (baseΩ b) (baseΩ b 0) = 1 := chi_Omega0
    have h2 : chi (baseΩ k) (baseΩ k 0) = 1 := chi_Omega0
    simpa only [baseΩ_zero] using h1.trans h2.symm
  | @cons l r hl hr _ _ ihl ihr =>
    simp only [atBase]
    by_cases hr0 : atBase k r = 0
    · have hr0b : atBase b r = 0 := by
        have Lr : Linked k b k (atBase k r) (atBase b r) := ⟨r, hr, rfl, rfl⟩
        exact ((linked_eq Skb Lr (linked_const hk0)).1 hr0)
      rw [hr0, hr0b, add_zero, add_zero]
      have hlk : atBase k l < baseΩ k 1 :=
        (linked_lt_next ⟨Ek, Ek, Ek, le_rfl, le_rfl⟩ ⟨l, hl, rfl, rfl⟩).1.trans
          (nextEps_lt_baseΩ_one Ek)
      have hlb : atBase b l < baseΩ b 1 :=
        (linked_lt_next Skb ⟨l, hl, rfl, rfl⟩).2.trans (nextEps_lt_baseΩ_one Eb)
      rw [chi_opow hMb hEb0 hlb, chi_opow hMk hEk0 hlk, ihl]
    · have hr0b : atBase b r ≠ 0 := by
        intro h
        have Lr : Linked k b k (atBase k r) (atBase b r) := ⟨r, hr, rfl, rfl⟩
        exact hr0 ((linked_eq Skb Lr (linked_const hk0)).2 h)
      rw [chi_add hMb ((ω : O) ^ atBase b l) hr0b, chi_add hMk ((ω : O) ^ atBase k l) hr0, ihr]

/-! ### Section 2b: `IT_mulOmega` (converse of `IT.divideOmega`) -/

private theorem lowMono_loc {Ω : ℕ → O} (L : Ladder Ω) {m : ℕ} {x y : O}
    (h : x < y) (hy : y < Ω (m + 1)) :
    thetaLim Ω m x < thetaLim Ω m y := by
  obtain ⟨k, hk, hky⟩ := lt_thetaLimSup_iff.mp (hy.trans (Omega_lt_thetaLimSup L m))
  rw [thetaLim_eq L hk (h.trans hky), thetaLim_eq L hk hky]
  exact theta_strictMono_low (by omega) L h hy

private theorem lowPower_loc {Ω : ℕ → O} (L : Ladder Ω) {m : ℕ} (e : (ω : O) ^ Ω m = Ω m)
    {x : O} (hx : x < Ω m * ω) : thetaLim Ω m x = (ω : O) ^ (Ω m + x) := by
  have bound := mu_mul_closed (mu_eps_succ L m) (L.lt_succ m) (omega0_lt_Omega_succ L)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have xl := hx.trans bound
    have xd := xl.trans (Omega_lt_thetaLimSup L m)
    have lo := Omega_le_thetaLim L m x
    have tp := thetaLim_principal L m x
    obtain ⟨b, hb⟩ := principal_eq_opow tp (thetaLim_pos L m x).ne'
    have ble : Ω m ≤ b := (opow_le_opow_iff_right one_lt_omega0).mp (by rw [e, hb]; exact lo)
    apply le_antisymm
    · by_contra! h
      have ht : thetaLim Ω m x < thetaLimSup Ω m := by
        have w := (one_lt_of_opow_self e).trans (L.lt_succ m)
        obtain ⟨k, hk, h1⟩ := lt_thetaLimSup_iff.mp (w.trans (Omega_lt_thetaLimSup L m))
        have hw : Ω m * ω < thetaLimSup Ω m := by
          rw [← theta_one (show m < k by omega) L, ← thetaLim_eq L hk h1]
          exact (TLim_iff_lt L (thetaLim_lt L (w.trans (Omega_lt_thetaLimSup L m)))).mp
            (.high le_rfl (w.trans (L.lt_succ _)) (.lowΩ (one_lt_of_opow_self e)))
        exact (TLim_iff_lt L (thetaLim_lt L xd)).mp (.high le_rfl (xl.trans (L.lt_succ _))
          ((TLim_iff_lt L xl).mpr (hx.trans hw)))
      have hp := isPrincipal_add_omega0_opow (Ω m + x)
      have hl : Ω m ≤ (ω : O) ^ (Ω m + x) := e.ge.trans (opow_le_opow_right omega0_pos le_self_add)
      obtain ⟨a, ⟨ad, _, ha⟩, _⟩ := TLim_principal_unique L
        ((TLim_iff_lt L (h.trans (thetaLim_lt L xd))).mpr (h.trans ht)) hp hl (h.trans (thetaLim_lt L xd))
      have al : a < Ω (m + 1) := by
        by_contra! g
        obtain ⟨f, g'⟩ := (thetaLim_epsilon_iff L ad).mpr g
        rw [← ha] at f g'
        have r := (opow_le_opow_iff_right one_lt_omega0).mp f.le
        exact (not_lt_of_ge r) (principal_of_eps f g' (hx.trans (mu_mul_closed f g'
          ((omega0_le_of_opow_self e).trans_lt g'))))
      have ax : a < x := by
        rcases lt_trichotomy a x with u | u | u
        · exact u
        · rw [ha, u] at h; exact (lt_irrefl _ h).elim
        · rw [ha] at h; exact (not_lt_of_ge (lowMono_loc L u al).le h).elim
      rw [ih a ax (ax.trans hx)] at ha
      exact (ne_of_gt ((opow_lt_opow_iff_right one_lt_omega0).mpr (add_lt_add_right ax (Ω m)))) ha
    · rw [← hb]
      apply opow_le_opow_right omega0_pos
      by_contra! lt
      have r : b - Ω m < x :=
        (add_lt_add_iff_left (Ω m)).mp (by rw [Ordinal.add_sub_cancel_of_le ble]; exact lt)
      have u := lowMono_loc L r xl
      rw [ih _ r (r.trans hx), Ordinal.add_sub_cancel_of_le ble, hb] at u
      exact lt_irrefl _ u

private theorem absorbs_eps {x y : O} (e : (ω : O) ^ x = x) (h : x * ω ≤ y) : x + y = y := by
  have mw : x < x * ω := by
    simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans (one_lt_of_opow_self e))
  have p := isPrincipal_add_omega0_opow (x + 1)
  rw [opow_add, e, opow_one] at p
  calc
    x + y = x + (x * ω + (y - x * ω)) := by rw [Ordinal.add_sub_cancel_of_le h]
    _ = y := by rw [← add_assoc, p.add_eq_right mw, Ordinal.add_sub_cancel_of_le h]

private theorem highPower_loc {Ω : ℕ → O} (L : Ladder Ω) {m : ℕ} (e : (ω : O) ^ Ω m = Ω m)
    {x : O} (d : x < thetaLimSup Ω (m + 1)) (h : Ω m * ω ≤ x) :
    Ω m * thetaLim Ω m x = thetaLim Ω m x := by
  obtain ⟨b, hb⟩ := principal_eq_opow (thetaLim_principal L m x) (thetaLim_pos L m x).ne'
  have g : Ω m * ω ≤ b := by
    rcases lt_or_ge x (Ω (m + 1)) with l | l
    · exact h.trans ((opow_le_opow_iff_right one_lt_omega0).mp (hb.symm ▸ opow_le_thetaLim L l))
    obtain ⟨f, u⟩ := (thetaLim_epsilon_iff L d).mpr l
    have v := mu_mul_closed f u ((omega0_le_of_opow_self e).trans_lt u)
    exact v.le.trans ((opow_le_opow_iff_right one_lt_omega0).mp (f.trans hb.symm).le)
  have z := congrArg (fun a : O => (ω : O) ^ a) (absorbs_eps e g)
  simpa only [opow_add, e, hb] using z

/-- Exact converse of `IT.divideOmega`: multiplying by `Ω₁` preserves `IT` and multiplies
the image by the base epsilon `a`. -/
theorem IT_mulOmega {a : O} (Ea : IsEps a) (haW : a < oneInf stdΩ)
    {n : ℕ} {q r : O} (t : IT stdΩ (baseΩ a) n q r) :
    ∃ m, IT stdΩ (baseΩ a) m (Ω₁ * q) (a * r) := by
  have hMa := baseLadder (.inr Ea : IsE1 a)
  have hai : baseΩ a 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using haW
  have hΩ1_eps : (ω : O) ^ Ω₁ = Ω₁ := mu_eps_succ stdLadder 0
  have hEa0 : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact Ea
  have hΩ1w : Ω₁ * ω < stdΩ 2 :=
    mu_mul_closed (mu_eps_succ stdLadder 1) (stdLadder.lt_succ 1) (omega0_lt_Omega_succ stdLadder)
  have hitCard : IT stdΩ (baseΩ a) 1 Ω₁ a := by
    have := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0)
      ((stdLadder.pos 2).trans (Omega_lt_thetaLimSup stdLadder 1)) (IT.zero hMa)
    simpa only [thetaLim_zero stdLadder, thetaLim_zero hMa, baseΩ_zero] using this
  have hitCardW : IT stdΩ (baseΩ a) 1 (Ω₁ * ω) (a * ω) := by
    have h1 : (1 : O) < Ω₁ := one_lt_of_opow_self hΩ1_eps
    have h1a : (1 : O) < baseΩ a 0 := by rw [baseΩ_zero]; exact one_lt_of_eps Ea
    have ht := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0)
      ((h1.trans (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1)) (IT.par h1a)
    have hmw1 : (1 : O) < Ω₁ * ω :=
      h1.trans (by simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans h1))
    have hmwa : (1 : O) < baseΩ a 0 * ω :=
      h1a.trans (by simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans h1a))
    rw [lowPower_loc stdLadder hΩ1_eps hmw1, lowPower_loc hMa hEa0 hmwa,
      opow_add, opow_add, opow_one, hΩ1_eps, hEa0, baseΩ_zero] at ht
    exact ht
  induction t with
  | @par ξ hξ =>
    have hξa : ξ < a := by simpa only [baseΩ_zero] using hξ
    clear hξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      by_cases h0 : ξ = 0
      · subst h0; exact ⟨0, by simpa using IT.zero hMa⟩
      have hspec := lastSplit_spec h0
      have hsplit : (lastSplit ξ).1 + (lastSplit ξ).2 = ξ := hspec.1.symm
      have hp_lt : (lastSplit ξ).1 < ξ := by
        conv_rhs => rw [← hsplit]
        exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hspec.2.2.1)
      obtain ⟨m1, ht1⟩ := ih _ hp_lt (hp_lt.trans hξa)
      have he_eq : (ω : O) ^ logend ξ = (lastSplit ξ).2 := opow_logend h0
      have hlog_lt : logend ξ < a := (logend_le_self ξ).trans_lt hξa
      have hlog_lt_a0 : logend ξ < baseΩ a 0 := by rw [baseΩ_zero]; exact hlog_lt
      have hlog_lt_Ω1 : logend ξ < Ω₁ := hlog_lt.trans (haW.trans (oneInf_lt stdLadder))
      have hΩ1_lt_w : Ω₁ < Ω₁ * ω := by
        simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans (one_lt_of_opow_self hΩ1_eps))
      have ha0_lt_w : baseΩ a 0 < baseΩ a 0 * ω := by
        simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans (one_lt_of_opow_self hEa0))
      have hlog_lt_Ω1w : logend ξ < Ω₁ * ω := hlog_lt_Ω1.trans hΩ1_lt_w
      have hlog_lt_aw : logend ξ < baseΩ a 0 * ω := hlog_lt_a0.trans ha0_lt_w
      have ht2 : IT stdΩ (baseΩ a) 1 (Ω₁ * (lastSplit ξ).2) (a * (lastSplit ξ).2) := by
        have hdom : logend ξ < thetaLimSup stdΩ 2 :=
          (hlog_lt_Ω1.trans (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1)
        have ht := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0) hdom (IT.par hlog_lt_a0)
        rw [lowPower_loc stdLadder hΩ1_eps hlog_lt_Ω1w, lowPower_loc hMa hEa0 hlog_lt_aw,
          opow_add, opow_add, hΩ1_eps, hEa0, baseΩ_zero, he_eq] at ht
        exact ht
      obtain ⟨m, hm⟩ := IT.add_dom stdLadder hMa hai _ ht1 ht2
      exact ⟨m, by rw [← hsplit, mul_add, mul_add]; exact hm⟩
  | @add _ _ x q x' q' _ _ _ _ _ _ _ _ ihx ihq =>
    obtain ⟨m1, h1⟩ := ihx
    obtain ⟨m2, h2⟩ := ihq
    obtain ⟨m, hm⟩ := IT.add_dom stdLadder hMa hai _ h1 h2
    exact ⟨m, by rw [mul_add, mul_add]; exact hm⟩
  | @theta n j ξ ξ' hξ hξIT _ =>
    cases j with
    | zero =>
      rcases lt_or_ge ξ (Ω₁ * ω) with hlt | hge
      · have hlt' : ξ' < a * ω := (IT.lt_iff stdLadder hMa hai hξIT hitCardW).1 hlt
        have hlt'_a0 : ξ' < baseΩ a 0 * ω := by rw [baseΩ_zero]; exact hlt'
        obtain ⟨madd, hadd⟩ := IT.add_dom stdLadder hMa hai _ hitCard hξIT
        have hΩ1_lt_w : Ω₁ < Ω₁ * ω := by
          simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans (one_lt_of_opow_self hΩ1_eps))
        have ha0_lt_w : baseΩ a 0 < baseΩ a 0 * ω := by
          simpa using mul_lt_mul_of_pos_left one_lt_omega0 (zero_lt_one.trans (one_lt_of_opow_self hEa0))
        have hsum_lt : Ω₁ + ξ < Ω₁ * ω := by
          have hp := isPrincipal_add_omega0_opow (Ω₁ + 1)
          rw [opow_add, hΩ1_eps, opow_one] at hp
          exact hp hΩ1_lt_w hlt
        have hsum'_lt : baseΩ a 0 + ξ' < baseΩ a 0 * ω := by
          have hp := isPrincipal_add_omega0_opow (baseΩ a 0 + 1)
          rw [opow_add, hEa0, opow_one] at hp
          exact hp ha0_lt_w hlt'_a0
        have hdom : Ω₁ + ξ < thetaLimSup stdΩ 2 :=
          (hsum_lt.trans hΩ1w).trans (Omega_lt_thetaLimSup stdLadder 1)
        refine ⟨madd + 1, ?_⟩
        have ht := IT.theta (Ω := stdΩ) (Ωα := baseΩ a) (k := 0) hdom hadd
        have hsum'_a : a + ξ' < baseΩ a 0 * ω := by rw [baseΩ_zero]; simpa only [baseΩ_zero] using hsum'_lt
        rw [lowPower_loc stdLadder hΩ1_eps hsum_lt, lowPower_loc hMa hEa0 hsum'_a] at ht
        rw [opow_add, hΩ1_eps] at ht
        rw [show (ω : O) ^ (baseΩ a 0 + (a + ξ')) = a * (ω : O) ^ (a + ξ') by
          rw [opow_add, hEa0, baseΩ_zero]] at ht
        change IT stdΩ (baseΩ a) (madd + 1) (Ω₁ * thetaLim stdΩ 1 ξ) (a * thetaLim (baseΩ a) 0 ξ')
        rw [lowPower_loc stdLadder hΩ1_eps hlt, lowPower_loc hMa hEa0 hlt'_a0]
        simpa only [baseΩ_zero] using ht
      · have hge' : baseΩ a 0 * ω ≤ ξ' := by
          rw [baseΩ_zero]
          exact (IT.le_iff stdLadder hMa hai hitCardW hξIT).1 hge
        have hdom' : ξ' < thetaLimSup (baseΩ a) 1 := IT.dom stdLadder hMa hai hξIT hξ
        have h1 := highPower_loc stdLadder hΩ1_eps hξ hge
        have h2 := highPower_loc hMa hEa0 hdom' hge'
        rw [baseΩ_zero] at h2
        rw [h1, h2]
        exact ⟨n + 1, IT.theta hξ hξIT⟩
    | succ j' =>
      have hge1 : stdΩ 2 ≤ thetaLim stdΩ (j' + 2) ξ := by
        have hm : stdΩ 2 ≤ stdΩ (j' + 2) := by
          clear hξ hξIT
          induction j' with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (stdLadder.lt_succ (m + 2)).le
        exact hm.trans (Omega_le_thetaLim stdLadder (j' + 2) ξ)
      have hge2 : baseΩ a 1 ≤ thetaLim (baseΩ a) (j' + 1) ξ' := by
        have hm : baseΩ a 1 ≤ baseΩ a (j' + 1) := by
          clear hξ hξIT hge1
          induction j' with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (hMa.lt_succ (m + 1)).le
        exact hm.trans (Omega_le_thetaLim hMa (j' + 1) ξ')
      have h1 : Ω₁ * thetaLim stdΩ (j' + 2) ξ = thetaLim stdΩ (j' + 2) ξ := by
        obtain ⟨b, hb⟩ := principal_eq_opow (thetaLim_principal stdLadder (j' + 2) ξ)
          (thetaLim_pos stdLadder (j' + 2) ξ).ne'
        have hbge : Ω₁ * ω ≤ b := by
          have : (ω : O) ^ (stdΩ 2) ≤ (ω : O) ^ b := by
            rw [mu_eps_succ stdLadder 1, hb]; exact hge1
          exact hΩ1w.le.trans ((opow_le_opow_iff_right one_lt_omega0).1 this)
        have z := congrArg (fun u : O => (ω : O) ^ u) (absorbs_eps hΩ1_eps hbge)
        rw [opow_add, hΩ1_eps, hb] at z
        exact z
      have h2 : a * thetaLim (baseΩ a) (j' + 1) ξ' = thetaLim (baseΩ a) (j' + 1) ξ' := by
        obtain ⟨b, hb⟩ := principal_eq_opow (thetaLim_principal hMa (j' + 1) ξ')
          (thetaLim_pos hMa (j' + 1) ξ').ne'
        have ha1_eps : (ω : O) ^ baseΩ a 1 = baseΩ a 1 := mu_eps_succ hMa 0
        have haw : a * ω < baseΩ a 1 := by
          have hlt0 : a < baseΩ a 1 := by rw [← baseΩ_zero (τ := a)]; exact hMa.lt_succ 0
          exact mu_mul_closed ha1_eps hlt0 (omega0_lt_Omega_succ hMa)
        have hbge : a * ω ≤ b := by
          have : (ω : O) ^ baseΩ a 1 ≤ (ω : O) ^ b := by
            rw [ha1_eps, hb]; exact hge2
          exact haw.le.trans ((opow_le_opow_iff_right one_lt_omega0).1 this)
        have z := congrArg (fun u : O => (ω : O) ^ u) (absorbs_eps Ea hbge)
        rw [opow_add, Ea, hb] at z
        exact z
      rw [h1, h2]
      exact ⟨n + 1, IT.theta hξ hξIT⟩

/-! ### Section 3: Truncated Normal Epsilon Enumeration `F_trunc` -/

/-- Closed unbounded set of epsilon numbers above `k` that either lie `≤ a` with `argD ≥ Ω₁ * q`
(when `< towerID 1`) or lie strictly above `nativeChainIndex 1`. -/
def S_trunc (q k a : O) : Set O :=
  {x : O | k < x ∧ IsEps x ∧
    ((x ≤ a ∧ (x < towerID 1 → Ω₁ * q ≤ argD stdΩ x)) ∨ nativeChainIndex 1 < x)}

theorem S_trunc_unbounded (q k a : O) : ¬ BddAbove (S_trunc q k a) := by
  rintro ⟨M, hM⟩
  let y := nextEps (max (max M k) (nativeChainIndex 1))
  have hy_eps : IsEps y := nextEps_isEps _
  have hy_gt : max (max M k) (nativeChainIndex 1) < y := lt_nextEps _
  have hy_M : M < y := (le_max_left M k).trans_lt ((le_max_left _ _).trans_lt hy_gt)
  have hy_k : k < y := (le_max_right M k).trans_lt ((le_max_left _ _).trans_lt hy_gt)
  have hy_H : nativeChainIndex 1 < y := (le_max_right _ _).trans_lt hy_gt
  exact hy_M.not_ge (hM ⟨hy_k, hy_eps, Or.inr hy_H⟩)

/-- Helper: `IsTheta0 stdΩ x` for any epsilon `x < oneInf stdΩ`. -/
theorem isTheta0_of_eps_lt_oneInf {x : O} (hx : IsEps x) (hW : x < oneInf stdΩ) :
    IsTheta0 stdΩ x :=
  ⟨(TLim_zero_iff_lt_oneInf stdLadder (hW.trans (oneInf_lt stdLadder))).2 hW,
    principal_of_eps hx,
    stdΩ_zero ▸ (one_lt_of_eps hx).le,
    hW.trans (oneInf_lt stdLadder)⟩

/-- Key closure lemma: if `x` is a limit of elements of `S_trunc q k a`, then `x ∈ S_trunc q k a`. -/
theorem S_trunc_closed {q k a : O} (haH : a ≤ nativeChainIndex 1)
    {x : O} (hx_lim : ∀ y < x, ∃ z ∈ S_trunc q k a, y < z ∧ z < x)
    (hne : ∃ z ∈ S_trunc q k a, z < x) :
    x ∈ S_trunc q k a := by
  obtain ⟨z0, hz0, hz0x⟩ := hne
  have hkx : k < x := hz0.1.trans hz0x
  have hx_eps : IsEps x := by
    apply le_antisymm _ (Ordinal.right_le_opow x one_lt_omega0)
    have hxL : IsSuccLimit x := by
      rw [Order.isSuccLimit_iff]
      refine ⟨isMin_iff_eq_bot.not.mpr ((zero_lt_one.trans (one_lt_of_eps hz0.2.1)).trans hz0x).ne', ?_⟩
      intro b hbx
      obtain ⟨z, _, hbz, hzx⟩ := hx_lim b hbx.lt
      exact hbx.2 hbz hzx
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hxL]
    refine Ordinal.iSup_le fun y => ?_
    obtain ⟨z, hz, hyz, hzx⟩ := hx_lim y.1 y.2
    exact (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hyz.le).trans_eq hz.2.1).trans hzx.le
  refine ⟨hkx, hx_eps, ?_⟩
  rcases le_or_gt x a with hxa | hax
  · left
    refine ⟨hxa, fun hxB => ?_⟩
    by_contra! hlt
    have hTx : IsTheta0 stdΩ x := isTheta0_of_eps_lt_oneInf hx_eps (hxB.trans (towerID_lt_W 1))
    obtain ⟨harg_lt, _, harg_eq⟩ := hTx.spec stdLadder
    have harg0_lt : arg0 stdΩ x < Ω₁ * q := by
      have hdvd1 : Ω₁ ∣ argD stdΩ x := lvl_dvd 0 _
      obtain ⟨d1, hd1⟩ := hdvd1
      have h12 : d1 < q := by
        rw [hd1] at hlt
        exact (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 hlt
      have hstep : argD stdΩ x + Ω₁ ≤ Ω₁ * q := by
        rw [hd1, ← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt h12) Ω₁
      have hE : argE stdΩ x < Ω₁ := Ordinal.mod_lt _ (stdLadder.pos 1).ne'
      have hsplit : argD stdΩ x + argE stdΩ x = arg0 stdΩ x := by
        unfold argD argE; exact div_add_mod _ _
      rw [← hsplit]
      exact (add_lt_add_right hE _).trans_le hstep
    have hstar_lt : starLim stdΩ 0 (arg0 stdΩ x) < x := by
      have := starLim_lt_thetaLim stdLadder harg_lt
      rwa [harg_eq] at this
    obtain ⟨y, hy, hstary, hyx⟩ := hx_lim _ hstar_lt
    have hya : y ≤ a := hyx.le.trans hxa
    have hyB : y < towerID 1 := hyx.trans hxB
    have hy_argD : Ω₁ * q ≤ argD stdΩ y := by
      rcases hy.2.2 with ⟨_, h⟩ | hH
      · exact h hyB
      · exact False.elim (hH.not_ge (hya.trans haH))
    have hTy : IsTheta0 stdΩ y := isTheta0_of_eps_lt_oneInf hy.2.1 (hyB.trans (towerID_lt_W 1))
    obtain ⟨hy_arg_lt, _, hy_arg_eq⟩ := hTy.spec stdLadder
    have hargD_le : argD stdΩ y ≤ arg0 stdΩ y := by
      unfold argD; exact Ordinal.mul_div_le _ _
    have hxy_lt : x < y := by
      rw [← harg_eq, ← hy_arg_eq]
      exact (thetaLim_lt_thetaLim_iff stdLadder harg_lt hy_arg_lt).2
        (Or.inl ⟨harg0_lt.trans_le (hy_argD.trans hargD_le), by rw [hy_arg_eq]; exact hstary⟩)
    exact hyx.not_gt hxy_lt
  · right
    obtain ⟨z, hz, haz, hzx⟩ := hx_lim a hax
    rcases hz.2.2 with ⟨hza, _⟩ | hzH
    · exact False.elim (haz.not_ge hza)
    · exact hzH.trans hzx

def F_trunc (q k a : O) : O → O := Ordinal.enumOrd (S_trunc q k a)

theorem F_trunc_isNormal {q k a : O} (haH : a ≤ nativeChainIndex 1) :
    IsNormal (F_trunc q k a) := by
  have hub := S_trunc_unbounded q k a
  rw [Order.isNormal_iff]
  refine ⟨Ordinal.enumOrd_strictMono hub, fun o ho b hb => ?_⟩
  set s := ⨆ i : Set.Iio o, F_trunc q k a i.1
  have hs_le : s ≤ b := Ordinal.iSup_le fun i => hb i.1 i.2
  have hlt_s : ∀ i < o, F_trunc q k a i < s := fun i hi =>
    (Ordinal.enumOrd_strictMono hub (lt_add_one i)).trans_le
      (Ordinal.le_iSup (fun j : Set.Iio o => F_trunc q k a j.1) ⟨i + 1, ho.add_one_lt hi⟩)
  have hs_mem : s ∈ S_trunc q k a := by
    refine S_trunc_closed haH (fun y hy => ?_) ?_
    · obtain ⟨⟨i, hi⟩, hyi⟩ := Ordinal.lt_iSup_iff.1 hy
      exact ⟨F_trunc q k a i, Ordinal.enumOrd_mem hub i, hyi, hlt_s i hi⟩
    · exact ⟨F_trunc q k a 0, Ordinal.enumOrd_mem hub 0, hlt_s 0 ho.bot_lt⟩
  exact (Ordinal.enumOrd_le_of_forall_lt hs_mem hlt_s).trans hs_le

theorem F_trunc_mem (q k a i : O) : F_trunc q k a i ∈ S_trunc q k a :=
  Ordinal.enumOrd_mem (S_trunc_unbounded q k a) i

theorem F_trunc_eps (q k a i : O) : (ω : O) ^ F_trunc q k a i = F_trunc q k a i :=
  (F_trunc_mem q k a i).2.1

theorem F_trunc_gt_k (q k a i : O) : k < F_trunc q k a i :=
  (F_trunc_mem q k a i).1

theorem F_trunc_le_a_of_le_H {q k a i : O} (h : F_trunc q k a i ≤ nativeChainIndex 1) :
    F_trunc q k a i ≤ a := by
  rcases (F_trunc_mem q k a i).2.2 with ⟨hle, _⟩ | hgt
  · exact hle
  · exact False.elim (hgt.not_ge h)

theorem F_trunc_argD_ge {q k a i : O} (haH : a ≤ nativeChainIndex 1)
    (hlt : F_trunc q k a i < a) (hB : F_trunc q k a i < towerID 1) :
    Ω₁ * q ≤ argD stdΩ (F_trunc q k a i) := by
  rcases (F_trunc_mem q k a i).2.2 with ⟨_, h⟩ | hgt
  · exact h hB
  · exact False.elim (hgt.not_ge (hlt.le.trans haH))

/-- Helper: if `y > 0` is additively principal and every summand of `u` is `< y`, then `u < y`. -/
private theorem lt_of_forall_summand_lt {y : O} (hP : IsPrincipal (· + ·) y) (hy0 : 0 < y) :
    ∀ u : O, (∀ e, Summand e u → (ω : O) ^ e < y) → u < y := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hsub
    by_cases hu0 : u = 0
    · subst hu0; exact hy0
    have hs := lastSplit_spec hu0
    have hsp : (lastSplit u).1 + (lastSplit u).2 = u := hs.1.symm
    have h1 : (lastSplit u).1 < u := by
      conv_rhs => rw [← hsp]
      exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hs.2.2.1)
    have h2 : (lastSplit u).2 < y := by
      have heq : (ω : O) ^ logend u = (lastSplit u).2 := opow_logend hu0
      rw [← heq]
      refine hsub (logend u) ?_
      conv_rhs => rw [← hsp, ← heq]
      exact summand_add_opow (lastSplit u).1 (logend u)
    rw [← hsp]
    refine hP (ih _ h1 fun e he => hsub e ?_) h2
    rw [← hsp]
    exact summand_add_of_dvd hs.2.1 hs.2.2.1 hs.2.2.2 he

/-- Helper: every `ζ < Ω₁` satisfies `ζ < thetaLim stdΩ 0 (Δ + ζ)` whenever `Δ + ζ < thetaLimSup stdΩ 1`. -/
private theorem lt_thetaLim_add {Δ ζ : O} (hζ1 : ζ < Ω₁)
    (hdom : Δ + ζ < thetaLimSup stdΩ 1) :
    ζ < thetaLim stdΩ 0 (Δ + ζ) := by
  have hP := thetaLim_principal stdLadder 0 (Δ + ζ)
  have hst := starLim_lt_thetaLim stdLadder hdom
  have hT : TLim stdΩ 1 (Δ + ζ) := ((lt_thetaLimSup_iff_TLim stdLadder).1 hdom).1
  refine lt_of_forall_summand_lt hP (thetaLim_pos stdLadder 0 (Δ + ζ)) ζ fun e he => ?_
  have hse : Summand e (Δ + ζ) := summand_add_right he
  have hpow_le : (ω : O) ^ e ≤ ζ := summand_le he
  have hpow_lt1 : (ω : O) ^ e < Ω₁ := hpow_le.trans_lt hζ1
  have hpow_ge0 : stdΩ 0 ≤ (ω : O) ^ e := by
    rw [stdΩ_zero]; exact Order.one_le_iff_pos.2 (opow_pos e omega0_pos)
  have hsub : Wilken2021.Sub stdΩ 1 ((ω : O) ^ e) (Δ + ζ) := by
    have hle : (ω : O) ^ e ≤ Δ + ζ := hpow_le.trans le_add_self
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]; exact Sub.refl
    · exact Sub.summand hse hlt Sub.refl
  have hmem : (ω : O) ^ e ∈ PSet stdΩ 1 0 (Δ + ζ) :=
    ⟨hsub, isPrincipal_add_omega0_opow e, hpow_ge0, hpow_lt1⟩
  exact (le_starLim stdLadder hT hmem).trans_lt hst

private theorem sub_le_self_of_lt_Omega1 {x y : O} (h : Wilken2021.Sub stdΩ 1 x y)
    (hy : y < Ω₁) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | summand _ hlt _ ih => exact (ih (hlt.trans hy)).trans hlt.le
  | @app k ζ hk hlt _ _ =>
    exfalso
    have hge : Ω₁ ≤ thetaLim stdΩ k ζ := by
      have hm : Ω₁ ≤ stdΩ k := by
        clear hlt hy
        cases k with
        | zero => omega
        | succ k' =>
          clear hk
          induction k' with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (stdLadder.lt_succ (m + 1)).le
      exact hm.trans (Omega_le_thetaLim stdLadder k ζ)
    exact hy.not_ge hge

/-- Every epsilon `a ≤ towerID 1` with `Ω₁ * (q + 1) ≤ arg0 stdΩ a` and `starLim stdΩ 0 (Ω₁ * q) < k < a`
is a fixed point of `F_trunc q k a`. -/
theorem F_trunc_fix_a {q k a : O} (hq0 : 0 < q) (Ea : IsEps a)
    (hka : k < a) (haB : a ≤ towerID 1) (haH : a ≤ nativeChainIndex 1)
    (hTR : TRestr stdΩ k (Ω₁ * q))
    (harg_le : Ω₁ * (q + 1) ≤ arg0 stdΩ a) :
    F_trunc q k a a = a := by
  have hub := S_trunc_unbounded q k a
  have hN := F_trunc_isNormal (q := q) (k := k) haH
  have haW : a < oneInf stdΩ := haB.trans_lt (towerID_lt_W 1)
  have hTa : IsTheta0 stdΩ a := isTheta0_of_eps_lt_oneInf Ea haW
  obtain ⟨ha_arg_lt, _, ha_arg_eq⟩ := hTa.spec stdLadder
  have hΩ1_pos : (0 : O) < Ω₁ := stdLadder.pos 1
  have ha1 : 1 < a := one_lt_of_eps Ea
  have haL : IsSuccLimit a := by
    have := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (zero_lt_one.trans ha1).ne'
    rwa [Ea] at this
  have hT_q1 : TLim stdΩ 1 (Ω₁ * q) := TLim_mono stdLadder hTR.1 1 (by decide)
  let y : O → O := fun ζ => thetaLim stdΩ 0 (Ω₁ * q + ζ)
  have hstar_bound : ∀ ζ, ζ < a → starLim stdΩ 0 (Ω₁ * q + ζ) ≤ max (starLim stdΩ 0 (Ω₁ * q)) ζ := by
    intro ζ hζa
    have hζ1 : ζ < Ω₁ := hζa.trans (haW.trans (oneInf_lt stdLadder))
    have hζT0 : TLim stdΩ 0 ζ := (TLim_zero_iff_lt_oneInf stdLadder hζ1).2 (hζa.trans haW)
    have hζT1 : TLim stdΩ 1 ζ := TLim_mono stdLadder hζT0 1 (by decide)
    have hle1 : starLim stdΩ 0 (Ω₁ * q + ζ) ≤ max (starLim stdΩ 0 (Ω₁ * q)) (starLim stdΩ 0 ζ) :=
      starLim_add_le stdLadder hT_q1 hζT1
    have hle2 : starLim stdΩ 0 ζ ≤ ζ := by
      rcases starLim_mem stdLadder hζT1 with hz | hmem
      · rw [hz]; exact bot_le
      · exact sub_le_self_of_lt_Omega1 hmem.1 hζ1
    exact hle1.trans (max_le_max_left _ hle2)
  have hy_props : ∀ ζ, k < ζ → ζ < a →
      y ζ ∈ S_trunc q k a ∧ y ζ < a := by
    intro ζ hkζ hζa
    have hζ1 : ζ < Ω₁ := hζa.trans (haW.trans (oneInf_lt stdLadder))
    have hsum_lt : Ω₁ * q + ζ < arg0 stdΩ a := by
      have h1 : Ω₁ * q + ζ < Ω₁ * q + Ω₁ := add_lt_add_right hζ1 _
      rw [← mul_add_one] at h1
      exact h1.trans_le harg_le
    have hsum_dom : Ω₁ * q + ζ < thetaLimSup stdΩ 1 := hsum_lt.trans ha_arg_lt
    have hstar_sum : starLim stdΩ 0 (Ω₁ * q + ζ) < a :=
      (hstar_bound ζ hζa).trans_lt (max_lt (hTR.2.trans hka) hζa)
    have hya : y ζ < a := by
      rw [← ha_arg_eq]
      exact (thetaLim_lt_thetaLim_iff stdLadder hsum_dom ha_arg_lt).2
        (Or.inl ⟨hsum_lt, by rw [ha_arg_eq]; exact hstar_sum⟩)
    have hy_eps : IsEps (y ζ) := by
      have hge : Ω₁ ≤ Ω₁ * q + ζ :=
        (Ordinal.le_mul_left Ω₁ hq0).trans le_self_add
      exact ((thetaLim_epsilon_iff stdLadder hsum_dom).2 hge).1
    have hy_gt_ζ : ζ < y ζ := lt_thetaLim_add hζ1 hsum_dom
    have hy_argD : Ω₁ * q ≤ argD stdΩ (y ζ) := by
      have hTy : IsTheta0 stdΩ (y ζ) := isTheta0_of_eps_lt_oneInf hy_eps (hya.trans haW)
      have harg0_eq : arg0 stdΩ (y ζ) = Ω₁ * q + ζ := by
        obtain ⟨h1, _, h2⟩ := hTy.spec stdLadder
        exact (thetaLim_inj stdLadder h1 hsum_dom h2).2
      change Ω₁ * q ≤ Ω₁ * ((arg0 stdΩ (y ζ)) / Ω₁)
      rw [harg0_eq, Ordinal.mul_add_div _ hΩ1_pos.ne', Ordinal.div_eq_zero_of_lt hζ1, add_zero]
    exact ⟨⟨hkζ.trans hy_gt_ζ, hy_eps, Or.inl ⟨hya.le, fun _ => hy_argD⟩⟩, hya⟩
  have hy_mono : ∀ ζ₁ ζ₂, k < ζ₁ → ζ₁ < ζ₂ → ζ₂ < a → y ζ₁ < y ζ₂ := by
    intro ζ₁ ζ₂ hk1 h12 h2a
    have hζ1 : ζ₁ < Ω₁ := (h12.trans h2a).trans (haW.trans (oneInf_lt stdLadder))
    have hζ2 : ζ₂ < Ω₁ := h2a.trans (haW.trans (oneInf_lt stdLadder))
    have hdom1 : Ω₁ * q + ζ₁ < thetaLimSup stdΩ 1 :=
      ((add_lt_add_right hζ1 _).trans_le (by rw [← mul_add_one]; exact harg_le)).trans ha_arg_lt
    have hdom2 : Ω₁ * q + ζ₂ < thetaLimSup stdΩ 1 :=
      ((add_lt_add_right hζ2 _).trans_le (by rw [← mul_add_one]; exact harg_le)).trans ha_arg_lt
    have hlt_y2 : ζ₂ < y ζ₂ := lt_thetaLim_add hζ2 hdom2
    have hstar1 : starLim stdΩ 0 (Ω₁ * q + ζ₁) < y ζ₂ :=
      (hstar_bound ζ₁ (h12.trans h2a)).trans_lt (max_lt (hTR.2.trans (hk1.trans (h12.trans hlt_y2)))
        (h12.trans hlt_y2))
    exact (thetaLim_lt_thetaLim_iff stdLadder hdom1 hdom2).2
      (Or.inl ⟨add_lt_add_right h12 _, hstar1⟩)
  apply le_antisymm _ (hN.strictMono.id_le a)
  rw [hN.apply_of_isSuccLimit haL]
  refine Ordinal.iSup_le fun ⟨i, hi⟩ => ?_
  have hstep : ∀ j < a, F_trunc q k a j ≤ y (k + 1 + j) := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hja
      have hk1j_gt : k < k + 1 + j := by
        rw [add_assoc]; exact lt_add_of_pos_right k (zero_lt_one.trans_le le_self_add)
      have hk1j_lt : k + 1 + j < a := by
        have hp := principal_of_eps Ea
        exact hp (hp hka ha1) hja
      refine Ordinal.enumOrd_le_of_forall_lt (hy_props _ hk1j_gt hk1j_lt).1 fun u hu => ?_
      have hku_gt : k < k + 1 + u := by
        rw [add_assoc]; exact lt_add_of_pos_right k (zero_lt_one.trans_le le_self_add)
      exact (ih u hu (hu.trans hja)).trans_lt
        (hy_mono _ _ hku_gt (add_lt_add_right hu _) hk1j_lt)
  have hk1i_gt : k < k + 1 + i := by
    rw [add_assoc]; exact lt_add_of_pos_right k (zero_lt_one.trans_le le_self_add)
  have hk1i_lt : k + 1 + i < a := principal_of_eps Ea (principal_of_eps Ea hka ha1) hi
  exact (hstep i hi).trans (hy_props _ hk1i_gt hk1i_lt).2.le

/-! ### Section 4: `muTarget`, Uniform Code Realization, and Full Lower Bound Below `BHO` -/

/-- The Wilken `μ`-target at epsilon base `b` for quotient parameter `q`. -/
def muTarget (b q : O) : O :=
  (ω : O) ^ (iotaT stdΩ (baseΩ b) (limPart q) +
    ((chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)) : ℕ) : O) + q % ω)

theorem muBase_eq_muTarget (b : O) :
    muBase 1 b = muTarget b (argD stdΩ b / Ω₁) := by
  unfold muBase muOp muTarget
  rw [baseΩ_one]

/-- Helper: `limPart (q + 1) = limPart q` and `(q + 1) % ω = q % ω + 1`. -/
theorem limPart_add_one (q : O) : limPart (q + 1) = limPart q := by
  unfold limPart
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have hq : q = ω * (q / ω) + (k : O) := by
    simpa only [limPart] using hk
  have hq1 : q + 1 = ω * (q / ω) + ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hq]
  have hd : (q + 1) / ω = q / ω := by
    rw [hq1, Ordinal.mul_add_div _ omega0_pos.ne',
      Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 (k + 1)), add_zero]
  rw [hd]

theorem mod_omega0_add_one (q : O) : (q + 1) % ω = q % ω + 1 := by
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have hq : q = ω * (q / ω) + (k : O) := by simpa only [limPart] using hk
  have hm1 : q % ω = (k : O) := by
    rw [hq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 k)]
  have hq1 : q + 1 = ω * (q / ω) + ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hq]
  have hm2 : (q + 1) % ω = ((k + 1 : ℕ) : O) := by
    rw [hq1, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 (k + 1))]
  rw [hm1, hm2, Nat.cast_add, Nat.cast_one]

theorem mod_omega0_eq_zero_of_isSuccLimit {q : O} (hq : IsSuccLimit q) : q % ω = 0 := by
  have hd : (ω : O) ∣ q := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hq.isSuccPrelimit
  exact Ordinal.mod_eq_zero_of_dvd hd

theorem limPart_eq_self_of_isSuccLimit {q : O} (hq : IsSuccLimit q) : limPart q = q := by
  unfold limPart
  have hm := mod_omega0_eq_zero_of_isSuccLimit hq
  simpa only [hm, add_zero] using Ordinal.div_add_mod q ω

theorem isSuccLimit_of_limPart_pos {q : O} (h : 0 < limPart q) : IsSuccLimit (limPart q) :=
  ⟨isMin_iff_eq_bot.not.mpr h.ne', Ordinal.isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right ω (q / ω))⟩

/-- `IT` preserves `IsSuccLimit` when the target base is an epsilon number. -/
theorem isSuccLimit_of_IT {b : O} (Eb : IsEps b) {n : ℕ} {y y' : O}
    (hIT : IT stdΩ (baseΩ b) n y y') (hL : IsSuccLimit y) : IsSuccLimit y' := by
  have hMb := baseLadder (.inr Eb : IsE1 b)
  induction hIT with
  | @par ξ _ => exact hL
  | @add _ _ x q x' q' _ _ hqne _ _ _ _ _ _ ihq =>
    have hqpos : 0 < q := pos_iff_ne_zero.2 hqne
    have hqL : IsSuccLimit q := by
      rw [Order.isSuccLimit_iff]
      refine ⟨isMin_iff_eq_bot.not.mpr hqpos.ne', fun u hu => ?_⟩
      have hqeq : u + 1 = q := by rw [← Order.succ_eq_add_one]; exact hu.succ_eq
      have hcov : CovBy (x + u) (x + q) := by
        rw [← hqeq, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.covBy_succ (x + u)
      exact hL.isSuccPrelimit (x + u) hcov
    exact Ordinal.isSuccLimit_add x' (ihq hqL)
  | @theta _ k _ ξ' _ _ _ =>
    have hge : b ≤ thetaLim (baseΩ b) k ξ' := by
      have hm : baseΩ b 0 ≤ baseΩ b k := by
        clear * - hMb
        induction k with
        | zero => exact le_rfl
        | succ m ihm => exact ihm.trans (hMb.lt_succ m).le
      simpa only [baseΩ_zero] using hm.trans (Omega_le_thetaLim hMb k ξ')
    have hpos : 0 < thetaLim (baseΩ b) k ξ' :=
      (zero_lt_one.trans (one_lt_of_eps Eb)).trans_le hge
    have hp := thetaLim_principal hMb k ξ'
    obtain ⟨e, he⟩ := principal_eq_opow hp hpos.ne'
    have he0 : 0 < e := by
      by_contra! he0
      rw [nonpos_iff_eq_zero.1 he0, opow_zero] at he
      exact (one_lt_of_eps Eb).not_ge (hge.trans_eq he.symm)
    rw [← he]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he0.ne'

theorem isSuccLimit_iotaT {b y : O} (Eb : IsEps b) (hbW : b < oneInf stdΩ)
    (hy : TRestr stdΩ b y) (hL : IsSuccLimit y) : IsSuccLimit (iotaT stdΩ (baseΩ b) y) := by
  have hMb := baseLadder (.inr Eb : IsE1 b)
  have hbi : baseΩ b 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hbW
  have hblo : stdΩ 0 ≤ baseΩ b 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Eb).le
  have hy' : TRestr stdΩ (baseΩ b 0) y := by simpa only [baseΩ_zero] using hy
  obtain ⟨n, y', hIT⟩ := IT.total stdLadder hMb hbi hblo hy'
  rw [iotaT_eq stdLadder hMb hbi hIT]
  exact isSuccLimit_of_IT Eb hIT hL

/-- `IsSuccLimit (atBase b t)` is invariant across epsilon bases `b ≥ k`. -/
theorem isSuccLimit_atBase_invar {k b : O} (Ek : IsEps k) (Eb : IsEps b) (kb : k ≤ b)
    {t : Code} (ht : Fits k k t) (hL : IsSuccLimit (atBase k t)) :
    IsSuccLimit (atBase b t) := by
  have hk0 : 0 < k := zero_lt_one.trans (one_lt_of_eps Ek)
  let Skb : Setup k b k := ⟨Ek, Eb, Ek, le_rfl, kb⟩
  induction ht with
  | @low c _ => exact hL
  | mark =>
    change IsSuccLimit b
    have hb0 : 0 < b := zero_lt_one.trans (one_lt_of_eps Eb)
    have := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hb0.ne'
    rwa [Eb] at this
  | @cons l r hl hr _ _ _ ihr =>
    simp only [atBase] at hL ⊢
    by_cases hr0 : atBase k r = 0
    · have hr0b : atBase b r = 0 :=
        (linked_eq Skb ⟨r, hr, rfl, rfl⟩ (linked_const hk0)).1 hr0
      rw [hr0, add_zero] at hL
      rw [hr0b, add_zero]
      have hl0k : 0 < atBase k l := by
        by_contra! hle
        rw [nonpos_iff_eq_zero.1 hle, opow_zero] at hL
        exact (Order.not_isSuccLimit_succ (0 : O))
          (by simpa only [Order.succ_eq_add_one, zero_add] using hL)
      have hl0b : 0 < atBase b l :=
        (linked_compare Skb (linked_const hk0) ⟨l, hl, rfl, rfl⟩).1 hl0k
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hl0b.ne'
    · have hrpos : 0 < atBase k r := pos_iff_ne_zero.2 hr0
      have hrL : IsSuccLimit (atBase k r) := by
        rw [Order.isSuccLimit_iff]
        refine ⟨isMin_iff_eq_bot.not.mpr hrpos.ne', fun u hu => ?_⟩
        have hreq : u + 1 = atBase k r := by rw [← Order.succ_eq_add_one]; exact hu.succ_eq
        have hcov : CovBy ((ω : O) ^ atBase k l + u) ((ω : O) ^ atBase k l + atBase k r) := by
          rw [← hreq, ← add_assoc, ← Order.succ_eq_add_one]
          exact Order.covBy_succ _
        exact hL.isSuccPrelimit _ hcov
      exact Ordinal.isSuccLimit_add _ (ihr hrL)

/-- Helper: `TRestr stdΩ a (limPart q)` follows from `TRestr stdΩ a q`. -/
theorem TRestr_limPart_of_TRestr {a q : O} (hq : TRestr stdΩ a q) :
    TRestr stdΩ a (limPart q) := by
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have htr : TRestr stdΩ a (limPart q + (k : ℕ)) := by rwa [← hk]
  have hss : ∀ e, Summand e (limPart q) → Summand e (limPart q + (k : ℕ)) :=
    fun e he => summand_add_left he
      ((natCast_lt_omega0 k).trans_le (by
        simpa only [opow_one] using
          opow_le_opow_right (a := ω) omega0_pos (show 1 ≤ e + 1 from le_add_self)))
  exact ⟨TLim_of_summands_subset stdLadder htr.1 hss,
    (starLim_le_of_summands stdLadder (TLim_mono stdLadder htr.1 1 (by decide)) hss).trans_lt htr.2⟩

/-- Helper: `TRestr stdΩ a q` follows from `TRestr stdΩ a (q + 1)`. -/
theorem TRestr_of_TRestr_add_one {a q : O} (hq1 : TRestr stdΩ a (q + 1)) :
    TRestr stdΩ a q := by
  obtain ⟨k, hk⟩ := exists_lim_nat q
  have hq1_eq : q + 1 = limPart q + ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hk]
  have htr : TRestr stdΩ a (limPart q + ((k + 1 : ℕ) : O)) := by rwa [← hq1_eq]
  have hss : ∀ e, Summand e q → Summand e (limPart q + ((k + 1 : ℕ) : O)) := by
    intro e he
    rw [hk] at he
    rcases summand_add he with h1 | h2
    · exact summand_add_left h1 ((natCast_lt_omega0 (k + 1)).trans_le (by
        simpa only [opow_one] using
          opow_le_opow_right (a := ω) omega0_pos (show 1 ≤ e + 1 from le_add_self)))
    · have he0 : e = 0 := by
        have hlt : (ω : O) ^ e ≤ (k : O) := summand_le h2
        by_contra hne
        have h1 : (1 : O) ≤ e := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne)
        have hω : (ω : O) ≤ (ω : O) ^ e := by
          simpa only [opow_one] using opow_le_opow_right (a := ω) omega0_pos h1
        exact (natCast_lt_omega0 k).not_ge (hω.trans hlt)
      subst he0
      have h0_sum : Summand 0 ((k + 1 : ℕ) : O) := by
        have h1 : ((k + 1 : ℕ) : O) = (k : O) + (ω : O) ^ (0 : O) := by
          rw [opow_zero, Nat.cast_add, Nat.cast_one]
        rw [h1]
        exact summand_add_opow (k : O) 0
      exact summand_add_right h0_sum
  exact ⟨TLim_of_summands_subset stdLadder htr.1 hss,
    (starLim_le_of_summands stdLadder (TLim_mono stdLadder htr.1 1 (by decide)) hss).trans_lt htr.2⟩

/-- Helper: `TRestr stdΩ a (Ω₁ * q)` follows from `TRestr stdΩ a q` for epsilon `a < oneInf stdΩ`. -/
theorem TRestr_mul_Omega1_of_TRestr {a q : O} (Ea : IsEps a) (haW : a < oneInf stdΩ)
    (hq : TRestr stdΩ a q) : TRestr stdΩ a (Ω₁ * q) := by
  have hMa := baseLadder (.inr Ea : IsE1 a)
  have hai : baseΩ a 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using haW
  have halo : stdΩ 0 ≤ baseΩ a 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Ea).le
  have hq' : TRestr stdΩ (baseΩ a 0) q := by simpa only [baseΩ_zero] using hq
  obtain ⟨n, y', hIT⟩ := IT.total stdLadder hMa hai halo hq'
  obtain ⟨m, hITmul⟩ := IT_mulOmega Ea haW hIT
  simpa only [baseΩ_zero] using hITmul.tsub stdLadder hMa hai

/-- Monotonicity of `muTarget b` in `q` when both `limPart q₁` and `limPart q₂` lie in `TRestr stdΩ b`. -/
theorem muTarget_mono_of_le {b q₁ q₂ : O} (Eb : IsEps b) (hbW : b < oneInf stdΩ)
    (h1 : TRestr stdΩ b (limPart q₁)) (h2 : TRestr stdΩ b (limPart q₂))
    (hle : q₁ ≤ q₂) : muTarget b q₁ ≤ muTarget b q₂ := by
  have hMb := baseLadder (.inr Eb : IsE1 b)
  have hbi : baseΩ b 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hbW
  have hblo : stdΩ 0 ≤ baseΩ b 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Eb).le
  unfold muTarget
  refine opow_le_opow_right omega0_pos ?_
  have hlim_le : limPart q₁ ≤ limPart q₂ := by
    unfold limPart
    have hd : q₁ / ω ≤ q₂ / ω := by
      rw [← Ordinal.mul_le_iff_le_div omega0_pos.ne']
      exact (le_self_add.trans_eq (Ordinal.div_add_mod q₁ ω)).trans hle
    exact mul_le_mul_right hd ω
  rcases hlim_le.eq_or_lt with heq | hlt
  · rw [heq]
    have hmod_le : q₁ % ω ≤ q₂ % ω := by
      have h1e : limPart q₁ + q₁ % ω = q₁ := Ordinal.div_add_mod q₁ ω
      have h2e : limPart q₂ + q₂ % ω = q₂ := Ordinal.div_add_mod q₂ ω
      rw [heq] at h1e
      exact (add_le_add_iff_left (limPart q₂)).1 (by rw [h1e, h2e]; exact hle)
    exact (add_le_add_iff_left _).2 hmod_le
  · have h1' : TRestr stdΩ (baseΩ b 0) (limPart q₁) := by simpa only [baseΩ_zero] using h1
    have h2' : TRestr stdΩ (baseΩ b 0) (limPart q₂) := by simpa only [baseΩ_zero] using h2
    have hx_lt : iotaT stdΩ (baseΩ b) (limPart q₁) < iotaT stdΩ (baseΩ b) (limPart q₂) :=
      (iotaT_lt_iff stdLadder hMb hbi hblo h1' h2').2 hlt
    have hL2 : IsSuccLimit (iotaT stdΩ (baseΩ b) (limPart q₂)) :=
      isSuccLimit_iotaT Eb hbW h2 (isSuccLimit_of_limPart_pos (bot_le.trans_lt hlt))
    have hadd_lt : iotaT stdΩ (baseΩ b) (limPart q₁) +
        ((chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q₁)) : ℕ) : O) + q₁ % ω <
        iotaT stdΩ (baseΩ b) (limPart q₂) := by
      have h1a : iotaT stdΩ (baseΩ b) (limPart q₁) +
          ((chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q₁)) : ℕ) : O) <
          iotaT stdΩ (baseΩ b) (limPart q₂) :=
        hL2.add_natCast_lt hx_lt _
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q₁ omega0_pos.ne')
      rw [hm]
      exact hL2.add_natCast_lt h1a m
    exact hadd_lt.le.trans (le_self_add.trans le_self_add)

/-- Helper: if `Ω₁ * 2 ≤ arg0 stdΩ a` for an epsilon `a ≤ towerID 1`, then every `z < a`
has `nextEps z < a`. -/
theorem nextEps_lt_of_two_mul_Omega1_le_arg0 {a z : O} (Ea : IsEps a) (haB : a ≤ towerID 1)
    (harg2 : Ω₁ * 2 ≤ arg0 stdΩ a) (hza : z < a) : nextEps z < a := by
  have haW : a < oneInf stdΩ := haB.trans_lt (towerID_lt_W 1)
  have hTa : IsTheta0 stdΩ a := isTheta0_of_eps_lt_oneInf Ea haW
  obtain ⟨ha_arg_lt, _, ha_arg_eq⟩ := hTa.spec stdLadder
  have hz1 : z < Ω₁ := hza.trans (haW.trans (oneInf_lt stdLadder))
  have hsum_lt : Ω₁ + z < arg0 stdΩ a := by
    have h1 : Ω₁ + z < Ω₁ + Ω₁ := add_lt_add_right hz1 Ω₁
    rw [show Ω₁ + Ω₁ = Ω₁ * 2 by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]] at h1
    exact h1.trans_le harg2
  have hsum_dom : Ω₁ + z < thetaLimSup stdΩ 1 := hsum_lt.trans ha_arg_lt
  have hTR1 : TRestr stdΩ a (1 : O) := by
    have hMa := baseLadder (.inr Ea : IsE1 a)
    have hai : baseΩ a 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using haW
    have h1a : (1 : O) < baseΩ a 0 := by rw [baseΩ_zero]; exact one_lt_of_eps Ea
    simpa only [baseΩ_zero] using (IT.par (Ω := stdΩ) (Ωα := baseΩ a) h1a).tsub stdLadder hMa hai
  have hTR_O1 : TRestr stdΩ a Ω₁ := by
    simpa only [mul_one] using TRestr_mul_Omega1_of_TRestr Ea haW hTR1
  have hT_O1 : TLim stdΩ 1 Ω₁ := TLim_mono stdLadder hTR_O1.1 1 (by decide)
  let e := thetaLim stdΩ 0 (Ω₁ + z)
  have he_eps : IsEps e := ((thetaLim_epsilon_iff stdLadder hsum_dom).2 le_self_add).1
  have hz_lt_e : z < e := lt_thetaLim_add hz1 hsum_dom
  have hzT1 : TLim stdΩ 1 z :=
    TLim_mono stdLadder ((TLim_zero_iff_lt_oneInf stdLadder hz1).2 (hza.trans haW)) 1 (by decide)
  have hstar_z : starLim stdΩ 0 z ≤ z := by
    rcases starLim_mem stdLadder hzT1 with hz | hmem
    · rw [hz]; exact bot_le
    · exact sub_le_self_of_lt_Omega1 hmem.1 hz1
  have hstar_sum : starLim stdΩ 0 (Ω₁ + z) < a := by
    have h1 := starLim_add_le stdLadder hT_O1 hzT1
    exact h1.trans_lt (max_lt hTR_O1.2 (hstar_z.trans_lt hza))
  have hea : e < a := by
    rw [← ha_arg_eq]
    exact (thetaLim_lt_thetaLim_iff stdLadder hsum_dom ha_arg_lt).2
      (Or.inl ⟨hsum_lt, by rw [ha_arg_eq]; exact hstar_sum⟩)
  exact (nextEps_le_of_lt_eps hz_lt_e he_eps).trans_lt hea

private theorem isSuccLimit_of_eps {e : O} (E : IsEps e) : IsSuccLimit e := by
  have h := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    (zero_lt_one.trans (one_lt_of_eps E)).ne'
  rwa [E] at h

private theorem TRestr_add {a x y : O} (hx : TRestr stdΩ a x) (hy : TRestr stdΩ a y) :
    TRestr stdΩ a (x + y) :=
  ⟨TLim.add hx.1 hy.1,
    (starLim_add_le stdLadder (TLim_mono stdLadder hx.1 1 (by decide))
      (TLim_mono stdLadder hy.1 1 (by decide))).trans_lt (max_lt hx.2 hy.2)⟩

/-- **Main inner induction (`muTarget_le_muVal_of_below`):**
For any epsilon `a ≤ towerID 1` with `a ≤ nativeChainIndex 1`, assuming `muBase 1 b ≤ muVal R b`
for all epsilons `b < a`, every `q > 0` with `Ω₁ * q ≤ arg0 stdΩ a`, `TRestr stdΩ a q`, and
`iotaT stdΩ (baseΩ a) q < nextEps a` satisfies `muTarget a q ≤ muVal R a`. -/
theorem muTarget_le_muVal_of_below {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (Ea : IsEps a) (haB : a ≤ towerID 1) (haH : a ≤ nativeChainIndex 1)
    (hBelow : ∀ b < a, IsEps b → b ≤ nativeChainIndex 1 → muBase 1 b ≤ muVal R b) :
    ∀ q, 0 < q → Ω₁ * q ≤ arg0 stdΩ a → TRestr stdΩ a q →
      iotaT stdΩ (baseΩ a) q < nextEps a → muTarget a q ≤ muVal R a := by
  have haW : a < oneInf stdΩ := haB.trans_lt (towerID_lt_W 1)
  have haA : a < A := haH.trans_lt (nativeChainIndex_lt_A 1)
  have hMa := baseLadder (.inr Ea : IsE1 a)
  have hai : baseΩ a 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using haW
  have halo : stdΩ 0 ≤ baseΩ a 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Ea).le
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro hq0 harg hTR hlt_next
    rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl | ⟨q0, rfl⟩ | hqL
    · exact absurd hq0 (lt_irrefl 0)
    · rw [Order.succ_eq_add_one] at hq0 harg hTR hlt_next ⊢
      rcases eq_or_lt_of_le (bot_le : (0 : O) ≤ q0) with hq0_eq | hq0_pos
      · -- Base case `q = 1`: `muTarget a 1 = ω ≤ muVal R a`.
        have hq0_0 : q0 = 0 := hq0_eq.symm
        rw [hq0_0, zero_add]
        have hlim1 : limPart (1 : O) = 0 := by
          unfold limPart
          rw [Ordinal.div_eq_zero_of_lt Ordinal.one_lt_omega0, mul_zero]
        have hmod1 : (1 : O) % ω = 1 := Ordinal.mod_eq_of_lt Ordinal.one_lt_omega0
        have hiota0 : iotaT stdΩ (baseΩ a) 0 = 0 :=
          iotaT_eq stdLadder hMa hai (IT.zero (Ω := stdΩ) (Ωα := baseΩ a) hMa)
        have hchi0 : chi (baseΩ a) 0 = 0 :=
          chi_of_lt (by rw [baseΩ_zero]; exact zero_lt_one.trans (one_lt_of_eps Ea))
        unfold muTarget
        rw [hlim1, hmod1, hiota0, hchi0, Nat.cast_zero, add_zero, zero_add, opow_one]
        exact omega0_le_muVal hR haA Ea
      · -- Successor step `q = q0 + 1` with `0 < q0`.
        have hTR_q0 : TRestr stdΩ a q0 := TRestr_of_TRestr_add_one hTR
        have hTR_lim0 : TRestr stdΩ a (limPart q0) := TRestr_limPart_of_TRestr hTR_q0
        have hTR_O1q0 : TRestr stdΩ a (Ω₁ * q0) := TRestr_mul_Omega1_of_TRestr Ea haW hTR_q0
        have harg2 : Ω₁ * 2 ≤ arg0 stdΩ a := by
          have h2 : (2 : O) ≤ q0 + 1 := by
            rw [show (2 : O) = 1 + 1 by norm_num]
            exact add_le_add_left (Order.one_le_iff_pos.2 hq0_pos) 1
          exact (mul_le_mul_right h2 Ω₁).trans harg
        -- Construct `k := nextEps (max (starLim 0 (Ω₁ * q0)) (max (starLim 0 (limPart q0)) 1)) < a`.
        let m := max (starLim stdΩ 0 (Ω₁ * q0)) (max (starLim stdΩ 0 (limPart q0)) 1)
        have hma : m < a := max_lt hTR_O1q0.2 (max_lt hTR_lim0.2 (one_lt_of_eps Ea))
        let k := nextEps m
        have Ek : IsEps k := nextEps_isEps m
        have hka : k < a := nextEps_lt_of_two_mul_Omega1_le_arg0 Ea haB harg2 hma
        have hkW : k < oneInf stdΩ := hka.trans haW
        have hk1 : 1 < k := one_lt_of_eps Ek
        have hk_gt_m : m < k := lt_nextEps m
        have hTR_O1q0_k : TRestr stdΩ k (Ω₁ * q0) :=
          ⟨hTR_O1q0.1, (le_max_left _ _).trans_lt hk_gt_m⟩
        have hTR_lim0_k : TRestr stdΩ k (limPart q0) :=
          ⟨hTR_lim0.1, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk_gt_m⟩
        -- Truncated normal enumeration `F := F_trunc q0 k a`.
        let F := F_trunc q0 k a
        have FN : IsNormal F := F_trunc_isNormal haH
        have FE : ∀ i, (ω : O) ^ F i = F i := fun i => F_trunc_eps q0 k a i
        have kF : ∀ i, k < F i := fun i => F_trunc_gt_k q0 k a i
        have hfix : F a = a := F_trunc_fix_a hq0_pos Ea hka haB haH hTR_O1q0_k harg
        -- Verify `iotaT stdΩ (baseΩ k) (limPart q0) < nextEps k` and build uniform code `t_lim`.
        have hMk := baseLadder (.inr Ek : IsE1 k)
        have hki : baseΩ k 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hkW
        have hklo : stdΩ 0 ≤ baseΩ k 0 := by rw [stdΩ_zero, baseΩ_zero]; exact hk1.le
        have hTR_lim0_k' : TRestr stdΩ (baseΩ k 0) (limPart q0) := by
          simpa only [baseΩ_zero] using hTR_lim0_k
        obtain ⟨nk, yk, hITk⟩ := IT.total stdLadder hMk hki hklo hTR_lim0_k'
        have hyk_lt : yk < nextEps k := by
          have hlim_le_q : limPart q0 ≤ q0 + 1 := by
            obtain ⟨c, hc⟩ := exists_lim_nat q0
            exact (le_self_add.trans_eq hc.symm).trans (lt_add_one q0).le
          have hlim_lt_nest : limPart q0 < nest stdΩ 2 1 := by
            have hq_lt_nest : q0 + 1 < nest stdΩ 2 1 := by
              have h1 : iotaT stdΩ (baseΩ a) (q0 + 1) < iotaT stdΩ (baseΩ a) (nest stdΩ 2 1) := by
                obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder hMa 1 0
                simp only [Nat.zero_add] at hI
                rw [iotaT_eq stdLadder hMa hai hI, nest_baseΩ_one_eq_nextEps Ea]
                exact hlt_next
              obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder hMa 1 0
              simp only [Nat.zero_add] at hI
              have hTR_a' : TRestr stdΩ (baseΩ a 0) (q0 + 1) := by
                simpa only [baseΩ_zero] using hTR
              exact (iotaT_lt_iff stdLadder hMa hai halo hTR_a'
                (hI.tsub stdLadder hMa hai)).1 h1
            exact hlim_le_q.trans_lt hq_lt_nest
          obtain ⟨sk, hIk⟩ := iota_nest_shift_rel stdLadder hMk 1 0
          simp only [Nat.zero_add] at hIk
          rw [← nest_baseΩ_one_eq_nextEps Ek, ← iotaT_eq stdLadder hMk hki hIk,
            ← iotaT_eq stdLadder hMk hki hITk]
          exact (iotaT_lt_iff stdLadder hMk hki hklo hTR_lim0_k'
            (hIk.tsub stdLadder hMk hki)).2 hlim_lt_nest
        obtain ⟨t_lim, ht_lim_fits, ht_lim_eq⟩ := exists_code_of_IT Ek hkW hITk hyk_lt
        -- Common `FH` helper: for every `i` with `F i ≤ nativeChainIndex 1`, `muTarget (F i) q0 ≤ muVal R (F i)`.
        have hFH_target : ∀ i, F i ≤ nativeChainIndex 1 → muTarget (F i) q0 ≤ muVal R (F i) := by
          intro i hi
          have hmem : F i ∈ S_trunc q0 k a := F_trunc_mem q0 k a i
          have hFi_le_a : F i ≤ a := by
            rcases hmem.2.2 with ⟨hle, _⟩ | hgt
            · exact hle
            · exact absurd hi hgt.not_ge
          rcases hFi_le_a.eq_or_lt with hEq | hLt
          · rw [hEq]
            have harg0 : Ω₁ * q0 ≤ arg0 stdΩ a :=
              (mul_le_mul_right (lt_add_one q0).le Ω₁).trans harg
            have hlt_q0 : iotaT stdΩ (baseΩ a) q0 < nextEps a := by
              have hTR_a0 : TRestr stdΩ (baseΩ a 0) q0 := by simpa only [baseΩ_zero] using hTR_q0
              have hTR_a1 : TRestr stdΩ (baseΩ a 0) (q0 + 1) := by simpa only [baseΩ_zero] using hTR
              exact ((iotaT_lt_iff stdLadder hMa hai halo hTR_a0 hTR_a1).2
                (lt_add_one q0)).trans hlt_next
            exact ih q0 (lt_add_one q0) hq0_pos harg0 hTR_q0 hlt_q0
          · have hFi_lt_B : F i < towerID 1 := hLt.trans_le haB
            have hFi_W : F i < oneInf stdΩ := hFi_lt_B.trans (towerID_lt_W 1)
            have hFi_argD : Ω₁ * q0 ≤ argD stdΩ (F i) := by
              rcases hmem.2.2 with ⟨_, hcond⟩ | hgt
              · exact hcond hFi_lt_B
              · exact absurd hi hgt.not_ge
            have hq0_le_div : q0 ≤ argD stdΩ (F i) / Ω₁ := by
              have h1 : Ω₁ * q0 ≤ Ω₁ * (argD stdΩ (F i) / Ω₁) := by
                obtain ⟨d, hd⟩ := lvl_dvd (Ω := stdΩ) 0 (arg0 stdΩ (F i))
                change argD stdΩ (F i) = Ω₁ * d at hd
                rw [hd, Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
                exact hd ▸ hFi_argD
              exact (mul_le_mul_iff_right₀ (stdLadder.pos 1)).1 h1
            have hTR_lim0_Fi : TRestr stdΩ (F i) (limPart q0) :=
              ⟨hTR_lim0_k.1, hTR_lim0_k.2.trans (kF i)⟩
            have hTR_argD_Fi : TRestr stdΩ (F i) (limPart (argD stdΩ (F i) / Ω₁)) := by
              have hTFi := isTheta0_of_eps_lt_oneInf (FE i) hFi_W
              have hMFi := baseLadder (.inr (FE i) : IsE1 (F i))
              have hFii : baseΩ (F i) 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hFi_W
              have hFilo : stdΩ 0 ≤ baseΩ (F i) 0 := by
                rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps (FE i)).le
              obtain ⟨_, _, u⟩ := IT.total stdLadder hMFi hFii hFilo (argD_mem_TRestr stdLadder hTFi)
              have hEFi' : (ω : O) ^ baseΩ (F i) 0 = baseΩ (F i) 0 := by
                rw [baseΩ_zero]; exact FE i
              obtain ⟨_, d, _, v, hd, _⟩ := IT.divideOmega stdLadder hMFi hFii hFilo hEFi' u (lvl_dvd 0 _)
              have hdeq : argD stdΩ (F i) / Ω₁ = d := by
                simp only [baseΩ_zero] at hd
                rw [hd, Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
              rw [hdeq]
              exact TRestr_limPart_of_TRestr (by simpa only [baseΩ_zero] using v.tsub stdLadder hMFi hFii)
            have hmono := muTarget_mono_of_le (FE i) hFi_W hTR_lim0_Fi hTR_argD_Fi hq0_le_div
            rw [← muBase_eq_muTarget] at hmono
            exact hmono.trans (hBelow (F i) hLt (FE i) hi)
        -- Uniform constant `c := (chi (baseΩ k) (atBase k t_lim) : ℕ) + (q0 % ω)` (`< ω < k`).
        have hchi_invar : ∀ b, IsEps b → k ≤ b →
            chi (baseΩ b) (atBase b t_lim) = chi (baseΩ k) (atBase k t_lim) :=
          fun b Eb kb => chi_atBase_invar Ek Eb kb ht_lim_fits
        obtain ⟨r_nat, hr_nat⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q0 omega0_pos.ne')
        let c_nat : ℕ := chi (baseΩ k) (atBase k t_lim) + r_nat
        have hcexp : ∀ b, IsEps b → k ≤ b → b < oneInf stdΩ →
            muTarget b q0 = (ω : O) ^ (atBase b t_lim + (c_nat : O)) := by
          intro b Eb kb hbW
          unfold muTarget
          rw [← ht_lim_eq b Eb kb hbW, hchi_invar b Eb kb, hr_nat, add_assoc]
          congr 1; congr 1
          exact (Nat.cast_add _ _).symm
        have hcexp_succ : muTarget a (q0 + 1) = (ω : O) ^ ((atBase a t_lim + (c_nat : O)) + 1) := by
          unfold muTarget
          rw [limPart_add_one, mod_omega0_add_one, ← ht_lim_eq a Ea hka.le haW,
            hchi_invar a Ea hka.le, hr_nat]
          congr 1
          rw [add_assoc, ← add_assoc ((chi (baseΩ k) (atBase k t_lim) : O)), Nat.cast_add,
            ← add_assoc]
        -- Case split on `c_nat`: either `c_nat = c' + 1` (successor exponent) or `c_nat = 0` (limit exponent).
        cases hc_def : c_nat with
        | succ c' =>
          have hc'_lt_k : (c' : O) < k :=
            (natCast_lt_omega0 c').trans_le (Ordinal.omega0_le_of_isSuccLimit
              (isSuccLimit_of_eps Ek))
          obtain ⟨t_g, ht_g_fits, ht_g_eq⟩ := uniform_add Ek ht_lim_fits (Fits.low hc'_lt_k)
          have h1_lt_k : (1 : O) < k := hk1
          obtain ⟨t_g1, ht_g1_fits, ht_g1_eq⟩ := uniform_add Ek ht_g_fits (Fits.low h1_lt_k)
          obtain ⟨t_ξ, ht_ξ_fits, ht_ξ_eq⟩ := uniform_opow Ek ht_g1_fits
          have hstrict := strict_at_succ_code_of_normal_fixed hR F FN FE hk1 kF t_g t_ξ
            (fun i => moves Ek (FE i) (zero_lt_one.trans hk1) le_rfl (kF i).le ht_g_fits)
            (fun i => moves Ek (FE i) (zero_lt_one.trans hk1) le_rfl (kF i).le ht_ξ_fits)
            (fun b Eb kb => by
              rw [ht_ξ_eq b Eb kb, ht_g1_eq b Eb kb]
              simp only [atBase])
            (fun i hi => by
              have hFi_le_a : F i ≤ a := by
                rcases (F_trunc_mem q0 k a i).2.2 with ⟨hle, _⟩ | hgt
                · exact hle
                · exact absurd hi hgt.not_ge
              have hFi_W : F i < oneInf stdΩ := hFi_le_a.trans_lt haW
              rw [ht_ξ_eq (F i) (FE i) (kF i).le, ht_g1_eq (F i) (FE i) (kF i).le,
                ht_g_eq (F i) (FE i) (kF i).le]
              simp only [atBase]
              rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, ← hc_def,
                ← hcexp (F i) (FE i) (kF i).le hFi_W]
              exact hFH_target i hi)
            hfix haH
          have hstrict' : (ω : O) ^ (atBase a t_lim + (c_nat : O)) < muVal R a := by
            rw [ht_ξ_eq a Ea hka.le, ht_g1_eq a Ea hka.le, ht_g_eq a Ea hka.le] at hstrict
            change (ω : O) ^ (atBase a t_lim + (c' : O) + 1) < muVal R a at hstrict
            rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add] at hstrict
            rwa [hc_def]
          have hstep := strict_step_to_succ_opow hR haA Ea hstrict'
          rwa [hcexp_succ]
        | zero =>
          -- Here `chi (baseΩ k) (atBase k t_lim) = 0` and `r_nat = 0`, so `q0 = limPart q0` is a positive limit!
          have hr0 : r_nat = 0 := by omega
          have hq0_lim : IsSuccLimit q0 := by
            have hm0 : q0 % ω = 0 := by rw [hr_nat, hr0, Nat.cast_zero]
            exact ⟨isMin_iff_eq_bot.not.mpr hq0_pos.ne',
              Ordinal.isSuccPrelimit_iff_omega0_dvd.2 (Ordinal.dvd_of_mod_eq_zero hm0)⟩
          have hlim_eq_q0 : limPart q0 = q0 := limPart_eq_self_of_isSuccLimit hq0_lim
          have hat_lim_k : IsSuccLimit (atBase k t_lim) := by
            rw [ht_lim_eq k Ek le_rfl hkW, hlim_eq_q0]
            exact isSuccLimit_iotaT Ek hkW (hlim_eq_q0 ▸ hTR_lim0_k) hq0_lim
          obtain ⟨t_ξ, ht_ξ_fits, ht_ξ_eq⟩ := uniform_opow Ek ht_lim_fits
          have hstrict := strict_at_any_limit_code_of_normal_fixed hR F FN FE Ek hk1 kF t_lim t_ξ
            (fun i => moves Ek (FE i) (zero_lt_one.trans hk1) le_rfl (kF i).le ht_lim_fits)
            (fun i => moves Ek (FE i) (zero_lt_one.trans hk1) le_rfl (kF i).le ht_ξ_fits)
            (fun b Eb kb => ht_ξ_eq b Eb kb)
            (fun b Eb kb => isSuccLimit_atBase_invar Ek Eb kb ht_lim_fits hat_lim_k)
            (fun i hi => by
              have hFi_le_a : F i ≤ a := by
                rcases (F_trunc_mem q0 k a i).2.2 with ⟨hle, _⟩ | hgt
                · exact hle
                · exact absurd hi hgt.not_ge
              have hFi_W : F i < oneInf stdΩ := hFi_le_a.trans_lt haW
              rw [ht_ξ_eq (F i) (FE i) (kF i).le]
              have h := hcexp (F i) (FE i) (kF i).le hFi_W
              rw [hc_def, Nat.cast_zero, add_zero] at h
              rw [← h]
              exact hFH_target i hi)
            hfix haH
          have hstep := strict_step_to_succ_opow hR haA Ea (by
            rwa [ht_ξ_eq a Ea hka.le] at hstrict)
          rw [hcexp_succ, hc_def, Nat.cast_zero, add_zero]
          exact hstep
    · -- Limit step: `IsSuccLimit q`.
      have hlim_eq : limPart q = q := limPart_eq_self_of_isSuccLimit hqL
      have hmod0 : q % ω = 0 := mod_omega0_eq_zero_of_isSuccLimit hqL
      let x := iotaT stdΩ (baseΩ a) q
      have hx_lim : IsSuccLimit x := isSuccLimit_iotaT Ea haW hTR hqL
      have hbase_le : (ω : O) ^ x ≤ muVal R a := by
        rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hx_lim]
        refine Ordinal.iSup_le fun ⟨y, hyx⟩ => ?_
        have hy_next : y < nextEps a := hyx.trans hlt_next
        have hy_T : TLim (baseΩ a) 0 y := by
          have hy_lt1 : y < baseΩ a 1 := hy_next.trans (nextEps_lt_baseΩ_one Ea)
          have hne_le_inf : nextEps a ≤ oneInf (baseΩ a) :=
            nextEps_le_of_lt_eps (by simpa only [baseΩ_zero] using Omega_zero_lt_oneInf hMa)
              (opow_oneInf hMa)
          exact (TLim_zero_iff_lt_oneInf hMa hy_lt1).2 (hy_next.trans_le hne_le_inf)
        obtain ⟨n', q', hIT'⟩ := IT.surj stdLadder hMa hai hy_T
        have hTR_q' : TRestr stdΩ a q' := by
          simpa only [baseΩ_zero] using hIT'.tsub stdLadder hMa hai
        have hy_eq : iotaT stdΩ (baseΩ a) q' = y := iotaT_eq stdLadder hMa hai hIT'
        have hq'_lt : q' < q := by
          have h1 : TRestr stdΩ (baseΩ a 0) q' := by simpa only [baseΩ_zero] using hTR_q'
          have h2 : TRestr stdΩ (baseΩ a 0) q := by simpa only [baseΩ_zero] using hTR
          exact (iotaT_lt_iff stdLadder hMa hai halo h1 h2).1 (by rw [hy_eq]; exact hyx)
        have hq'1_lt : q' + 1 < q := hqL.add_one_lt hq'_lt
        have hTR_1 : TRestr stdΩ (baseΩ a 0) 1 := by
          have h1a : (1 : O) < baseΩ a 0 := by rw [baseΩ_zero]; exact one_lt_of_eps Ea
          exact (IT.par (Ω := stdΩ) (Ωα := baseΩ a) h1a).tsub stdLadder hMa hai
        have hTR_q'1 : TRestr stdΩ a (q' + 1) :=
          TRestr_add hTR_q' (by simpa only [baseΩ_zero] using hTR_1)
        have harg_q'1 : Ω₁ * (q' + 1) ≤ arg0 stdΩ a :=
          (mul_le_mul_right hq'1_lt.le Ω₁).trans harg
        have hiota_q'1 : iotaT stdΩ (baseΩ a) (q' + 1) < nextEps a := by
          have h1 : TRestr stdΩ (baseΩ a 0) q' := by simpa only [baseΩ_zero] using hTR_q'
          rw [iotaT_add stdLadder hMa hai halo h1 hTR_1, hy_eq,
            iotaT_eq stdLadder hMa hai (IT.par (by rw [baseΩ_zero]; exact one_lt_of_eps Ea))]
          exact (hx_lim.add_one_lt hyx).trans hlt_next
        have hIH := ih (q' + 1) hq'1_lt (zero_lt_one.trans_le le_add_self) harg_q'1 hTR_q'1 hiota_q'1
        -- Show `y ≤ exp(muTarget a (q' + 1))`.
        have hy_le_exp : y ≤ iotaT stdΩ (baseΩ a) (limPart (q' + 1)) +
            ((chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (q' + 1))) : ℕ) : O) + (q' + 1) % ω := by
          rw [limPart_add_one, mod_omega0_add_one]
          obtain ⟨c, hc⟩ := exists_lim_nat q'
          have hmod_c : q' % ω = (c : O) := by
            have hq'e : q' = ω * (q' / ω) + (c : O) := by simpa only [limPart] using hc
            rw [hq'e, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 c)]
          have hc_lt_a : (c : O) < baseΩ a 0 := by
            rw [baseΩ_zero]
            exact (natCast_lt_omega0 c).trans_le
              (Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_of_eps Ea))
          have hTR_lim' : TRestr stdΩ (baseΩ a 0) (limPart q') := by
            simpa only [baseΩ_zero] using TRestr_limPart_of_TRestr hTR_q'
          have hTR_c' : TRestr stdΩ (baseΩ a 0) (c : O) :=
            (IT.par (Ω := stdΩ) (Ωα := baseΩ a) hc_lt_a).tsub stdLadder hMa hai
          have hy_decomp : y = iotaT stdΩ (baseΩ a) (limPart q') + (c : O) := by
            rw [← hy_eq]
            conv_lhs => rw [hc]
            rw [iotaT_add stdLadder hMa hai halo hTR_lim' hTR_c',
              iotaT_eq stdLadder hMa hai (IT.par hc_lt_a)]
          rw [hy_decomp, hmod_c, add_assoc]
          exact add_le_add_right
            (le_add_self.trans ((add_le_add_iff_left _).2 (lt_add_one (c : O)).le)) _
        exact (opow_le_opow_right omega0_pos hy_le_exp).trans hIH
      -- Handle `chi (baseΩ a) x ∈ {0, 1}`.
      unfold muTarget
      rw [hlim_eq, hmod0, add_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (chi_le_one (Ω := baseΩ a) x) with hchi0 | hchi1
      · rw [hchi0, Nat.cast_zero, add_zero]; exact hbase_le
      · rw [hchi1, Nat.cast_one]
        have hchi_mul : chi (baseΩ a) (a * x) = 1 := by
          rw [chi_mul_base_of_limit Ea hx_lim.bot_lt hlt_next hx_lim]
          exact hchi1
        have hax_lt : a * x < nextEps a :=
          mu_mul_closed (nextEps_isEps a) (lt_nextEps a) hlt_next
        have hsg : SuccGrid a (relativeWallIndex a (a * x)) :=
          (relativeWall_succGrid_iff_chi Ea (infOp_one.symm ▸ haW) hax_lt).2 hchi_mul
        exact step_of_le_of_succGrid hR haA Ea hx_lim hbase_le hsg

/-- **Theorem 1 (`muBase_le_muVal_below_BHO`):**
Unconditionally for every `R : Rows` with `presents (· ≤ 2) false R`, and every epsilon number
`a < towerID 1` (`BHO = thetaSup stdΩ 2 0`) with `a ≤ nativeChainIndex 1`,
`muBase 1 a ≤ muVal R a`. -/
theorem muBase_le_muVal_below_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (Ea : IsEps a) (haB : a < towerID 1) (haH : a ≤ nativeChainIndex 1) :
    muBase 1 a ≤ muVal R a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have haW : a < oneInf stdΩ := haB.trans (towerID_lt_W 1)
    have hTa : IsTheta0 stdΩ a := isTheta0_of_eps_lt_oneInf Ea haW
    have hMa := baseLadder (.inr Ea : IsE1 a)
    have hai : baseΩ a 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using haW
    have halo : stdΩ 0 ≤ baseΩ a 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps Ea).le
    set q := argD stdΩ a / Ω₁
    have hargD_eq : Ω₁ * q = argD stdΩ a := by
      obtain ⟨d, hd⟩ := lvl_dvd (Ω := stdΩ) 0 (arg0 stdΩ a)
      change argD stdΩ a = Ω₁ * d at hd
      have hqd : q = d := by
        rw [show q = argD stdΩ a / Ω₁ from rfl, hd,
          Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
      rw [hqd, hd]
    have hargD_le : Ω₁ * q ≤ arg0 stdΩ a := by
      rw [hargD_eq]
      unfold argD
      exact le_self_add.trans_eq (lvl_add_mod0 (Ω := stdΩ) (arg0 stdΩ a))
    have hq_pos : 0 < q := by
      obtain ⟨harg_lt, _, harg_eq⟩ := hTa.spec stdLadder
      have hO1_le : Ω₁ ≤ arg0 stdΩ a :=
        (thetaLim_epsilon_iff stdLadder harg_lt).1 ⟨harg_eq.symm ▸ Ea, by
          rw [harg_eq, stdΩ_zero]; exact one_lt_of_eps Ea⟩
      have hO1_le_D : Ω₁ ≤ argD stdΩ a := by
        unfold argD
        have hdiv : 1 ≤ arg0 stdΩ a / Ω₁ := by
          by_contra! hlt
          have hz : arg0 stdΩ a / Ω₁ = 0 := by
            rwa [Order.lt_one_iff] at hlt
          have h1 : arg0 stdΩ a < Ω₁ := by
            have := Ordinal.div_add_mod (arg0 stdΩ a) Ω₁
            rw [hz, mul_zero, zero_add] at this
            rw [← this]
            exact Ordinal.mod_lt _ (stdLadder.pos 1).ne'
          exact h1.not_ge hO1_le
        have := mul_le_mul_right hdiv Ω₁
        rwa [mul_one] at this
      rw [← hargD_eq] at hO1_le_D
      by_contra! hq0
      rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hO1_le_D
      exact (stdLadder.pos 1).not_ge hO1_le_D
    have hTR_q : TRestr stdΩ a q := by
      obtain ⟨_, _, u⟩ := IT.total stdLadder hMa hai halo (argD_mem_TRestr stdLadder hTa)
      have hEa' : (ω : O) ^ baseΩ a 0 = baseΩ a 0 := by rw [baseΩ_zero]; exact Ea
      obtain ⟨_, d, _, v, hd, _⟩ := IT.divideOmega stdLadder hMa hai halo hEa' u (lvl_dvd 0 _)
      have hqd : q = d := by
        simp only [baseΩ_zero] at hd
        rw [show q = argD stdΩ a / Ω₁ from rfl, hd,
          Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
      rw [hqd]
      simpa only [baseΩ_zero] using v.tsub stdLadder hMa hai
    have hlt_next : iotaT stdΩ (baseΩ a) q < nextEps a := by
      have hq_lt_nest : q < nest stdΩ 2 1 := by
        have hq_le_arg : q ≤ arg0 stdΩ a :=
          (Ordinal.le_mul_right q (stdLadder.pos 1)).trans hargD_le
        exact hq_le_arg.trans_lt (arg0_lt_nest_of_lt_towerID Ea haB)
      obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder hMa 1 0
      simp only [Nat.zero_add] at hI
      rw [← nest_baseΩ_one_eq_nextEps Ea, ← iotaT_eq stdLadder hMa hai hI]
      have hTR_q' : TRestr stdΩ (baseΩ a 0) q := by simpa only [baseΩ_zero] using hTR_q
      exact (iotaT_lt_iff stdLadder hMa hai halo hTR_q' (hI.tsub stdLadder hMa hai)).2 hq_lt_nest
    rw [muBase_eq_muTarget]
    exact muTarget_le_muVal_of_below hR Ea haB.le haH
      (fun b hba Eb hbH => ih b hba Eb (hba.trans haB) hbH)
      q hq_pos hargD_le hTR_q hlt_next

/-! ### Section 5: At `BHO`, Unconditional `nativeChainIndex 1 ≤ BHO`, Unconditional `HEIGHT Rich` for 3-Chains, and the Collapsed `BHO_dichotomy` -/

/-- **Theorem 2 (`muBase_le_muVal_at_BHO`):**
If `towerID 1 ≤ nativeChainIndex 1`, then
`nextEps (towerID 1) = muBase 1 (towerID 1) ≤ muVal R (towerID 1)`. -/
theorem muBase_le_muVal_at_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    (hBH : towerID 1 ≤ nativeChainIndex 1) :
    muBase 1 (towerID 1) ≤ muVal R (towerID 1) := by
  let B := towerID 1
  have EB : IsEps B := by rw [show B = thetaSup stdΩ 2 0 from towerID_eq_thetaSup 1]; exact isEps_thetaSup 1
  have hBW : B < oneInf stdΩ := towerID_lt_W 1
  have hMB := baseLadder (.inr EB : IsE1 B)
  have hBi : baseΩ B 0 < oneInf stdΩ := by simpa only [baseΩ_zero] using hBW
  have hBlo : stdΩ 0 ≤ baseΩ B 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps EB).le
  have hargB : arg0 stdΩ B = nest stdΩ 2 1 := by
    have hT := thetaSup_isTheta0 1
    rw [← towerID_eq_thetaSup 1] at hT
    obtain ⟨h1, _, h2⟩ := hT.spec stdLadder
    have h3 : thetaLim stdΩ 0 (arg0 stdΩ B) = thetaLim stdΩ 0 (nest stdΩ 2 1) := by
      rw [h2, towerID_eq_thetaSup 1]
      exact thetaSup_eq_thetaLim_nest 1
    exact (thetaLim_inj stdLadder h1 (nest_lt_thetaLimSup (by omega)) h3).2
  have hN21_eps : IsEps (nest stdΩ 2 1) := (nest_epsilon_generic stdLadder (by omega)).1
  have hO1_lt_N21 : Ω₁ < nest stdΩ 2 1 := (nest_epsilon_generic stdLadder (by omega)).2
  rw [muBase_one_towerID_one]
  -- Show `y < muVal R B` for every `y < nextEps B`, hence `nextEps B ≤ muVal R B`.
  have hne_lim : IsSuccLimit (nextEps B) := isSuccLimit_of_eps (nextEps_isEps B)
  have hle_all : ∀ y < nextEps B, y ≤ muVal R B := by
    intro y hy
    have hy_T : TLim (baseΩ B) 0 y := by
      have hy_lt1 : y < baseΩ B 1 := hy.trans (nextEps_lt_baseΩ_one EB)
      have hne_le_inf : nextEps B ≤ oneInf (baseΩ B) :=
        nextEps_le_of_lt_eps (by simpa only [baseΩ_zero] using Omega_zero_lt_oneInf hMB)
          (opow_oneInf hMB)
      exact (TLim_zero_iff_lt_oneInf hMB hy_lt1).2 (hy.trans_le hne_le_inf)
    obtain ⟨n', q, hIT'⟩ := IT.surj stdLadder hMB hBi hy_T
    have hTR_q : TRestr stdΩ B q := by
      simpa only [baseΩ_zero] using hIT'.tsub stdLadder hMB hBi
    have hy_eq : iotaT stdΩ (baseΩ B) q = y := iotaT_eq stdLadder hMB hBi hIT'
    have hq_lt_N21 : q < nest stdΩ 2 1 := by
      obtain ⟨s, hI⟩ := iota_nest_shift_rel stdLadder hMB 1 0
      simp only [Nat.zero_add] at hI
      have hTR_q' : TRestr stdΩ (baseΩ B 0) q := by simpa only [baseΩ_zero] using hTR_q
      have hlt_iota : iotaT stdΩ (baseΩ B) q < iotaT stdΩ (baseΩ B) (nest stdΩ 2 1) := by
        rw [hy_eq, iotaT_eq stdLadder hMB hBi hI, nest_baseΩ_one_eq_nextEps EB]
        exact hy
      exact (iotaT_lt_iff stdLadder hMB hBi hBlo hTR_q' (hI.tsub stdLadder hMB hBi)).1 hlt_iota
    have hq1_lt_N21 : q + 1 < nest stdΩ 2 1 :=
      (isSuccLimit_of_eps hN21_eps).add_one_lt hq_lt_N21
    have harg_q1 : Ω₁ * (q + 1) ≤ arg0 stdΩ B := by
      rw [hargB]
      exact (mu_mul_closed hN21_eps hO1_lt_N21 hq1_lt_N21).le
    have hTR_1 : TRestr stdΩ (baseΩ B 0) 1 := by
      have h1B : (1 : O) < baseΩ B 0 := by rw [baseΩ_zero]; exact one_lt_of_eps EB
      exact (IT.par (Ω := stdΩ) (Ωα := baseΩ B) h1B).tsub stdLadder hMB hBi
    have hTR_q1 : TRestr stdΩ B (q + 1) :=
      TRestr_add hTR_q (by simpa only [baseΩ_zero] using hTR_1)
    have hiota_q1 : iotaT stdΩ (baseΩ B) (q + 1) < nextEps B := by
      have hTR_q' : TRestr stdΩ (baseΩ B 0) q := by simpa only [baseΩ_zero] using hTR_q
      rw [iotaT_add stdLadder hMB hBi hBlo hTR_q' hTR_1, hy_eq,
        iotaT_eq stdLadder hMB hBi (IT.par (by rw [baseΩ_zero]; exact one_lt_of_eps EB))]
      exact hne_lim.add_one_lt hy
    have hMT := muTarget_le_muVal_of_below hR EB le_rfl hBH
      (fun b hbB Eb hbH => muBase_le_muVal_below_BHO hR Eb hbB hbH)
      (q + 1) (zero_lt_one.trans_le le_add_self) harg_q1 hTR_q1 hiota_q1
    have hy_le_exp : y ≤ iotaT stdΩ (baseΩ B) (limPart (q + 1)) +
        ((chi (baseΩ B) (iotaT stdΩ (baseΩ B) (limPart (q + 1))) : ℕ) : O) + (q + 1) % ω := by
      rw [limPart_add_one, mod_omega0_add_one]
      obtain ⟨c, hc⟩ := exists_lim_nat q
      have hmod_c : q % ω = (c : O) := by
        have hqe : q = ω * (q / ω) + (c : O) := by simpa only [limPart] using hc
        rw [hqe, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 c)]
      have hc_lt_B : (c : O) < baseΩ B 0 := by
        rw [baseΩ_zero]
        exact (natCast_lt_omega0 c).trans_le
          (Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_of_eps EB))
      have hTR_lim' : TRestr stdΩ (baseΩ B 0) (limPart q) := by
        simpa only [baseΩ_zero] using TRestr_limPart_of_TRestr hTR_q
      have hTR_c' : TRestr stdΩ (baseΩ B 0) (c : O) :=
        (IT.par (Ω := stdΩ) (Ωα := baseΩ B) hc_lt_B).tsub stdLadder hMB hBi
      have hy_decomp : y = iotaT stdΩ (baseΩ B) (limPart q) + (c : O) := by
        rw [← hy_eq]
        conv_lhs => rw [hc]
        rw [iotaT_add stdLadder hMB hBi hBlo hTR_lim' hTR_c',
          iotaT_eq stdLadder hMB hBi (IT.par hc_lt_B)]
      rw [hy_decomp, hmod_c, add_assoc]
      exact add_le_add_right
        (le_add_self.trans ((add_le_add_iff_left _).2 (lt_add_one (c : O)).le)) _
    exact (Ordinal.right_le_opow y one_lt_omega0).trans
      ((opow_le_opow_right omega0_pos hy_le_exp).trans hMT)
  by_contra! hlt
  have hlt1 : muVal R B + 1 < nextEps B := hne_lim.add_one_lt hlt
  exact (lt_add_one (muVal R B)).not_ge (hle_all (muVal R B + 1) hlt1)

/-- **Theorem 3 (`nativeChainIndex_one_le_BHO`):**
Unconditionally for every `R : Rows` with `presents (· ≤ 2) false R`,
`nativeChainIndex 1 ≤ towerID 1` (`H ≤ BHO = thetaSup stdΩ 2 0`).
This unconditionally eliminates the `BHO < H` branch of `stops_and_rich_BHO_trichotomy`. -/
theorem nativeChainIndex_one_le_BHO {R : Rows} (hR : presents (· ≤ 2) false R) :
    nativeChainIndex 1 ≤ towerID 1 := by
  by_contra! hgt
  have hmu := muBase_le_muVal_at_BHO hR hgt.le
  rw [muBase_one_towerID_one] at hmu
  have hBA : towerID 1 < A := hgt.trans (nativeChainIndex_lt_A 1)
  have hBeps : (ω : O) ^ towerID 1 = towerID 1 := by
    rw [towerID_eq_thetaSup 1]; exact isEps_thetaSup 1
  have hle : nativeChainIndex 1 ≤ towerID 1 :=
    (nativeChainIndex_one_isLeast_mu hR).2 ⟨hBA, hBeps, hmu⟩
  exact hgt.not_ge hle

/-- **Theorem 4 (`chainValue_three_lt_thetaSup_three`):**
Unconditionally in ZFC for every `R : Rows` with `presents (· ≤ 2) false R`,
`chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) < thetaSup stdΩ 3 0`.
This closes `HEIGHT (Rich)` for 3-chains unconditionally. -/
theorem chainValue_three_lt_thetaSup_three {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) ∧
    chainValue 3 < thetaSup stdΩ 3 0 := by
  have hle : nativeChainIndex 1 ≤ towerID 1 := nativeChainIndex_one_le_BHO hR
  have hne_le : nextEps (nativeChainIndex 1) ≤ nextEps (towerID 1) := by
    rcases hle.lt_or_eq with hlt | heq
    · exact nextEps_le_of_lt_eps (hlt.trans (lt_nextEps (towerID 1))) (nextEps_isEps (towerID 1))
    · rw [heq]
  have hcv_le : chainValue 3 ≤ nextEps (towerID 1) * (ω + 1) := by
    rw [chainValue_three hR]
    exact mul_le_mul_left hne_le (ω + 1)
  exact ⟨hcv_le, hcv_le.trans_lt nextEps_towerID_one_mul_lt_thetaSup_three⟩

/-- **Theorem 5 (`BHO_dichotomy`):**
Collapses `HeightStopsFanTowerBHOBridge.stops_and_rich_BHO_trichotomy` unconditionally
to the exact 2-case dichotomy `H = BHO` vs `H < BHO`. -/
theorem BHO_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let H := nativeChainIndex 1
    let BHO := towerID 1
    (H = BHO ∧
      Stops R BHO ∧
      RnKappaRecursion.kappaVal R BHO = BHO ∧
      HeightStopsTerminalCaps.TerminalCapClosed R BHO ∧
      BHO < Alexander313.Carlson.coreBound ∧
      BHO < chainValue 3 ∧
      ¬ Stops R (nextEps BHO) ∧
      RnKappaRecursion.kappaVal R (nextEps BHO) = nextEps BHO * nextEps BHO ∧
      RnKappaRecursion.kappaVal R (nextEps BHO) =
        Wilken2021W98RecursiveEmptyScopeKappa.fixedOps.kappa [] (nextEps BHO) ∧
      Stops R (nextEps BHO * nextEps BHO)) ∨
    (H < BHO ∧
      HeightStopsNextEpsTower.nextEpsLimit H < BHO ∧
      chainValue 3 < BHO ∧
      ¬ Stops R (nextEps H) ∧
      RnKappaRecursion.kappaVal R (nextEps H) ≠
        Wilken2021W98RecursiveEmptyScopeKappa.fixedOps.kappa [] (nextEps H) ∧
      (∃ k, ∀ n ≥ k, muBase 1 (DotWilkenBridgePairedCofinality.nBase R n) <
        muVal R (DotWilkenBridgePairedCofinality.nBase R n)) ∧
      (Stops R BHO ↔
        BHO = Alexander313.Carlson.coreBound ∨
        (BHO < A ∧ RnKappaRecursion.kappaVal R BHO = BHO) ∨
        (∃! ξ : O, ξ < A ∧ ξ < BHO ∧ HeightChainIndexMuDichotomy.IsEpsLimit ξ ∧
          ξ < muVal R ξ ∧ H < ξ ∧ RnKappaRecursion.kappaVal R ξ = BHO))) := by
  intro H BHO
  rcases stops_and_rich_BHO_trichotomy hR with h1 | h2 | h3
  · exact Or.inl h1
  · exact absurd h2.1 (nativeChainIndex_one_le_BHO hR).not_gt
  · exact Or.inr h3

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) and Axiom Audit -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ ω) = ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint (.oadd nOmega.val 1 .zero) =
      .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by
  decide

/-- Below `ε₀`: `ω ^ ω ≤₁ ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck ⟨.oadd nOmega.val 1 .zero, by decide⟩
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ ω ≤₁ ω ^ ω + ω + 2)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmega_past_wall :
    intervalCheck ⟨.oadd nOmega.val 1 .zero, by decide⟩
      ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = false := by
  decide

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 2)) = ω ^ (ω ^ 2) + ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaSq :
    endpoint (.oadd nOmegaSq.val 1 .zero) =
      .oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val) := by
  decide

end R1CalculatorChecks

end

#print axioms muTarget_le_muVal_of_below
#print axioms muBase_le_muVal_below_BHO
#print axioms muBase_le_muVal_at_BHO
#print axioms nativeChainIndex_one_le_BHO
#print axioms chainValue_three_lt_thetaSup_three
#print axioms BHO_dichotomy
#print axioms r1calc_endpoint_omegaPowOmega
#print axioms r1calc_interval_omegaPowOmega_at_wall
#print axioms r1calc_interval_omegaPowOmega_past_wall
#print axioms r1calc_endpoint_omegaPowOmegaSq

end LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO
