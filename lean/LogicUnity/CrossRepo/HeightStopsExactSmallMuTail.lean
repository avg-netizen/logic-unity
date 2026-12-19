import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.HeightStopsNextEpsTower
import LogicUnity.CrossRepo.HeightRichChain3Tower
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import R1Calculator

/-!
# HEIGHT (`Stops`): Global Multiplicative `κ` Lower Bound, Exact Small-`μ` Tail `κ`-Equality,
Sharp `TerminalCapClosed ↔ lhVal z < L`, and All-Level `towerID (m + 1)` `nextEpsLimit`-Closure

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Unconditional global multiplicative lower bound on `kappaVal R` (every epsilon `z < e < A`):**
   - `lhVal_mul_le_kappaVal`: for every pair of epsilon ordinals `z < e < A`,
     `lhVal z * e ≤ kappaVal R e` and `e ^ (Ordinal.log e (lhVal z) + 1) ≤ kappaVal R e`.
   - `sq_le_kappaVal_of_le_lhVal`: if `z < e < A` are epsilon and `e ≤ lhVal z`, then
     `e * e ≤ kappaVal R e`.
   - `chainValue_mul_le_kappaVal` & `chainValue_mul_le_nativeChainRoot`: for every `n : ℕ` and
     every epsilon `e` with `nativeChainIndex n < e < A`, `chainValue (n + 2) * e ≤ kappaVal R e`;
     in particular `chainValue (n + 2) * nativeChainIndex (n + 1) ≤ nativeChainRoot R (n + 1)`.

2. **Exact transfinite small-`μ` tail `κ`-equality and sharp `TerminalCapClosed`/`Stops` collapse:**
   Upgrades `HeightStopsSmallMuClosure.kappaVal_le_mul_of_smallMu_tail` and
   `kappaVal_at_limit_le_mul_of_smallMu_tail` from `≤` to exact equality `=`:
   - `kappaVal_eq_lhVal_mul_of_smallMu_tail`: on any `IsEpsLimit L ≤ A` with a small-`μ` tail
     `(z, L)` (`z < L` epsilon, `∀ β ∈ (z, L), ω^β = β → muVal R β ≤ β`), every epsilon
     `e ∈ (z, L)` satisfies `kappaVal R e = lhVal z * e = e ^ (Ordinal.log e (lhVal z) + 1)`
     (and at `e = L` when `L < A`).
   - `kappaVal_eq_self_iff_lhVal_lt_of_smallMu_tail` & `stops_iff_lhVal_lt_of_smallMu_tail`:
     for every epsilon `e ∈ (z, L)` (and at `L` when `L < A`), `kappaVal R e = e ↔ lhVal z < e`;
     when `kappaVal R z < e`, `Stops R e ↔ lhVal z < e` (`OpenWall`, `Min1` equivalent).
   - `terminalCapClosed_iff_lhVal_lt_of_smallMu_tail`: for any `IsEpsLimit L ≤ A` with a
     small-`μ` tail `(z, L)` (`z < L` epsilon), `TerminalCapClosed R L ↔ lhVal z < L`
     (sharpening `HeightStopsSmallMuClosure.smallMu_tail_stops_of_single_point` to an exact
     single-wall equivalence at `z`).
   - `smallMu_isEpsLimit_exact_tail`: at any small-`μ` `IsEpsLimit α < A`, there is an epsilon
     `z < α` such that `kappaVal R e = lhVal z * e` for all epsilon `e ∈ (z, α]`, and
     `kappaVal R α = α ↔ lhVal z < α` (equivalently `TerminalCapClosed R α ↔ lhVal z < α`).
   - `log_lhVal_const_on_smallMu_tail`: for any epsilon `e < e'` in a small-`μ` tail `(z, L)`,
     `Ordinal.log e' (lhVal e) = Ordinal.log e' (lhVal z)`.

3. **Uniform `nextEpsLimit`-closure of EVERY positive Wilken tower level `towerID (m + 1)`
   (including `m = 0`, `towerID 1 = BHO`, closing the `m = 0` gap of `HeightStopsNextEpsOrbitLaw`):**
   - `isEpsLimit_thetaLim_two_Omega1_add`: for `α < Ω₁` with `Ω₁ + Ω₁ + α < thetaLimSup stdΩ 1`,
     `thetaLim stdΩ 0 (Ω₁ + Ω₁ + α)` is an `IsEpsLimit` strictly above `α`.
   - `nextEpsLimit_lt_towerID_succ`: for EVERY `m : ℕ` (including `m = 0`) and `α < towerID (m + 1)`,
     `nextEpsLimit α < towerID (m + 1)`.
   - `nextEpsLimit_lt_towerID_one`: explicit `BHO` corollary `∀ α < towerID 1, nextEpsLimit α < towerID 1`.
   - `terminalCapClosed_towerID_succ_iff_nextEpsLimit`: for every `m : ℕ` with `towerID (m + 1) ≤ A`,
     `TerminalCapClosed R (towerID (m + 1)) ↔ ∀ α < towerID (m + 1), (ω : O) ^ α = α → kappaVal R (nextEpsLimit α) < towerID (m + 1)`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsExactSmallMuTail

open Classical Ordinal OriginalProblems.Patterns Set Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A towerID_lt_W towerID_eq_thetaSup)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono
   lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal lhVal_lt_coreBound)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   lhVal_closed_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw (kappaVal_nextEps_eq_lhVal_mul_nextEps)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw (terminalCapClosed_tfae_of_isEpsLimit)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps nativeChainRoot not_stops_in_component_gap)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit isEpsLimit_nextEpsLimit nextEpsLimit_le_of_isEpsLimit nextEps_iter_isEps
   nextEps_iter_lt_nextEpsLimit nextEpsLimit_lt_A nextEps_iter_lt_A)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure
  (mul_eps_eq_of_lt eps_succ_or_isEpsLimit_of_gt kappaVal_le_mul_of_smallMu_tail
   kappaVal_at_limit_le_mul_of_smallMu_tail smallMu_tail_stops_of_single_point
   kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le)
open LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors (small_mu_eventually_bounds_earlier_mu)
open LogicUnity.CrossRepo.DotWilkenBridgeNativeMu (pureMu_eq_omega_at_nextEps)
open LogicUnity.CrossRepo.HeightTowerLocChains
  (nest_isPrincipal nest_lt_thetaLimSup thetaSup_eq_thetaLim_nest)
open LogicUnity.CrossRepo.HeightRichChain3Tower (Omega1_lt_nest_succ)

local notation "Ω₁" => stdΩ 1

/-! ### 1. Ordinal helpers and unconditional global `lhVal z * e ≤ kappaVal R e` lower bound -/

section GlobalLowerBound

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (admissible_epsilon hE).1

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) :
    IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem isSuccLimit_mul_eps {a E : O} (ha : (0 : O) < a) (hE : (ω : O) ^ E = E) :
    IsSuccLimit (a * E) := by
  have hpos : (0 : O) < a * E := by
    rw [← mul_zero a]
    exact (Ordinal.isNormal_mul_right ha).strictMono (eps_pos hE)
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', fun c hc => ?_⟩
  have hlt : c < a * E := hc.lt
  rw [(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit (eps_isSuccLimit hE)] at hlt
  obtain ⟨⟨b, hbE⟩, hcb⟩ := Ordinal.lt_iSup_iff.1 hlt
  exact hc.2 hcb ((Ordinal.isNormal_mul_right ha).strictMono hbE)

/-- For any epsilon ordinal `E` and `0 < x`, `x * E = E ^ (Ordinal.log E x + 1)`. -/
theorem mul_eps_eq_opow_log_succ {x E : O} (hx0 : 0 < x) (hE : (ω : O) ^ E = E) :
    x * E = E ^ (Ordinal.log E x + 1) := by
  have h1E : (1 : O) < E := (admissible_epsilon hE).1
  apply le_antisymm
  · have hlt : x < E ^ (Ordinal.log E x + 1) := Ordinal.lt_opow_succ_log_self h1E x
    have hdiv : x / E ^ Ordinal.log E x < E := by
      rw [← Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos _ (zero_lt_one.trans h1E)).ne']
      simpa [Ordinal.opow_add, Ordinal.opow_one] using hlt
    have hrem : x % E ^ Ordinal.log E x < E ^ Ordinal.log E x :=
      Ordinal.mod_lt x (Ordinal.opow_pos _ (zero_lt_one.trans h1E)).ne'
    have hle : x ≤ E ^ Ordinal.log E x * (x / E ^ Ordinal.log E x + 1) := by
      conv_lhs => rw [← Ordinal.div_add_mod x (E ^ Ordinal.log E x)]
      rw [mul_add, mul_one]
      exact add_le_add_right hrem.le _
    have hq1_lt : x / E ^ Ordinal.log E x + 1 < E := (eps_isSuccLimit hE).add_one_lt hdiv
    have hq1_pos : (0 : O) < x / E ^ Ordinal.log E x + 1 := zero_le.trans_lt (lt_add_one _)
    calc x * E ≤ (E ^ Ordinal.log E x * (x / E ^ Ordinal.log E x + 1)) * E :=
          mul_le_mul_left hle _
      _ = E ^ Ordinal.log E x * ((x / E ^ Ordinal.log E x + 1) * E) := mul_assoc _ _ _
      _ = E ^ Ordinal.log E x * E := by rw [mul_eps_eq_of_lt hq1_pos hq1_lt hE]
      _ = E ^ (Ordinal.log E x + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
  · rw [Ordinal.opow_add, Ordinal.opow_one]
    exact mul_le_mul_left (Ordinal.opow_log_le_self E hx0.ne') E

/-- **Unconditional global multiplicative lower bound on `kappaVal R`:**
for EVERY pair of epsilon ordinals `z < e < A`, `lhVal z * e ≤ kappaVal R e`
(and `e ^ (Ordinal.log e (lhVal z) + 1) ≤ kappaVal R e`). -/
theorem lhVal_mul_le_kappaVal {R : Rows} (hR : presents (· ≤ 2) false R)
    {z e : O} (hz : (ω : O) ^ z = z) (he : (ω : O) ^ e = e) (hze : z < e) (heA : e < A) :
    lhVal z * e ≤ kappaVal R e ∧
      e ^ (Ordinal.log e (lhVal z) + 1) ≤ kappaVal R e := by
  have hmain : ∀ e : O, z < e → e < A → (ω : O) ^ e = e → lhVal z * e ≤ kappaVal R e := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro hze heA he
      rcases eps_succ_or_isEpsLimit_of_gt hz he hze with
        ⟨β, hzβ, hβe, hβep, hnextβ⟩ | helim
      · rcases hzβ.eq_or_lt with rfl | hz_lt_β
        · rw [← hnextβ, (kappaVal_nextEps_eq_lhVal_mul_nextEps hR (hze.trans heA) hz).1]
        · have hβA : β < A := hβe.trans heA
          have hih : lhVal z * β ≤ kappaVal R β := ih β hβe hz_lt_β hβA hβep
          rw [← hnextβ, (kappaVal_nextEps_eq_lhVal_mul_nextEps hR hβA hβep).1]
          calc lhVal z * nextEps β
              = lhVal z * (β * nextEps β) := by
                rw [mul_eps_eq_of_lt (eps_pos hβep) (lt_nextEps β) (nextEps_isEps β)]
            _ = (lhVal z * β) * nextEps β := (mul_assoc _ _ _).symm
            _ ≤ kappaVal R β * nextEps β := mul_le_mul_left hih _
            _ ≤ lhVal β * nextEps β := mul_le_mul_left (kappaVal_le_lhVal hR hβA) _
      · have hlh_pos : (0 : O) < lhVal z :=
          (eps_pos hz).trans_le ((le_kappaVal hR (hze.trans heA)).trans
            (kappaVal_le_lhVal hR (hze.trans heA)))
        rw [(Ordinal.isNormal_mul_right hlh_pos).apply_of_isSuccLimit (eps_isSuccLimit he)]
        refine Ordinal.iSup_le fun ⟨x, hxe⟩ => ?_
        let γ := nextEps (max z x)
        have hγ_lt : γ < e := helim.2 (max z x) (max_lt hze hxe)
        have hz_lt_γ : z < γ := (le_max_left z x).trans_lt (lt_nextEps _)
        have hx_le_γ : x ≤ γ := (le_max_right z x).trans (lt_nextEps _).le
        have hγ_ih : lhVal z * γ ≤ kappaVal R γ :=
          ih γ hγ_lt hz_lt_γ (hγ_lt.trans heA) (nextEps_isEps _)
        exact (mul_le_mul_right hx_le_γ (lhVal z)).trans
          (hγ_ih.trans (kappaVal_strictMono hR hγ_lt heA).le)
  have hle := hmain e hze heA he
  have hlh_pos : (0 : O) < lhVal z :=
    (eps_pos hz).trans_le ((le_kappaVal hR (hze.trans heA)).trans
      (kappaVal_le_lhVal hR (hze.trans heA)))
  exact ⟨hle, (mul_eps_eq_opow_log_succ hlh_pos he).symm ▸ hle⟩

/-- Whenever `z < e < A` are epsilon ordinals and `e ≤ lhVal z`, `kappaVal R e` jumps by at
least a square: `e * e ≤ lhVal z * e ≤ kappaVal R e`. -/
theorem sq_le_kappaVal_of_le_lhVal {R : Rows} (hR : presents (· ≤ 2) false R)
    {z e : O} (hz : (ω : O) ^ z = z) (he : (ω : O) ^ e = e) (hze : z < e) (heA : e < A)
    (hle : e ≤ lhVal z) :
    e * e ≤ kappaVal R e :=
  (mul_le_mul_left hle e).trans (lhVal_mul_le_kappaVal hR hz he hze heA).1

/-- For every `n : ℕ` and every epsilon `e` with `nativeChainIndex n < e < A`,
`chainValue (n + 2) * e ≤ kappaVal R e`. -/
theorem chainValue_mul_le_kappaVal {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {e : O} (he : (ω : O) ^ e = e) (hlt : nativeChainIndex n < e) (heA : e < A) :
    chainValue (n + 2) * e ≤ kappaVal R e := by
  have h := (lhVal_mul_le_kappaVal hR (nativeChainIndex_isEps hR n) he hlt heA).1
  rwa [lhVal_nativeChainIndex n] at h

/-- For every `n : ℕ`, `chainValue (n + 2) * nativeChainIndex (n + 1) ≤ nativeChainRoot R (n + 1)`. -/
theorem chainValue_mul_le_nativeChainRoot {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    chainValue (n + 2) * nativeChainIndex (n + 1) ≤ nativeChainRoot R (n + 1) := by
  have hlt : nativeChainIndex n < nativeChainIndex (n + 1) :=
    (lt_nextEps (nativeChainIndex n)).trans_le
      (HeightStopsChainTower.nextEps_nativeChainIndex_le_succ hR n)
  exact chainValue_mul_le_kappaVal hR n (nativeChainIndex_isEps hR (n + 1)) hlt
    (nativeChainIndex_lt_A (n + 1))

end GlobalLowerBound

/-! ### 2. Exact transfinite small-`μ` tail `κ`-equality and sharp `TerminalCapClosed` / `Stops` collapse -/

section ExactSmallMuTail

/-- **Exact transfinite small-`μ` tail `κ`-equality:** on any `IsEpsLimit L ≤ A` with a small-`μ`
tail `(z, L)` (`z < L` epsilon, `∀ β ∈ (z, L), ω^β = β → muVal R β ≤ β`), EVERY epsilon `e ∈ (z, L)`
satisfies the exact formula `kappaVal R e = lhVal z * e = e ^ (Ordinal.log e (lhVal z) + 1)`
(and `Min1`, `OpenWall`, `Stops`, `< coreBound`). -/
theorem kappaVal_eq_lhVal_mul_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β)
    {e : O} (hze : z < e) (heL : e < L) (he : (ω : O) ^ e = e) :
    kappaVal R e = lhVal z * e ∧
      kappaVal R e = e ^ (Ordinal.log e (lhVal z) + 1) ∧
      Min1 (R 1) (lhVal z * e) ∧
      OpenWall R (lhVal z * e) ∧
      Stops R (lhVal z * e) ∧
      lhVal z * e < coreBound := by
  have heA : e < A := heL.trans_le hLA
  have hzA : z < A := hzL.trans_le hLA
  have hlh_pos : (0 : O) < lhVal z :=
    (eps_pos hz).trans_le ((le_kappaVal hR hzA).trans (kappaVal_le_lhVal hR hzA))
  have he₀_le : nextEps z ≤ e := nextEps_le_of_lt_eps hze he
  have hkeq : kappaVal R e = lhVal z * e := by
    rcases he₀_le.eq_or_lt with rfl | hlt
    · exact (kappaVal_nextEps_eq_lhVal_mul_nextEps hR hzA hz).1
    · apply le_antisymm
      · have hup := kappaVal_le_mul_of_smallMu_tail hR hLlim hLA hzL hsmall e he₀_le heL he
        rw [(kappaVal_nextEps_eq_lhVal_mul_nextEps hR hzA hz).1, mul_assoc,
          mul_eps_eq_of_lt (eps_pos (nextEps_isEps z)) hlt he] at hup
        exact hup
      · exact (lhVal_mul_le_kappaVal hR hz he hze heA).1
  have hlog : kappaVal R e = e ^ (Ordinal.log e (lhVal z) + 1) :=
    hkeq.trans (mul_eps_eq_opow_log_succ hlh_pos he)
  have hmin : Min1 (R 1) (lhVal z * e) := hkeq ▸ (kappaVal_spec hR heA).1
  have hopen : OpenWall R (lhVal z * e) := (min1_iff_openWall hR _).1 hmin
  have hlim_mul : IsSuccLimit (lhVal z * e) := isSuccLimit_mul_eps hlh_pos he
  have hst : Stops R (lhVal z * e) := (stops_iff_min1_of_isSuccLimit hR hlim_mul).2 hmin
  have hltc : lhVal z * e < coreBound := hkeq ▸ kappaVal_lt_coreBound hR heA
  exact ⟨hkeq, hlog, hmin, hopen, hst, hltc⟩

/-- Extension of `kappaVal_eq_lhVal_mul_of_smallMu_tail` to the limit point `L` itself when `L < A`. -/
theorem kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L < A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β) :
    kappaVal R L = lhVal z * L ∧
      kappaVal R L = L ^ (Ordinal.log L (lhVal z) + 1) ∧
      Min1 (R 1) (lhVal z * L) ∧
      OpenWall R (lhVal z * L) ∧
      Stops R (lhVal z * L) ∧
      lhVal z * L < coreBound := by
  have hzA : z < A := hzL.trans hLA
  have hlh_pos : (0 : O) < lhVal z :=
    (eps_pos hz).trans_le ((le_kappaVal hR hzA).trans (kappaVal_le_lhVal hR hzA))
  have hkeq : kappaVal R L = lhVal z * L := by
    apply le_antisymm
    · have hup := kappaVal_at_limit_le_mul_of_smallMu_tail hR hLlim hLA hzL hsmall
      rw [(kappaVal_nextEps_eq_lhVal_mul_nextEps hR hzA hz).1, mul_assoc,
        mul_eps_eq_of_lt (eps_pos (nextEps_isEps z)) (hLlim.2 z hzL) hLlim.1] at hup
      exact hup
    · exact (lhVal_mul_le_kappaVal hR hz hLlim.1 hzL hLA).1
  have hlog : kappaVal R L = L ^ (Ordinal.log L (lhVal z) + 1) :=
    hkeq.trans (mul_eps_eq_opow_log_succ hlh_pos hLlim.1)
  have hmin : Min1 (R 1) (lhVal z * L) := hkeq ▸ (kappaVal_spec hR hLA).1
  have hopen : OpenWall R (lhVal z * L) := (min1_iff_openWall hR _).1 hmin
  have hlim_mul : IsSuccLimit (lhVal z * L) := isSuccLimit_mul_eps hlh_pos hLlim.1
  have hst : Stops R (lhVal z * L) := (stops_iff_min1_of_isSuccLimit hR hlim_mul).2 hmin
  have hltc : lhVal z * L < coreBound := hkeq ▸ kappaVal_lt_coreBound hR hLA
  exact ⟨hkeq, hlog, hmin, hopen, hst, hltc⟩

/-- Exact `κ`-fixity equivalence on any small-`μ` tail `(z, L)`: for every epsilon `e ∈ (z, L)`,
`kappaVal R e = e ↔ lhVal z < e`. -/
theorem kappaVal_eq_self_iff_lhVal_lt_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β)
    {e : O} (hze : z < e) (heL : e < L) (he : (ω : O) ^ e = e) :
    kappaVal R e = e ↔ lhVal z < e := by
  have heA : e < A := heL.trans_le hLA
  have hzA : z < A := hzL.trans_le hLA
  have hlh_pos : (0 : O) < lhVal z :=
    (eps_pos hz).trans_le ((le_kappaVal hR hzA).trans (kappaVal_le_lhVal hR hzA))
  constructor
  · intro hfix
    exact hfix ▸ lhVal_lt_kappaVal_of_lt hR hze heA
  · intro hlt
    rw [(kappaVal_eq_lhVal_mul_of_smallMu_tail hR hLlim hLA hzL hz hsmall hze heL he).1]
    exact mul_eps_eq_of_lt hlh_pos hlt he

/-- Exact `Stops` / `OpenWall` / `Min1` equivalence on any small-`μ` tail `(z, L)` above
`kappaVal R z`: for every epsilon `e ∈ (z, L)` with `kappaVal R z < e`,
`Stops R e ↔ lhVal z < e`. -/
theorem stops_iff_lhVal_lt_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β)
    {e : O} (hze : z < e) (heL : e < L) (he : (ω : O) ^ e = e)
    (hKe : kappaVal R z < e) :
    Stops R e ↔ lhVal z < e := by
  have heA : e < A := heL.trans_le hLA
  have hzA : z < A := hzL.trans_le hLA
  constructor
  · intro hst
    by_contra hnot
    exact not_stops_in_component_gap hR hzA hKe (not_lt.1 hnot) hst
  · intro hlt
    have hfix := (kappaVal_eq_self_iff_lhVal_lt_of_smallMu_tail hR hLlim hLA hzL hz hsmall
      hze heL he).2 hlt
    exact (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit he)).2
      (hfix ▸ (kappaVal_spec hR heA).1)

/-- **Sharp single-wall `TerminalCapClosed` equivalence on any small-`μ` tail `(z, L)`:**
for ANY `IsEpsLimit L ≤ A` (including `L = oneInf stdΩ` or `L = A`) with a small-`μ` tail `(z, L)`
(`z < L` epsilon), `TerminalCapClosed R L ↔ lhVal z < L` (sharpening
`HeightStopsSmallMuClosure.smallMu_tail_stops_of_single_point` to a single wall check at `z`). -/
theorem terminalCapClosed_iff_lhVal_lt_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β) :
    TerminalCapClosed R L ↔ lhVal z < L := by
  constructor
  · intro htc
    exact (lhVal_closed_iff_terminalCapClosed hR hLA hLlim.1).2 htc z hzL
  · intro hlh
    have hzA : z < A := hzL.trans_le hLA
    have hKlt : kappaVal R (nextEps z) < L := by
      rw [(kappaVal_nextEps_eq_lhVal_mul_nextEps hR hzA hz).1]
      exact eps_isPrincipal_mul hLlim.1 hlh (hLlim.2 z hzL)
    exact (smallMu_tail_stops_of_single_point hR hLlim hLA hzL hsmall hKlt).2.2.1

/-- **Exact tail theorem at any small-`μ` epsilon limit `α < A`:** there exists an epsilon `z < α`
such that EVERY epsilon `e ∈ (z, α]` satisfies `kappaVal R e = lhVal z * e`, and
`kappaVal R α = α ↔ lhVal z < α` (equivalently `TerminalCapClosed R α ↔ lhVal z < α`). -/
theorem smallMu_isEpsLimit_exact_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hαlim : IsEpsLimit α) (hαA : α < A) (hsmall : muVal R α ≤ α) :
    ∃ z : O, z < α ∧ (ω : O) ^ z = z ∧
      (∀ e : O, z < e → e ≤ α → (ω : O) ^ e = e → kappaVal R e = lhVal z * e) ∧
      (kappaVal R α = α ↔ lhVal z < α) ∧
      (TerminalCapClosed R α ↔ lhVal z < α) := by
  obtain ⟨z₀, hz₀α, hdom⟩ := small_mu_eventually_bounds_earlier_mu hR hαA hαlim.1 hsmall
  have hμ_lt : muVal R α < α :=
    hsmall.lt_of_ne (DotWilkenHeight.epsilon_mu_ne_base hR hαA hαlim.1)
  let z := nextEps (max z₀ (muVal R α))
  have hzα : z < α := hαlim.2 _ (max_lt hz₀α hμ_lt)
  have hzep : (ω : O) ^ z = z := nextEps_isEps _
  have htail : ∀ β : O, z < β → β < α → (ω : O) ^ β = β → muVal R β ≤ β := by
    intro β hzβ hβα hβep
    have hz₀β : z₀ < β := (le_max_left z₀ (muVal R α)).trans_lt ((lt_nextEps _).trans hzβ)
    have hμβ : muVal R α < β := (le_max_right z₀ (muVal R α)).trans_lt ((lt_nextEps _).trans hzβ)
    exact (hdom β hz₀β hβα hβep).trans hμβ.le
  have hall : ∀ e : O, z < e → e ≤ α → (ω : O) ^ e = e → kappaVal R e = lhVal z * e := by
    intro e hze heα heep
    rcases heα.eq_or_lt with rfl | hlt
    · exact (kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail hR hαlim hαA hzα hzep htail).1
    · exact (kappaVal_eq_lhVal_mul_of_smallMu_tail hR hαlim hαA.le hzα hzep htail hze hlt heep).1
  have hlh_pos : (0 : O) < lhVal z :=
    (eps_pos hzep).trans_le ((le_kappaVal hR (hzα.trans hαA)).trans
      (kappaVal_le_lhVal hR (hzα.trans hαA)))
  have hfix_iff : kappaVal R α = α ↔ lhVal z < α := by
    constructor
    · intro hfix
      exact hfix ▸ lhVal_lt_kappaVal_of_lt hR hzα hαA
    · intro hlt
      rw [hall α hzα le_rfl hαlim.1]
      exact mul_eps_eq_of_lt hlh_pos hlt hαlim.1
  have htc_iff : TerminalCapClosed R α ↔ lhVal z < α :=
    terminalCapClosed_iff_lhVal_lt_of_smallMu_tail hR hαlim hαA.le hzα hzep htail
  exact ⟨z, hzα, hzep, hall, hfix_iff, htc_iff⟩

/-- **`Ordinal.log` constancy along any small-`μ` tail `(z, L)`:** for any epsilon `e < e'` in
`(z, L)`, `Ordinal.log e' (lhVal e) = Ordinal.log e' (lhVal z)`. -/
theorem log_lhVal_const_on_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L) (hz : (ω : O) ^ z = z)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β)
    {e e' : O} (hze : z < e) (hee' : e < e') (he'L : e' < L)
    (he : (ω : O) ^ e = e) (he' : (ω : O) ^ e' = e') :
    Ordinal.log e' (lhVal e) = Ordinal.log e' (lhVal z) := by
  have heL : e < L := hee'.trans he'L
  have heA : e < A := heL.trans_le hLA
  have hzA : z < A := hzL.trans_le hLA
  have h1e' : (1 : O) < e' := (admissible_epsilon he').1
  have hlh_z_pos : (0 : O) < lhVal z :=
    (eps_pos hz).trans_le ((le_kappaVal hR hzA).trans (kappaVal_le_lhVal hR hzA))
  have hlh_e_pos : (0 : O) < lhVal e :=
    (eps_pos he).trans_le ((le_kappaVal hR heA).trans (kappaVal_le_lhVal hR heA))
  have hke : kappaVal R e = lhVal z * e :=
    (kappaVal_eq_lhVal_mul_of_smallMu_tail hR hLlim hLA hzL hz hsmall hze heL he).1
  have hsm_e : muVal R e ≤ e := hsmall e hze heL he
  have hup_lh : lhVal e < lhVal z * (e * e) := by
    have h1 := lhVal_lt_kappa_mul_base_of_mu_le hR heA he hsm_e
    rwa [hke, mul_assoc] at h1
  have hlo_lh : lhVal z ≤ lhVal e :=
    (lhVal_lt_kappaVal_of_lt hR hze heA).le.trans (kappaVal_le_lhVal hR heA)
  apply le_antisymm
  · have hesq : e * e < e' := eps_isPrincipal_mul he' hee' hee'
    have hmul_lt : lhVal e < lhVal z * e' :=
      hup_lh.trans ((Ordinal.isNormal_mul_right hlh_z_pos).strictMono hesq)
    rw [mul_eps_eq_opow_log_succ hlh_z_pos he'] at hmul_lt
    have hlog_lt : Ordinal.log e' (lhVal e) < Ordinal.log e' (lhVal z) + 1 := by
      by_contra hnot
      exact hmul_lt.not_ge ((Ordinal.opow_le_opow_right (eps_pos he') (not_lt.1 hnot)).trans
        (Ordinal.opow_log_le_self e' hlh_e_pos.ne'))
    exact Order.le_of_lt_add_one hlog_lt
  · exact Ordinal.log_mono_right e' hlo_lh

end ExactSmallMuTail

/-! ### 3. Uniform `nextEpsLimit`-closure of EVERY `towerID (m + 1)` (including `towerID 1 = BHO`) -/

section TowerIDNextEpsLimitClosure

private theorem TLim_Omega1 : TLim stdΩ 1 Ω₁ := by
  rw [← thetaLim_zero stdLadder 1]
  exact TLim.high le_rfl (stdLadder.pos _) (TLim.lowΩ (stdLadder.pos 1))

private theorem TLim_two_Omega1 : TLim stdΩ 1 (Ω₁ + Ω₁) :=
  TLim.add TLim_Omega1 TLim_Omega1

private theorem starLim_two_Omega1 : starLim stdΩ 0 (Ω₁ + Ω₁) = 0 := by
  apply le_antisymm _ zero_le
  have h := starLim_add_le (m := 0) stdLadder TLim_Omega1 TLim_Omega1
  rw [starLim_Omega1 stdLadder, max_self] at h
  exact h

/-- For every `α < Ω₁` with `Ω₁ + Ω₁ + α < thetaLimSup stdΩ 1`,
`E := thetaLim stdΩ 0 (Ω₁ + Ω₁ + α)` is an epsilon limit (`IsEpsLimit E`) strictly above `α`. -/
theorem isEpsLimit_thetaLim_two_Omega1_add {α : O} (hα : α < Ω₁)
    (hdom : Ω₁ + Ω₁ + α < thetaLimSup stdΩ 1) :
    IsEpsLimit (thetaLim stdΩ 0 (Ω₁ + Ω₁ + α)) ∧
      α < thetaLim stdΩ 0 (Ω₁ + Ω₁ + α) := by
  let E := thetaLim stdΩ 0 (Ω₁ + Ω₁ + α)
  have hdvd : Ω₁ ∣ Ω₁ + Ω₁ := dvd_add (dvd_refl Ω₁) (dvd_refl Ω₁)
  have hα_lt_E : α < E := lt_thetaLim_add stdLadder hdvd hα hdom
  have hE_ep : (ω : O) ^ E = E := by
    have hge : Ω₁ ≤ Ω₁ + Ω₁ + α := le_self_add.trans le_self_add
    exact ((thetaLim_epsilon_iff (m := 0) stdLadder hdom).2 hge).1
  have hE_lim : IsEpsLimit E := by
    refine ⟨hE_ep, fun x hx => ?_⟩
    have hx_lt_Omega1 : x < Ω₁ := hx.trans (thetaLim_lt stdLadder hdom)
    have hsum_lt : Ω₁ + x < Ω₁ + Ω₁ + α :=
      ((Ordinal.isNormal_add_right Ω₁).strictMono hx_lt_Omega1).trans_le le_self_add
    have hdom_x : Ω₁ + x < thetaLimSup stdΩ 1 := hsum_lt.trans hdom
    have hx_lt_e : x < thetaLim stdΩ 0 (Ω₁ + x) :=
      lt_thetaLim_add stdLadder (dvd_refl Ω₁) hx_lt_Omega1 hdom_x
    have he_ep : (ω : O) ^ thetaLim stdΩ 0 (Ω₁ + x) = thetaLim stdΩ 0 (Ω₁ + x) :=
      ((thetaLim_epsilon_iff (m := 0) stdLadder hdom_x).2 le_self_add).1
    have hstar_x : starLim stdΩ 0 (Ω₁ + x) < E := by
      have hle := starLim_add_low stdLadder TLim_Omega1 hx_lt_Omega1
      rw [starLim_Omega1 stdLadder, max_eq_right (zero_le : (0 : O) ≤ x)] at hle
      exact hle.trans_lt hx
    have he_lt_E : thetaLim stdΩ 0 (Ω₁ + x) < E :=
      thetaLim_lt_of_lt (m := 0) stdLadder hdom_x hdom hsum_lt hstar_x
    exact (nextEps_le_of_lt_eps hx_lt_e he_ep).trans_lt he_lt_E
  exact ⟨hE_lim, hα_lt_E⟩

/-- **Uniform `nextEpsLimit`-closure of EVERY positive Wilken tower level `towerID (m + 1)`**
(including `m = 0`, `towerID 1 = BHO`, closing the `m = 0` gap of `HeightStopsNextEpsOrbitLaw`). -/
theorem nextEpsLimit_lt_towerID_succ (m : ℕ) {α : O} (hα : α < towerID (m + 1)) :
    nextEpsLimit α < towerID (m + 1) := by
  have hσ : α < Ω₁ := hα.trans ((towerID_lt_W (m + 1)).trans (oneInf_lt stdLadder))
  have hnest_gt : Ω₁ < nest stdΩ (m + 2) 1 := Omega1_lt_nest_succ m
  have htwo_lt : Ω₁ + Ω₁ < nest stdΩ (m + 2) 1 := nest_isPrincipal hnest_gt hnest_gt
  have hα_lt_nest : α < nest stdΩ (m + 2) 1 := hσ.trans hnest_gt
  have hsum_lt_nest : Ω₁ + Ω₁ + α < nest stdΩ (m + 2) 1 :=
    nest_isPrincipal htwo_lt hα_lt_nest
  have hdom_nest : nest stdΩ (m + 2) 1 < thetaLimSup stdΩ 1 :=
    nest_lt_thetaLimSup (n := m + 2) (m := 1) (by omega)
  have hdom_sum : Ω₁ + Ω₁ + α < thetaLimSup stdΩ 1 := hsum_lt_nest.trans hdom_nest
  obtain ⟨hE_lim, hα_lt_E⟩ := isEpsLimit_thetaLim_two_Omega1_add hσ hdom_sum
  have hstar_lt : starLim stdΩ 0 (Ω₁ + Ω₁ + α) < thetaLim stdΩ 0 (nest stdΩ (m + 2) 1) := by
    have hle := starLim_add_low stdLadder TLim_two_Omega1 hσ
    rw [starLim_two_Omega1, max_eq_right (zero_le : (0 : O) ≤ α)] at hle
    rw [← thetaSup_eq_thetaLim_nest (m + 1), ← towerID_eq_thetaSup (m + 1)]
    exact hle.trans_lt hα
  have hE_lt : thetaLim stdΩ 0 (Ω₁ + Ω₁ + α) < towerID (m + 1) := by
    rw [towerID_eq_thetaSup (m + 1), thetaSup_eq_thetaLim_nest (m + 1)]
    exact thetaLim_lt_of_lt (m := 0) stdLadder hdom_sum hdom_nest hsum_lt_nest hstar_lt
  exact (nextEpsLimit_le_of_isEpsLimit hE_lim hα_lt_E).trans_lt hE_lt

/-- Explicit `BHO` corollary: `towerID 1` is closed under `nextEpsLimit`. -/
theorem nextEpsLimit_lt_towerID_one {α : O} (hα : α < towerID 1) :
    nextEpsLimit α < towerID 1 :=
  nextEpsLimit_lt_towerID_succ 0 hα

/-- For EVERY `m : ℕ` with `towerID (m + 1) ≤ A` (including `m = 0`, `towerID 1 = BHO`),
`TerminalCapClosed R (towerID (m + 1))` holds iff every epsilon `α < towerID (m + 1)`
satisfies `kappaVal R (nextEpsLimit α) < towerID (m + 1)`. -/
theorem terminalCapClosed_towerID_succ_iff_nextEpsLimit
    {R : Rows} (hR : presents (· ≤ 2) false R) (m : ℕ)
    (hTleA : towerID (m + 1) ≤ A) :
    TerminalCapClosed R (towerID (m + 1)) ↔
      ∀ α < towerID (m + 1), (ω : O) ^ α = α → kappaVal R (nextEpsLimit α) < towerID (m + 1) := by
  have hTlim : IsEpsLimit (towerID (m + 1)) := by
    refine ⟨?_, fun x hx => HeightRichChain3Tower.nextEps_lt_towerID_succ m hx⟩
    rw [towerID_eq_thetaSup (m + 1)]
    exact HeightTowerLocChains.isEps_thetaSup (m + 1)
  have htfae := terminalCapClosed_tfae_of_isEpsLimit hR hTleA hTlim
  constructor
  · intro htc α hαT hαep
    have hlh : lhVal α < towerID (m + 1) := htfae.2.1.1 (htfae.1.1 htc) α hαT hαep
    have hLlt : nextEpsLimit α < towerID (m + 1) := nextEpsLimit_lt_towerID_succ m hαT
    have hLA : nextEpsLimit α < A := hLlt.trans_le hTleA
    have hsmall : ∀ β : O, α < β → β < nextEpsLimit α → (ω : O) ^ β = β → muVal R β ≤ β := by
      intro β hαβ hβL hβep
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hβL
      -- Every epsilon β ∈ (α, nextEpsLimit α) is a successor epsilon `nextEps^[j + 1] α`.
      have hsucc : ∃ j : ℕ, β = nextEps^[j + 1] α := by
        induction k with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hk
          exact absurd (hαβ.trans hk) (lt_irrefl _)
        | succ k ih =>
          rcases lt_or_ge β (nextEps^[k] α) with hlt | hge
          · exact ih hlt
          · rcases hge.eq_or_lt with rfl | hgt
            · cases k with
              | zero => exact absurd hαβ (lt_irrefl _)
              | succ j => exact ⟨j, rfl⟩
            · have hle : nextEps^[k + 1] α ≤ β := by
                rw [Function.iterate_succ_apply']
                exact nextEps_le_of_lt_eps hgt hβep
              exact absurd (hle.trans_lt hk) (lt_irrefl _)
      obtain ⟨j, rfl⟩ := hsucc
      rw [Function.iterate_succ_apply',
        pureMu_eq_omega_at_nextEps hR (nextEps_iter_lt_A hR (hαT.trans_le hTleA) j)]
      have h1 : (1 : O) < nextEps (nextEps^[j] α) := (admissible_epsilon (nextEps_isEps _)).1
      calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
        _ ≤ (ω : O) ^ nextEps (nextEps^[j] α) :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos h1.le
        _ = nextEps (nextEps^[j] α) := nextEps_isEps _
    rw [(kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail hR (isEpsLimit_nextEpsLimit α) hLA
      (HeightStopsNextEpsTower.lt_nextEpsLimit α) hαep hsmall).1]
    exact eps_isPrincipal_mul hTlim.1 hlh hLlt
  · intro h
    refine htfae.1.2 (htfae.2.1.2 fun α hαT hαep => ?_)
    have hLlt : nextEpsLimit α < towerID (m + 1) := nextEpsLimit_lt_towerID_succ m hαT
    have hLA : nextEpsLimit α < A := hLlt.trans_le hTleA
    have h1 : (1 : O) ≤ nextEpsLimit α :=
      (admissible_epsilon (isEpsLimit_nextEpsLimit α).1).1.le
    have hle : lhVal α ≤ lhVal α * nextEpsLimit α := by
      simpa [mul_one] using mul_le_mul_right h1 (lhVal α)
    have hlow := (lhVal_mul_le_kappaVal hR hαep (isEpsLimit_nextEpsLimit α).1
      (HeightStopsNextEpsTower.lt_nextEpsLimit α) hLA).1
    exact (hle.trans hlow).trans_lt (h α hαT hαep)

end TowerIDNextEpsLimitClosure

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaAddTwo : NONote := ⟨.oadd nOne.val 1 nTwo.val, by decide⟩
private def nOmegaMulTwo : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω + 2)) = ω ^ (ω + 2) + ω + 3` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaAddTwo :
    endpoint (.oadd nOmegaAddTwo.val 1 .zero) =
      .oadd nOmegaAddTwo.val 1 (.oadd nOne.val 1 nThree.val) := by
  decide

/-- Below `ε₀`: `ω ^ (ω + 2) ≤₁ ω ^ (ω + 2) + ω + 3` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaAddTwo_at_wall :
    intervalCheck ⟨.oadd nOmegaAddTwo.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaAddTwo.val 1 (.oadd nOne.val 1 nThree.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ (ω + 2) ≤₁ ω ^ (ω + 2) + ω + 4)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaAddTwo_past_wall :
    intervalCheck ⟨.oadd nOmegaAddTwo.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaAddTwo.val 1 (.oadd nOne.val 1 (.oadd .zero 4 .zero)), by decide⟩ = false := by
  decide

/-- Below `ε₀`: `endpoint (ω ^ (ω · 2)) = ω ^ (ω · 2) + ω · 2 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMulTwo :
    endpoint (.oadd nOmegaMulTwo.val 1 .zero) =
      .oadd nOmegaMulTwo.val 1 (.oadd nOne.val 2 nOne.val) := by
  decide

/-- Below `ε₀`: `ω ^ (ω · 2) ≤₁ ω ^ (ω · 2) + ω · 2 + 1` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaMulTwo_at_wall :
    intervalCheck ⟨.oadd nOmegaMulTwo.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaMulTwo.val 1 (.oadd nOne.val 2 nOne.val), by decide⟩ = true := by
  decide

/-- Below `ε₀`: `¬ (ω ^ (ω · 2) ≤₁ ω ^ (ω · 2) + ω · 2 + 2)` (`by decide`). -/
theorem r1calc_interval_omegaPowOmegaMulTwo_past_wall :
    intervalCheck ⟨.oadd nOmegaMulTwo.val 1 .zero, by decide⟩
      ⟨.oadd nOmegaMulTwo.val 1 (.oadd nOne.val 2 nTwo.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms mul_eps_eq_opow_log_succ
#print axioms lhVal_mul_le_kappaVal
#print axioms sq_le_kappaVal_of_le_lhVal
#print axioms chainValue_mul_le_kappaVal
#print axioms chainValue_mul_le_nativeChainRoot
#print axioms kappaVal_eq_lhVal_mul_of_smallMu_tail
#print axioms kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail
#print axioms kappaVal_eq_self_iff_lhVal_lt_of_smallMu_tail
#print axioms stops_iff_lhVal_lt_of_smallMu_tail
#print axioms terminalCapClosed_iff_lhVal_lt_of_smallMu_tail
#print axioms smallMu_isEpsLimit_exact_tail
#print axioms log_lhVal_const_on_smallMu_tail
#print axioms isEpsLimit_thetaLim_two_Omega1_add
#print axioms nextEpsLimit_lt_towerID_succ
#print axioms nextEpsLimit_lt_towerID_one
#print axioms terminalCapClosed_towerID_succ_iff_nextEpsLimit
#print axioms r1calc_endpoint_omegaPowOmegaAddTwo
#print axioms r1calc_interval_omegaPowOmegaAddTwo_at_wall
#print axioms r1calc_interval_omegaPowOmegaAddTwo_past_wall
#print axioms r1calc_endpoint_omegaPowOmegaMulTwo
#print axioms r1calc_interval_omegaPowOmegaMulTwo_at_wall
#print axioms r1calc_interval_omegaPowOmegaMulTwo_past_wall

end LogicUnity.CrossRepo.HeightStopsExactSmallMuTail
