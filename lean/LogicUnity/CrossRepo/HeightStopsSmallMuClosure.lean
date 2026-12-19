import LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
import LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.RelativeEdgeStopsPure
import R1Calculator

/-!
# HEIGHT (`Stops`): Small-`μ` Tail `κ`-Linearity, Single-Point `Stops` Collapse,
Self-Exceeding-`μ` Dichotomy, and the Exact Three-Threshold Epsilon Landmark Ladder

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Exact small-`μ` `nextEps` multiplicative law:**
   - `kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le`: for every epsilon ordinal `α < A`
     with `muVal R α ≤ α`, `kappaVal R (nextEps α) = kappaVal R α * nextEps α`.
   - `lhVal_lt_nextEps_of_mu_le_of_kappa_lt`: if additionally `kappaVal R α < nextEps α`
     (in particular when `kappaVal R α = α`), then `lhVal α < nextEps α`,
     `kappaVal R (nextEps α) = nextEps α`, `Min1 (R 1) (nextEps α)`, `OpenWall R (nextEps α)`,
     `Stops R (nextEps α)`, and `nextEps α < coreBound`.

2. **Transfinite small-`μ` tail `κ`-linearity and single-point `Stops` collapse:**
   - `kappaVal_le_mul_of_smallMu_tail`: on any `IsEpsLimit L ≤ A` with a small-`μ` tail
     `(z, L)` (`∀ β ∈ (z, L), ω^β = β → muVal R β ≤ β`), letting `e₀ := nextEps z < L` and
     `K₀ := kappaVal R e₀`, every epsilon `e ∈ [e₀, L)` satisfies `kappaVal R e ≤ K₀ * e`
     (and at `L` itself when `L < A`).
   - `smallMu_tail_stops_of_single_point`: checking `kappaVal R (nextEps z) < L` at the
     single point `e₀ = nextEps z` forces `kappaVal R e = e` (`OpenWall`, `Stops`) for every
     epsilon `e ∈ (kappaVal R e₀, L)`, `∀ s < L, lhVal s < L`, `TerminalCapClosed R L`,
     `Min1 (R 1) L`, `OpenWall R L`, `Stops R L`, and `L ≤ coreBound`.
   - `smallMu_isEpsLimit_single_point_collapse`: at any small-`μ` `IsEpsLimit α < A`,
     combining `DotWilkenBridgeCofinalDonors.small_mu_eventually_bounds_earlier_mu` with the
     tail theorem yields an explicit epsilon `e₀ < α` with `kappaVal R α ≤ kappaVal R e₀ * α`
     and `kappaVal R α = α ↔ kappaVal R e₀ < α`.
   - `smallMu_interval_propagation`: if `a < L ≤ A` is epsilon with `kappaVal R a = a` and
     every epsilon `e ∈ [a, L)` has `muVal R e ≤ e`, then every epsilon `e ∈ [a, L)` is
     `κ`-fixed (`Stops`, `OpenWall`), and if `IsEpsLimit L` then `Stops R L` and `L ≤ coreBound`
     (yielding `A = coreBound` when `L = A`).

3. **Unconditional self-exceeding-`μ` / single-jump dichotomy and three-threshold landmark ladder:**
   - `not_terminalCapClosed_dichotomy`: if `IsEpsLimit L ≤ A` fails `TerminalCapClosed R L`,
     then for every `z < L`, either `L ≤ kappaVal R (nextEps z)` or there is a self-exceeding
     epsilon `β ∈ (z, L)` (`β < muVal R β`).
   - `gamma0_isLeast_self_exceeding_mu`: `Γ₀` is the exact least self-exceeding epsilon `< A`.
   - `gamma0_lt_nativeChainIndex_one`: unconditionally `Γ₀ < nativeChainIndex 1`.
   - `nextEps_alpha1_isLeast_non_fixed_kappa` and `nextEps_alpha1_isLeast_non_stops_eps`:
     `α₁⁺ = nextEps (nativeChainIndex 1)` is unconditionally both the least non-`κ`-fixed
     epsilon `< A` and the least non-`Stops` (non-`OpenWall`, non-`Min1`) epsilon `< A`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsSmallMuClosure

open Classical Ordinal OriginalProblems.Patterns Set Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A towerID_lt_W)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono
   lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal lhVal_lt_coreBound)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit stops_of_min1_of_isSuccLimit oneInf_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   lhVal_closed_iff_terminalCapClosed stops_and_walls_of_terminalCapClosed_le)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_oneInf isEpsLimit_A stops_and_walls_of_eps_le_nativeChainIndex_one)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw (kappaVal_nextEps_eq_lhVal_mul_nextEps)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (terminalCapClosed_tfae_of_isEpsLimit kappaVal_nextEps_nativeChainIndex_one_eq)
open LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
  (kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (not_stops_in_component_gap nextEps_lt_A)
open LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
  (lhVal_lt_kappa_mul_base_of_mu_le)
open LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
  (small_mu_eventually_bounds_earlier_mu gamma0_mu_match_of_cofinal_smaller_mu)
open LogicUnity.CrossRepo.DotWilkenBridgeVeblenCofinality
  (cofinal_native_mu_below_gamma0)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nativeChainIndex_one_isLeast_mu kappa_nativeChainIndex_one_fixed chainValue_three)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RelativeEdgeStops (lhVal_alpha1Plus_lt)

/-! ### 1. Ordinal helpers and exact small-`μ` `nextEps` multiplicative law -/

section SmallMuNextEps

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
    (zero_lt_one.trans (admissible_epsilon hE).1)

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) :
    IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem add_eps_eq_of_lt {a E : O} (haE : a < E) (hE : (ω : O) ^ E = E) :
    a + E = E := by
  have hprin : IsPrincipal (· + ·) E := hE ▸ Ordinal.isPrincipal_add_omega0_opow E
  apply le_antisymm
  · rw [(Ordinal.isNormal_add_right a).apply_of_isSuccLimit (eps_isSuccLimit hE)]
    exact Ordinal.iSup_le fun ⟨b, hb⟩ => (hprin haE hb).le
  · exact le_add_self

/-- For any epsilon ordinal `E` and `0 < x < E`, we have `x * E = E`. -/
theorem mul_eps_eq_of_lt {x E : O} (hx0 : 0 < x) (hxE : x < E) (hE : (ω : O) ^ E = E) :
    x * E = E := by
  apply le_antisymm
  · rw [← hE]
    have hlog : Ordinal.log ω x < E := (Ordinal.log_le_self ω x).trans_lt hxE
    have h1 : Ordinal.log ω x + 1 < E := (eps_isSuccLimit hE).add_one_lt hlog
    calc x * (ω : O) ^ E
        ≤ (ω : O) ^ (Ordinal.log ω x + 1) * (ω : O) ^ E :=
          mul_le_mul_left (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 x).le _
      _ = (ω : O) ^ (Ordinal.log ω x + 1 + E) := (Ordinal.opow_add ω _ _).symm
      _ = (ω : O) ^ E := by rw [add_eps_eq_of_lt h1 hE]
  · simpa [one_mul] using mul_le_mul_left (Order.one_le_iff_pos.2 hx0) E

/-- **Exact small-`μ` `nextEps` multiplicative law:** for every epsilon ordinal `α < A`
with `muVal R α ≤ α`, `kappaVal R (nextEps α) = kappaVal R α * nextEps α`. -/
theorem kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le
    {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hsmall : muVal R α ≤ α) :
    kappaVal R (nextEps α) = kappaVal R α * nextEps α := by
  rw [(kappaVal_nextEps_eq_lhVal_mul_nextEps hR hαA hαep).1]
  apply le_antisymm
  · have hlt : lhVal α < kappaVal R α * α :=
      lhVal_lt_kappa_mul_base_of_mu_le hR hαA hαep hsmall
    have hα0 : 0 < α := zero_lt_one.trans (admissible_epsilon hαep).1
    have hmul : α * nextEps α = nextEps α :=
      mul_eps_eq_of_lt hα0 (lt_nextEps α) (nextEps_isEps α)
    calc lhVal α * nextEps α
        ≤ (kappaVal R α * α) * nextEps α := mul_le_mul_left hlt.le _
      _ = kappaVal R α * (α * nextEps α) := mul_assoc _ _ _
      _ = kappaVal R α * nextEps α := by rw [hmul]
  · exact mul_le_mul_left (kappaVal_le_lhVal hR hαA) _

/-- At any small-`μ` epsilon `α < A` with `kappaVal R α < nextEps α`, `lhVal α < nextEps α`
and `kappaVal R` fixes `nextEps α`, making `nextEps α` a native `Min1` / `OpenWall` / `Stops`
point strictly below `coreBound`. -/
theorem lhVal_lt_nextEps_of_mu_le_of_kappa_lt
    {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hsmall : muVal R α ≤ α)
    (hkap : kappaVal R α < nextEps α) :
    lhVal α < nextEps α ∧
      kappaVal R (nextEps α) = nextEps α ∧
      Min1 (R 1) (nextEps α) ∧
      OpenWall R (nextEps α) ∧
      Stops R (nextEps α) ∧
      nextEps α < coreBound := by
  have hEep : (ω : O) ^ nextEps α = nextEps α := nextEps_isEps α
  have hEA : nextEps α < A := nextEps_lt_A hR hαA
  have hlh : lhVal α < nextEps α :=
    (lhVal_lt_kappa_mul_base_of_mu_le hR hαA hαep hsmall).trans
      (eps_isPrincipal_mul hEep hkap (lt_nextEps α))
  have hK0 : 0 < kappaVal R α := zero_lt_one.trans (native_kappa_gt_one hR hαA hαep)
  have hkeq : kappaVal R (nextEps α) = nextEps α := by
    rw [kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le hR hαA hαep hsmall]
    exact mul_eps_eq_of_lt hK0 hkap hEep
  have hmin : Min1 (R 1) (nextEps α) := hkeq ▸ (kappaVal_spec hR hEA).1
  have hopen : OpenWall R (nextEps α) := (min1_iff_openWall hR _).1 hmin
  have hst : Stops R (nextEps α) :=
    (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit hEep)).2 hmin
  have hltc : nextEps α < coreBound := hkeq ▸ kappaVal_lt_coreBound hR hEA
  exact ⟨hlh, hkeq, hmin, hopen, hst, hltc⟩

/-- Specialization of `lhVal_lt_nextEps_of_mu_le_of_kappa_lt` when `kappaVal R α = α`. -/
theorem kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le
    {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hsmall : muVal R α ≤ α)
    (hfix : kappaVal R α = α) :
    lhVal α < nextEps α ∧
      kappaVal R (nextEps α) = nextEps α ∧
      OpenWall R (nextEps α) ∧
      Stops R (nextEps α) := by
  have h := lhVal_lt_nextEps_of_mu_le_of_kappa_lt hR hαA hαep hsmall
    (hfix.symm ▸ lt_nextEps α)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end SmallMuNextEps

/-! ### 2. Transfinite small-`μ` tail `κ`-linearity and single-point `Stops` collapse -/

section SmallMuTailCollapse

/-- Every epsilon ordinal strictly above an epsilon ordinal `e₀` is either `nextEps β` for an
epsilon ordinal `β ∈ [e₀, e)` or an epsilon limit (`IsEpsLimit e`). -/
theorem eps_succ_or_isEpsLimit_of_gt {e₀ e : O}
    (he₀ : (ω : O) ^ e₀ = e₀) (he : (ω : O) ^ e = e) (hlt : e₀ < e) :
    (∃ β : O, e₀ ≤ β ∧ β < e ∧ (ω : O) ^ β = β ∧ nextEps β = e) ∨ IsEpsLimit e := by
  let S : Set O := {β : O | β < e ∧ (ω : O) ^ β = β}
  have hne : S.Nonempty := ⟨e₀, hlt, he₀⟩
  have hbdd : BddAbove S := ⟨e, fun _ h => h.1.le⟩
  let s : O := sSup S
  have hs_le : s ≤ e := csSup_le hne (fun _ h => h.1.le)
  rcases hs_le.eq_or_lt with hs_eq | hs_lt
  · right
    refine ⟨he, fun x hx => ?_⟩
    rw [← hs_eq] at hx
    obtain ⟨β, hβS, hxβ⟩ := (lt_csSup_iff hbdd hne).1 hx
    exact (nextEps_le_of_lt_eps hxβ hβS.2).trans_lt hβS.1
  · left
    have hs_ep : (ω : O) ^ s = s := by
      apply le_antisymm
      · rcases Ordinal.zero_or_succ_or_isSuccLimit s with h0 | ⟨u, hu⟩ | hlim
        · have hs_pos : 0 < s :=
            (zero_lt_one.trans (admissible_epsilon he₀).1).trans_le (le_csSup hbdd ⟨hlt, he₀⟩)
          exact absurd h0 hs_pos.ne'
        · have hult : u < s := hu ▸ lt_add_one u
          obtain ⟨β, hβS, huβ⟩ := (lt_csSup_iff hbdd hne).1 hult
          have hβ_eq : β = s := le_antisymm (le_csSup hbdd hβS)
            (hu.symm ▸ Order.add_one_le_of_lt huβ)
          exact hβ_eq ▸ hβS.2.le
        · rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
          refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
          obtain ⟨β, hβS, hxβ⟩ := (lt_csSup_iff hbdd hne).1 hx
          calc (ω : O) ^ x ≤ (ω : O) ^ β := Ordinal.opow_le_opow_right Ordinal.omega0_pos hxβ.le
            _ = β := hβS.2
            _ ≤ s := le_csSup hbdd hβS
      · exact Ordinal.right_le_opow s Ordinal.one_lt_omega0
    have he₀_le_s : e₀ ≤ s := le_csSup hbdd ⟨hlt, he₀⟩
    have hnext_eq : nextEps s = e := by
      apply le_antisymm
      · exact nextEps_le_of_lt_eps hs_lt he
      · by_contra hlt_e
        have hlt_e' : nextEps s < e := lt_of_not_ge hlt_e
        have hmem : nextEps s ∈ S := ⟨hlt_e', nextEps_isEps s⟩
        exact (lt_nextEps s).not_ge (le_csSup hbdd hmem)
    exact ⟨s, he₀_le_s, hs_lt, hs_ep, hnext_eq⟩

/-- **Transfinite small-`μ` tail `κ`-linearity:** on any `IsEpsLimit L ≤ A` with a small-`μ`
tail `(z, L)` (`∀ β ∈ (z, L), ω^β = β → muVal R β ≤ β`), letting `e₀ := nextEps z < L` and
`K₀ := kappaVal R e₀`, every epsilon `e ∈ [e₀, L)` satisfies `kappaVal R e ≤ K₀ * e`. -/
theorem kappaVal_le_mul_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β) :
    ∀ e : O, nextEps z ≤ e → e < L → (ω : O) ^ e = e →
      kappaVal R e ≤ kappaVal R (nextEps z) * e := by
  let e₀ := nextEps z
  have he₀_ep : (ω : O) ^ e₀ = e₀ := nextEps_isEps z
  have he₀_lt_L : e₀ < L := hLlim.2 z hzL
  have he₀A : e₀ < A := he₀_lt_L.trans_le hLA
  have hK₀_pos : 0 < kappaVal R e₀ := zero_lt_one.trans (native_kappa_gt_one hR he₀A he₀_ep)
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro he₀e heL heep
    rcases he₀e.eq_or_lt with rfl | hlt
    · have h1e : (1 : O) ≤ e₀ := (admissible_epsilon he₀_ep).1.le
      simpa [mul_one] using mul_le_mul_right h1e (kappaVal R e₀)
    · rcases eps_succ_or_isEpsLimit_of_gt he₀_ep heep hlt with
        ⟨β, he₀β, hβe, hβep, hnextβ⟩ | helim
      · have hβL : β < L := hβe.trans heL
        have hβA : β < A := hβL.trans_le hLA
        have hzβ : z < β := (lt_nextEps z).trans_le he₀β
        have hβ_sm : muVal R β ≤ β := hsmall β hzβ hβL hβep
        have hβ_ih : kappaVal R β ≤ kappaVal R e₀ * β := ih β hβe he₀β hβL hβep
        have hβ0 : 0 < β := zero_lt_one.trans (admissible_epsilon hβep).1
        rw [← hnextβ, kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le hR hβA hβep hβ_sm]
        calc kappaVal R β * nextEps β
            ≤ (kappaVal R e₀ * β) * nextEps β := mul_le_mul_left hβ_ih _
          _ = kappaVal R e₀ * (β * nextEps β) := mul_assoc _ _ _
          _ = kappaVal R e₀ * nextEps β := by
              rw [mul_eps_eq_of_lt hβ0 (lt_nextEps β) (nextEps_isEps β)]
      · rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR helim (heL.trans_le hLA)]
        refine Ordinal.iSup_le fun ⟨β, hβe, hβep⟩ => ?_
        rcases lt_or_ge β e₀ with hβlt | hβge
        · have h1 : lhVal β < kappaVal R e₀ := lhVal_lt_kappaVal_of_lt hR hβlt he₀A
          have h2 : kappaVal R e₀ ≤ kappaVal R e₀ * e := by
            have h1e : (1 : O) ≤ e := (admissible_epsilon heep).1.le
            simpa [mul_one] using mul_le_mul_right h1e (kappaVal R e₀)
          exact h1.le.trans h2
        · have hβL : β < L := hβe.trans heL
          have hβA : β < A := hβL.trans_le hLA
          have hzβ : z < β := (lt_nextEps z).trans_le hβge
          have hβ_sm : muVal R β ≤ β := hsmall β hzβ hβL hβep
          have hβ_ih : kappaVal R β ≤ kappaVal R e₀ * β := ih β hβe hβge hβL hβep
          have hβsq : β * β < e := eps_isPrincipal_mul heep hβe hβe
          calc lhVal β ≤ kappaVal R β * β :=
                (lhVal_lt_kappa_mul_base_of_mu_le hR hβA hβep hβ_sm).le
            _ ≤ (kappaVal R e₀ * β) * β := mul_le_mul_left hβ_ih _
            _ = kappaVal R e₀ * (β * β) := mul_assoc _ _ _
            _ ≤ kappaVal R e₀ * e := mul_le_mul_right hβsq.le _

/-- Extension of `kappaVal_le_mul_of_smallMu_tail` to the limit point `L` itself when `L < A`. -/
theorem kappaVal_at_limit_le_mul_of_smallMu_tail
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L < A) (hzL : z < L)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β) :
    kappaVal R L ≤ kappaVal R (nextEps z) * L := by
  let e₀ := nextEps z
  have he₀_lt_L : e₀ < L := hLlim.2 z hzL
  have he₀A : e₀ < A := he₀_lt_L.trans hLA
  have hlin := kappaVal_le_mul_of_smallMu_tail hR hLlim hLA.le hzL hsmall
  rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR hLlim hLA]
  refine Ordinal.iSup_le fun ⟨β, hβL, hβep⟩ => ?_
  rcases lt_or_ge β e₀ with hβlt | hβge
  · have h1 : lhVal β < kappaVal R e₀ := lhVal_lt_kappaVal_of_lt hR hβlt he₀A
    have h2 : kappaVal R e₀ ≤ kappaVal R e₀ * L := by
      have h1L : (1 : O) ≤ L := (admissible_epsilon hLlim.1).1.le
      simpa [mul_one] using mul_le_mul_right h1L (kappaVal R e₀)
    exact h1.le.trans h2
  · have hβA : β < A := hβL.trans hLA
    have hzβ : z < β := (lt_nextEps z).trans_le hβge
    have hβ_sm : muVal R β ≤ β := hsmall β hzβ hβL hβep
    have hβsq : β * β < L := eps_isPrincipal_mul hLlim.1 hβL hβL
    calc lhVal β ≤ kappaVal R β * β :=
          (lhVal_lt_kappa_mul_base_of_mu_le hR hβA hβep hβ_sm).le
      _ ≤ (kappaVal R e₀ * β) * β := mul_le_mul_left (hlin β hβge hβL hβep) _
      _ = kappaVal R e₀ * (β * β) := mul_assoc _ _ _
      _ ≤ kappaVal R e₀ * L := mul_le_mul_right hβsq.le _

/-- **Single-point `Stops` collapse on a small-`μ` tail:** if `IsEpsLimit L`, `L ≤ A`,
`(z, L)` is a small-`μ` tail, and the single point `e₀ = nextEps z` satisfies
`kappaVal R (nextEps z) < L`, then every epsilon `e ∈ (kappaVal R e₀, L)` is `κ`-fixed
(`Min1`, `OpenWall`, `Stops`), every `s < L` has `lhVal s < L`, and `L` itself satisfies
`TerminalCapClosed R L`, `Min1 (R 1) L`, `OpenWall R L`, `Stops R L`, and `L ≤ coreBound`. -/
theorem smallMu_tail_stops_of_single_point
    {R : Rows} (hR : presents (· ≤ 2) false R) {z L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hzL : z < L)
    (hsmall : ∀ β : O, z < β → β < L → (ω : O) ^ β = β → muVal R β ≤ β)
    (hKlt : kappaVal R (nextEps z) < L) :
    (∀ e : O, kappaVal R (nextEps z) < e → e < L → (ω : O) ^ e = e →
        kappaVal R e = e ∧ Min1 (R 1) e ∧ OpenWall R e ∧ Stops R e ∧ e < coreBound) ∧
      (∀ s < L, lhVal s < L) ∧
      TerminalCapClosed R L ∧
      Min1 (R 1) L ∧
      OpenWall R L ∧
      Stops R L ∧
      L ≤ coreBound := by
  let e₀ := nextEps z
  have he₀_ep : (ω : O) ^ e₀ = e₀ := nextEps_isEps z
  have he₀_lt_L : e₀ < L := hLlim.2 z hzL
  have he₀A : e₀ < A := he₀_lt_L.trans_le hLA
  have hK₀_pos : 0 < kappaVal R e₀ := zero_lt_one.trans (native_kappa_gt_one hR he₀A he₀_ep)
  have hlin := kappaVal_le_mul_of_smallMu_tail hR hLlim hLA hzL hsmall
  have htail_fix : ∀ e : O, kappaVal R e₀ < e → e < L → (ω : O) ^ e = e →
      kappaVal R e = e ∧ Min1 (R 1) e ∧ OpenWall R e ∧ Stops R e ∧ e < coreBound := by
    intro e hKe heL heep
    have he₀_le_e : e₀ ≤ e := (le_kappaVal hR he₀A).trans hKe.le
    have hkeq : kappaVal R e = e := by
      apply le_antisymm
      · calc kappaVal R e ≤ kappaVal R e₀ * e := hlin e he₀_le_e heL heep
          _ = e := mul_eps_eq_of_lt hK₀_pos hKe heep
      · exact le_kappaVal hR (heL.trans_le hLA)
    have heA : e < A := heL.trans_le hLA
    have hmin : Min1 (R 1) e := hkeq ▸ (kappaVal_spec hR heA).1
    have hopen : OpenWall R e := (min1_iff_openWall hR _).1 hmin
    have hst : Stops R e := (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit heep)).2 hmin
    have hltc : e < coreBound := hkeq ▸ kappaVal_lt_coreBound hR heA
    exact ⟨hkeq, hmin, hopen, hst, hltc⟩
  have hlh_lt : ∀ s < L, lhVal s < L := by
    intro s hsL
    let e := nextEps (max s (kappaVal R e₀))
    have heL : e < L := hLlim.2 (max s (kappaVal R e₀)) (max_lt hsL hKlt)
    have heep : (ω : O) ^ e = e := nextEps_isEps _
    have hs_lt_e : s < e := (le_max_left _ _).trans_lt (lt_nextEps _)
    have hKe : kappaVal R e₀ < e := (le_max_right _ _).trans_lt (lt_nextEps _)
    have hkeq : kappaVal R e = e := (htail_fix e hKe heL heep).1
    exact (lhVal_lt_kappaVal_of_lt hR hs_lt_e (heL.trans_le hLA)).trans_eq hkeq |>.trans heL
  have hclosed : TerminalCapClosed R L :=
    (lhVal_closed_iff_terminalCapClosed hR hLA hLlim.1).1 hlh_lt
  obtain ⟨hstL, hminL, hopenL, hLle⟩ :=
    stops_and_walls_of_terminalCapClosed_le hR hLA hLlim.1 hclosed
  exact ⟨htail_fix, hlh_lt, hclosed, hminL, hopenL, hstL, hLle⟩

/-- **Single-point `κ`-fixedness collapse at any small-`μ` epsilon limit `α < A`:**
combining `DotWilkenBridgeCofinalDonors.small_mu_eventually_bounds_earlier_mu` with
`kappaVal_le_mul_of_smallMu_tail` yields an explicit epsilon `e₀ < α` such that
`kappaVal R α ≤ kappaVal R e₀ * α` and `kappaVal R α = α ↔ kappaVal R e₀ < α`.
When `kappaVal R e₀ < α`, `kappaVal R` fixes every epsilon in `(kappaVal R e₀, nextEps α]`. -/
theorem smallMu_isEpsLimit_single_point_collapse
    {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (hαlim : IsEpsLimit α) (hαA : α < A) (hsmall : muVal R α ≤ α) :
    ∃ e₀ : O, e₀ < α ∧ (ω : O) ^ e₀ = e₀ ∧
      (∀ e : O, e₀ ≤ e → e ≤ α → (ω : O) ^ e = e → kappaVal R e ≤ kappaVal R e₀ * e) ∧
      (kappaVal R α = α ↔ kappaVal R e₀ < α) ∧
      (kappaVal R e₀ < α →
        (∀ e : O, kappaVal R e₀ < e → e ≤ nextEps α → (ω : O) ^ e = e →
          kappaVal R e = e ∧ OpenWall R e ∧ Stops R e) ∧
        TerminalCapClosed R α) := by
  obtain ⟨z, hzα, hdom⟩ := small_mu_eventually_bounds_earlier_mu hR hαA hαlim.1 hsmall
  have hμ_lt : muVal R α < α :=
    hsmall.lt_of_ne (DotWilkenHeight.epsilon_mu_ne_base hR hαA hαlim.1)
  let z₀ := max z (muVal R α)
  have hz₀α : z₀ < α := max_lt hzα hμ_lt
  have htail_sm : ∀ β : O, z₀ < β → β < α → (ω : O) ^ β = β → muVal R β ≤ β := by
    intro β hz₀β hβα hβep
    have hzβ : z < β := (le_max_left _ _).trans_lt hz₀β
    have hμβ : muVal R α < β := (le_max_right _ _).trans_lt hz₀β
    exact (hdom β hzβ hβα hβep).trans hμβ.le
  let e₀ := nextEps z₀
  have he₀_ep : (ω : O) ^ e₀ = e₀ := nextEps_isEps z₀
  have he₀_lt_α : e₀ < α := hαlim.2 z₀ hz₀α
  have hlin_lt := kappaVal_le_mul_of_smallMu_tail hR hαlim hαA.le hz₀α htail_sm
  have hlin_at := kappaVal_at_limit_le_mul_of_smallMu_tail hR hαlim hαA hz₀α htail_sm
  have hlin_all : ∀ e : O, e₀ ≤ e → e ≤ α → (ω : O) ^ e = e →
      kappaVal R e ≤ kappaVal R e₀ * e := by
    intro e he₀e heα heep
    rcases heα.eq_or_lt with rfl | hlt
    · exact hlin_at
    · exact hlin_lt e he₀e hlt heep
  have hK₀_pos : 0 < kappaVal R e₀ :=
    zero_lt_one.trans (native_kappa_gt_one hR (he₀_lt_α.trans hαA) he₀_ep)
  have hiff : kappaVal R α = α ↔ kappaVal R e₀ < α := by
    constructor
    · intro hfix
      exact hfix ▸ kappaVal_strictMono hR he₀_lt_α hαA
    · intro hKlt
      apply le_antisymm
      · calc kappaVal R α ≤ kappaVal R e₀ * α := hlin_at
          _ = α := mul_eps_eq_of_lt hK₀_pos hKlt hαlim.1
      · exact le_kappaVal hR hαA
  refine ⟨e₀, he₀_lt_α, he₀_ep, hlin_all, hiff, fun hKlt => ?_⟩
  obtain ⟨htail_fix, _, hclosed, hminα, hopenα, hstα, _⟩ :=
    smallMu_tail_stops_of_single_point hR hαlim hαA.le hz₀α htail_sm hKlt
  have hfixα : kappaVal R α = α := hiff.2 hKlt
  have hnextα := kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le hR hαA hαlim.1 hsmall hfixα
  refine ⟨fun e hKe he_le heep => ?_, hclosed⟩
  rcases lt_or_ge e α with heα | hαe
  · obtain ⟨hk, _, ho, hs, _⟩ := htail_fix e hKe heα heep
    exact ⟨hk, ho, hs⟩
  · rcases hαe.eq_or_lt with rfl | hα_lt_e
    · exact ⟨hfixα, hopenα, hstα⟩
    · have hnext_le : nextEps α ≤ e := nextEps_le_of_lt_eps hα_lt_e heep
      have he_eq : e = nextEps α := le_antisymm he_le hnext_le
      subst he_eq
      exact ⟨hnextα.2.1, hnextα.2.2.1, hnextα.2.2.2⟩

/-- **Transfinite small-`μ` interval propagation:** if `a < L ≤ A` is an epsilon ordinal fixed
by `kappaVal R` and every epsilon `e ∈ [a, L)` has `muVal R e ≤ e`, then every epsilon
`e ∈ [a, L)` is `κ`-fixed (`lhVal e < nextEps e`, `OpenWall R e`, `Stops R e`); and if
`IsEpsLimit L`, then `TerminalCapClosed R L`, `OpenWall R L`, `Stops R L`, and `L ≤ coreBound`. -/
theorem smallMu_interval_propagation
    {R : Rows} (hR : presents (· ≤ 2) false R) {a L : O}
    (haep : (ω : O) ^ a = a) (haL : a < L) (hLA : L ≤ A)
    (hafix : kappaVal R a = a)
    (hsmall : ∀ e : O, a ≤ e → e < L → (ω : O) ^ e = e → muVal R e ≤ e) :
    (∀ e : O, a ≤ e → e < L → (ω : O) ^ e = e →
        kappaVal R e = e ∧ lhVal e < nextEps e ∧ OpenWall R e ∧ Stops R e) ∧
      (IsEpsLimit L →
        TerminalCapClosed R L ∧ OpenWall R L ∧ Stops R L ∧ L ≤ coreBound) := by
  have hfix_all : ∀ e : O, a ≤ e → e < L → (ω : O) ^ e = e → kappaVal R e = e := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro hae heL heep
      rcases hae.eq_or_lt with rfl | hlt
      · exact hafix
      · rcases eps_succ_or_isEpsLimit_of_gt haep heep hlt with
          ⟨β, haβ, hβe, hβep, hnextβ⟩ | helim
        · have hβL : β < L := hβe.trans heL
          have hβA : β < A := hβL.trans_le hLA
          have hβfix : kappaVal R β = β := ih β hβe haβ hβL hβep
          have hβsm : muVal R β ≤ β := hsmall β haβ hβL hβep
          rw [← hnextβ]
          exact (kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le hR hβA hβep hβsm hβfix).2.1
        · apply le_antisymm
          · rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR helim (heL.trans_le hLA)]
            refine Ordinal.iSup_le fun ⟨β, hβe, hβep⟩ => ?_
            rcases lt_or_ge β a with hβlt | hβge
            · exact (lhVal_lt_kappaVal_of_lt hR hβlt (haL.trans_le hLA)).le.trans
                (hafix.le.trans hlt.le)
            · have hβL : β < L := hβe.trans heL
              have hβA : β < A := hβL.trans_le hLA
              have hβfix : kappaVal R β = β := ih β hβe hβge hβL hβep
              have hβsm : muVal R β ≤ β := hsmall β hβge hβL hβep
              have hβlh : lhVal β < β * β := by
                simpa [hβfix] using lhVal_lt_kappa_mul_base_of_mu_le hR hβA hβep hβsm
              exact hβlh.le.trans (eps_isPrincipal_mul heep hβe hβe).le
          · exact le_kappaVal hR (heL.trans_le hLA)
  have hpart1 : ∀ e : O, a ≤ e → e < L → (ω : O) ^ e = e →
      kappaVal R e = e ∧ lhVal e < nextEps e ∧ OpenWall R e ∧ Stops R e := by
    intro e hae heL heep
    have heA : e < A := heL.trans_le hLA
    have hfix : kappaVal R e = e := hfix_all e hae heL heep
    have hlh : lhVal e < nextEps e :=
      (lhVal_lt_kappa_mul_base_of_mu_le hR heA heep (hsmall e hae heL heep)).trans
        (by rw [hfix]; exact eps_isPrincipal_mul (nextEps_isEps e) (lt_nextEps e) (lt_nextEps e))
    have hmin : Min1 (R 1) e := hfix ▸ (kappaVal_spec hR heA).1
    have hopen : OpenWall R e := (min1_iff_openWall hR _).1 hmin
    have hst : Stops R e := (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit heep)).2 hmin
    exact ⟨hfix, hlh, hopen, hst⟩
  refine ⟨hpart1, fun hLlim => ?_⟩
  have hlh_lt : ∀ s < L, lhVal s < L := by
    intro s hsL
    let e := nextEps (max s a)
    have heL : e < L := hLlim.2 (max s a) (max_lt hsL haL)
    have heep : (ω : O) ^ e = e := nextEps_isEps _
    have hs_lt_e : s < e := (le_max_left _ _).trans_lt (lt_nextEps _)
    have ha_le_e : a ≤ e := (le_max_right _ _).trans (lt_nextEps _).le
    have hfix : kappaVal R e = e := hfix_all e ha_le_e heL heep
    exact ((lhVal_lt_kappaVal_of_lt hR hs_lt_e (heL.trans_le hLA)).trans_eq hfix).trans heL
  have hclosed : TerminalCapClosed R L :=
    (lhVal_closed_iff_terminalCapClosed hR hLA hLlim.1).1 hlh_lt
  obtain ⟨hstL, _, hopenL, hLle⟩ :=
    stops_and_walls_of_terminalCapClosed_le hR hLA hLlim.1 hclosed
  exact ⟨hclosed, hopenL, hstL, hLle⟩

end SmallMuTailCollapse

/-! ### 3. Self-exceeding-`μ` dichotomy and exact three-threshold epsilon landmark ladder -/

section SelfExceedingDichotomyAndLandmarks

/-- **Unconditional self-exceeding-`μ` / single-jump dichotomy:** if an epsilon limit `L ≤ A`
fails `TerminalCapClosed R L`, then for every `z < L`, either `L ≤ kappaVal R (nextEps z)`
(a single earlier component already jumps over `L`) or there is a self-exceeding epsilon
`β ∈ (z, L)` (`β < muVal R β`). -/
theorem not_terminalCapClosed_dichotomy
    {R : Rows} (hR : presents (· ≤ 2) false R) {L : O}
    (hLlim : IsEpsLimit L) (hLA : L ≤ A) (hnc : ¬ TerminalCapClosed R L) :
    ∀ z < L, L ≤ kappaVal R (nextEps z) ∨
      ∃ β : O, z < β ∧ β < L ∧ (ω : O) ^ β = β ∧ β < muVal R β := by
  intro z hzL
  by_contra hno
  push Not at hno
  obtain ⟨hKlt, hsm⟩ := hno
  have hclosed :=
    (smallMu_tail_stops_of_single_point hR hLlim hLA hzL hsm hKlt).2.2.1
  exact hnc hclosed

/-- Specialization of `not_terminalCapClosed_dichotomy` to Wilken's `oneInf stdΩ` when
`oneInf stdΩ ≤ A`: if `¬ Stops R (oneInf stdΩ)`, then at every finite tower level `m : ℕ`,
either `oneInf stdΩ ≤ kappaVal R (nextEps (towerID m))` or there is a self-exceeding epsilon
`β ∈ (towerID m, oneInf stdΩ)`. -/
theorem not_stops_oneInf_dichotomy
    {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A) (hns : ¬ Stops R (oneInf stdΩ)) :
    ∀ m : ℕ, oneInf stdΩ ≤ kappaVal R (nextEps (towerID m)) ∨
      ∃ β : O, towerID m < β ∧ β < oneInf stdΩ ∧ (ω : O) ^ β = β ∧ β < muVal R β := by
  have hnc : ¬ TerminalCapClosed R (oneInf stdΩ) := fun hc =>
    hns (stops_and_walls_of_terminalCapClosed_le hR hWA isEpsLimit_oneInf.1 hc).1
  intro m
  exact not_terminalCapClosed_dichotomy hR isEpsLimit_oneInf hWA hnc (towerID m) (towerID_lt_W m)

private theorem nextEps_zero_eq_eps0 : nextEps (0 : O) = ε_ (0 : O) := by
  have h0ep : (ω : O) ^ (ε_ (0 : O)) = ε_ (0 : O) := Ordinal.omega0_opow_epsilon 0
  have h0pos : (0 : O) < ε_ (0 : O) := zero_lt_one.trans (admissible_epsilon h0ep).1
  apply le_antisymm
  · exact nextEps_le_of_lt_eps h0pos h0ep
  · change Ordinal.veblen 1 0 ≤ nextEps 0
    rw [show (1 : O) = 0 + 1 by simp, Ordinal.veblen_add_one, Ordinal.deriv_zero_right]
    exact Ordinal.nfp_le_fp (Ordinal.isNormal_veblen 0).monotone zero_le
      (by simpa [Ordinal.veblen_zero] using (nextEps_isEps 0).le)

private theorem eps0_lt_gamma0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    (ε_ (0 : O) : O) < (Γ₀ : O) := by
  have hG_ep : (ω : O) ^ (Γ₀ : O) = (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hG_pos : (0 : O) < (Γ₀ : O) := zero_lt_one.trans (admissible_epsilon hG_ep).1
  have hle : (ε_ (0 : O) : O) ≤ (Γ₀ : O) := by
    rw [← nextEps_zero_eq_eps0]
    exact nextEps_le_of_lt_eps hG_pos hG_ep
  refine hle.lt_of_ne fun heq => ?_
  have hG_mu : muVal R (Γ₀ : O) = (Γ₀ : O) * ω := by
    have hmatch := gamma0_mu_match_of_cofinal_smaller_mu hR (cofinal_native_mu_below_gamma0 hR)
    rw [hmatch, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have h0_mu : muVal R (ε_ (0 : O)) = ω := by
    rw [← nextEps_zero_eq_eps0]
    have h0A : (0 : O) < A :=
      zero_lt_one.trans ((admissible_epsilon hG_ep).1.trans RnGammaZero.gamma0_lt_canonicalAnswer)
    exact DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR h0A
  rw [heq, hG_mu] at h0_mu
  have hωlt : (ω : O) < (Γ₀ : O) * ω :=
    ((Ordinal.omega0_lt_epsilon 0).trans_le hle).trans_le
      (Ordinal.le_mul_left (Γ₀ : O) Ordinal.omega0_pos)
  exact hωlt.ne' h0_mu

/-- **`Γ₀` is unconditionally the exact least self-exceeding epsilon `< A`.** -/
theorem gamma0_isLeast_self_exceeding_mu
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ α < muVal R α} (Γ₀ : O) := by
  have hG_A : (Γ₀ : O) < A := RnGammaZero.gamma0_lt_canonicalAnswer
  have hG_ep : (ω : O) ^ (Γ₀ : O) = (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hG_mu : muVal R (Γ₀ : O) = (Γ₀ : O) * ω := by
    have hmatch := gamma0_mu_match_of_cofinal_smaller_mu hR (cofinal_native_mu_below_gamma0 hR)
    rw [hmatch, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have hG_self : (Γ₀ : O) < muVal R (Γ₀ : O) := by
    rw [hG_mu]
    have hG_pos : 0 < (Γ₀ : O) := zero_lt_one.trans (admissible_epsilon hG_ep).1
    have h1 := (Ordinal.isNormal_mul_right hG_pos).strictMono Ordinal.one_lt_omega0
    simp only [mul_one] at h1
    exact h1
  refine ⟨⟨hG_A, hG_ep, hG_self⟩, ?_⟩
  rintro α ⟨_, hαep, hαself⟩
  by_contra hlt
  have hαG : α < (Γ₀ : O) := lt_of_not_ge hlt
  exact hαself.not_ge (DotWilkenHeight.no_self_exceeding_below_gamma0 hR α hαG hαep)

/-- Unconditionally in pure `R₂`, `Γ₀ < nativeChainIndex 1` (since `muVal R Γ₀ = Γ₀ * ω < nextEps Γ₀`). -/
theorem gamma0_lt_nativeChainIndex_one
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) < nativeChainIndex 1 := by
  have hG_ep : (ω : O) ^ (Γ₀ : O) = (Γ₀ : O) := RnGammaZero.omega0_opow_gamma0
  have hG_mu : muVal R (Γ₀ : O) = (Γ₀ : O) * ω := by
    have hmatch := gamma0_mu_match_of_cofinal_smaller_mu hR (cofinal_native_mu_below_gamma0 hR)
    rw [hmatch, Wilken2021.muBase, Wilken2021.baseΩ_one, DotWilkenHeightGammaMu.gamma0_wilken_mu]
  have hμ_lt_next : muVal R (Γ₀ : O) < nextEps (Γ₀ : O) := by
    rw [hG_mu]
    have hE := nextEps_isEps (Γ₀ : O)
    have hω_lt : (ω : O) < nextEps (Γ₀ : O) :=
      (Ordinal.omega0_lt_epsilon 0).trans_le
        ((eps0_lt_gamma0 hR).le.trans (lt_nextEps (Γ₀ : O)).le)
    exact eps_isPrincipal_mul hE (lt_nextEps (Γ₀ : O)) hω_lt
  by_contra hge
  have hle : nativeChainIndex 1 ≤ (Γ₀ : O) := le_of_not_gt hge
  obtain ⟨⟨h1A, h1ep, h1mu⟩, _⟩ := nativeChainIndex_one_isLeast_mu hR
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at h1mu
    exact hμ_lt_next.not_ge h1mu
  · have hsm := DotWilkenHeight.no_self_exceeding_below_gamma0 hR (nativeChainIndex 1) hlt h1ep
    exact ((lt_nextEps (nativeChainIndex 1)).trans_le h1mu).not_ge hsm

/-- Unconditionally in pure `R₂`, `α₁⁺ = nextEps (nativeChainIndex 1)` lies strictly inside the
component gap `(α₁, chainValue 3]`, hence fails `Stops R`, `OpenWall R`, and `Min1 (R 1)`. -/
theorem nextEps_alpha1_not_stops
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    ¬ Stops R (nextEps (nativeChainIndex 1)) ∧
      ¬ OpenWall R (nextEps (nativeChainIndex 1)) ∧
      ¬ Min1 (R 1) (nextEps (nativeChainIndex 1)) := by
  let α₁ := nativeChainIndex 1
  let E := nextEps α₁
  have hα₁A : α₁ < A := nativeChainIndex_lt_A 1
  have hfix : kappaVal R α₁ = α₁ := kappa_nativeChainIndex_one_fixed hR
  have hlh : lhVal α₁ = E * (ω + 1) := by
    rw [lhVal_nativeChainIndex 1, chainValue_three hR]
  have hgt : kappaVal R α₁ < E := hfix.symm ▸ lt_nextEps α₁
  have hle : E ≤ lhVal α₁ := by
    rw [hlh]
    have h1 : (1 : O) ≤ ω + 1 := Order.one_le_iff_pos.2 (Ordinal.omega0_pos.trans (lt_add_one ω))
    simpa [mul_one] using mul_le_mul_right h1 E
  have hnst : ¬ Stops R E := not_stops_in_component_gap hR hα₁A hgt hle
  have hlimE : IsSuccLimit E := eps_isSuccLimit (nextEps_isEps α₁)
  have hnmin : ¬ Min1 (R 1) E := fun h => hnst ((stops_iff_min1_of_isSuccLimit hR hlimE).2 h)
  have hnopen : ¬ OpenWall R E := fun h => hnmin ((min1_iff_openWall hR E).2 h)
  exact ⟨hnst, hnopen, hnmin⟩

/-- **`α₁⁺ = nextEps (nativeChainIndex 1)` is unconditionally the exact least non-`κ`-fixed
epsilon `< A`.** -/
theorem nextEps_alpha1_isLeast_non_fixed_kappa
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ kappaVal R α ≠ α}
      (nextEps (nativeChainIndex 1)) := by
  let E := nextEps (nativeChainIndex 1)
  have hEA : E < A := nextEps_lt_A hR (nativeChainIndex_lt_A 1)
  have hEep : (ω : O) ^ E = E := nextEps_isEps (nativeChainIndex 1)
  have hkap : kappaVal R E = E * E := (kappaVal_nextEps_nativeChainIndex_one_eq hR).2.1
  have hne : kappaVal R E ≠ E := by
    rw [hkap]
    have hE1 : (1 : O) < E := (admissible_epsilon hEep).1
    have hE0 : 0 < E := zero_lt_one.trans hE1
    have hlt : E < E * E := by
      simpa [mul_one] using (Ordinal.isNormal_mul_right hE0).strictMono hE1
    exact hlt.ne'
  refine ⟨⟨hEA, hEep, hne⟩, ?_⟩
  rintro α ⟨_, hαep, hαne⟩
  by_contra hlt
  have hαlt : α < E := lt_of_not_ge hlt
  have hαle : α ≤ nativeChainIndex 1 := by
    by_contra hgt
    exact hαlt.not_ge (nextEps_le_of_lt_eps (lt_of_not_ge hgt) hαep)
  exact hαne (stops_and_walls_of_eps_le_nativeChainIndex_one hR hαle hαep).2.2.1

/-- **`α₁⁺ = nextEps (nativeChainIndex 1)` is unconditionally the exact least epsilon `< A`
failing `Stops R`.** -/
theorem nextEps_alpha1_isLeast_non_stops_eps
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ ¬ Stops R α}
      (nextEps (nativeChainIndex 1)) := by
  let E := nextEps (nativeChainIndex 1)
  have hEA : E < A := nextEps_lt_A hR (nativeChainIndex_lt_A 1)
  have hEep : (ω : O) ^ E = E := nextEps_isEps (nativeChainIndex 1)
  refine ⟨⟨hEA, hEep, (nextEps_alpha1_not_stops hR).1⟩, ?_⟩
  rintro α ⟨_, hαep, hαns⟩
  by_contra hlt
  have hαlt : α < E := lt_of_not_ge hlt
  have hαle : α ≤ nativeChainIndex 1 := by
    by_contra hgt
    exact hαlt.not_ge (nextEps_le_of_lt_eps (lt_of_not_ge hgt) hαep)
  exact hαns (stops_and_walls_of_eps_le_nativeChainIndex_one hR hαle hαep).2.2.2.2.2.1

/-- **Exact three-threshold epsilon landmark ladder in pure `R₂` (unconditional):**
`ε₀ < Γ₀ < α₁ < α₁⁺ < α₁⁺⁺ < coreBound`, with `Stops R` at `ε₀`, `Γ₀`, `α₁`, `α₁⁺ * α₁⁺`,
and `α₁⁺⁺`, and `¬ Stops R` at `α₁⁺`. -/
theorem three_threshold_epsilon_landmark_ladder
    {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let E₁ := nextEps α₁
    let E₂ := nextEps E₁
    (ε_ (0 : O) : O) < (Γ₀ : O) ∧
      (Γ₀ : O) < α₁ ∧
      α₁ < E₁ ∧
      E₁ < E₂ ∧
      E₂ < coreBound ∧
      Stops R (ε_ (0 : O)) ∧
      Stops R (Γ₀ : O) ∧
      Stops R α₁ ∧
      ¬ Stops R E₁ ∧
      Stops R (E₁ * E₁) ∧
      Stops R E₂ := by
  let α₁ := nativeChainIndex 1
  let E₁ := nextEps α₁
  let E₂ := nextEps E₁
  have h0G : (ε_ (0 : O) : O) < (Γ₀ : O) := eps0_lt_gamma0 hR
  have hG1 : (Γ₀ : O) < α₁ := gamma0_lt_nativeChainIndex_one hR
  have h1E : α₁ < E₁ := lt_nextEps α₁
  have hEE : E₁ < E₂ := lt_nextEps E₁
  have hE1A : E₁ < A := nextEps_lt_A hR (nativeChainIndex_lt_A 1)
  have hE2A : E₂ < A := nextEps_lt_A hR hE1A
  have hE1_lh : lhVal E₁ < E₂ := lhVal_alpha1Plus_lt hR
  have hE2_fix : kappaVal R E₂ = E₂ := by
    have hE1_mu : muVal R E₁ ≤ E₁ := by
      have hω : muVal R E₁ = ω :=
        DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR (nativeChainIndex_lt_A 1)
      rw [hω]
      exact (Ordinal.omega0_lt_epsilon 0).le.trans
        (h0G.le.trans (hG1.le.trans h1E.le))
    have hK_lt : kappaVal R E₁ < E₂ :=
      (kappaVal_le_lhVal hR hE1A).trans_lt hE1_lh
    exact (lhVal_lt_nextEps_of_mu_le_of_kappa_lt hR hE1A (nextEps_isEps α₁) hE1_mu hK_lt).2.1
  have hE2_lt_c : E₂ < coreBound := hE2_fix ▸ kappaVal_lt_coreBound hR hE2A
  have hst0 : Stops R (ε_ (0 : O)) :=
    (stops_and_walls_of_eps_le_nativeChainIndex_one hR
      (h0G.le.trans hG1.le) (Ordinal.omega0_opow_epsilon 0)).2.2.2.2.2.1
  have hstG : Stops R (Γ₀ : O) :=
    (stops_and_walls_of_eps_le_nativeChainIndex_one hR
      hG1.le RnGammaZero.omega0_opow_gamma0).2.2.2.2.2.1
  have hst1 : Stops R α₁ :=
    (stops_and_walls_of_eps_le_nativeChainIndex_one hR
      le_rfl (nativeChainIndex_one_isLeast_mu hR).1.2.1).2.2.2.2.2.1
  have hnsE1 : ¬ Stops R E₁ := (nextEps_alpha1_not_stops hR).1
  have hstSq : Stops R (E₁ * E₁) := (kappaVal_nextEps_nativeChainIndex_one_eq hR).2.2
  have hstE2 : Stops R E₂ := by
    have hminE2 : Min1 (R 1) E₂ := by simpa [hE2_fix] using (kappaVal_spec hR hE2A).1
    exact (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit (nextEps_isEps E₁))).2 hminE2
  exact ⟨h0G, hG1, h1E, hEE, hE2_lt_c, hst0, hstG, hst1, hnsE1, hstSq, hstE2⟩

end SelfExceedingDichotomyAndLandmarks

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩

/-- Concrete `< ε₀` check: `endpoint (ω ^ 2) = ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaSq :
    endpoint nOmegaSq.val = .oadd nTwo.val 1 nTwo.val := by
  decide

/-- Concrete `< ε₀` check: `ω ^ 2 ≤₁ ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_interval_omegaSq_at_wall :
    intervalCheck nOmegaSq ⟨.oadd nTwo.val 1 nTwo.val, by decide⟩ = true := by
  decide

/-- Concrete `< ε₀` check: `¬ (ω ^ 2 ≤₁ ω ^ 2 + 3)` (`by decide`). -/
theorem r1calc_interval_omegaSq_past_wall :
    intervalCheck nOmegaSq ⟨.oadd nTwo.val 1 nThree.val, by decide⟩ = false := by
  decide

end R1CalculatorChecks

#print axioms mul_eps_eq_of_lt
#print axioms kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le
#print axioms lhVal_lt_nextEps_of_mu_le_of_kappa_lt
#print axioms kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le
#print axioms eps_succ_or_isEpsLimit_of_gt
#print axioms kappaVal_le_mul_of_smallMu_tail
#print axioms kappaVal_at_limit_le_mul_of_smallMu_tail
#print axioms smallMu_tail_stops_of_single_point
#print axioms smallMu_isEpsLimit_single_point_collapse
#print axioms smallMu_interval_propagation
#print axioms not_terminalCapClosed_dichotomy
#print axioms not_stops_oneInf_dichotomy
#print axioms gamma0_isLeast_self_exceeding_mu
#print axioms gamma0_lt_nativeChainIndex_one
#print axioms nextEps_alpha1_not_stops
#print axioms nextEps_alpha1_isLeast_non_fixed_kappa
#print axioms nextEps_alpha1_isLeast_non_stops_eps
#print axioms three_threshold_epsilon_landmark_ladder
#print axioms r1calc_endpoint_omegaSq
#print axioms r1calc_interval_omegaSq_at_wall
#print axioms r1calc_interval_omegaSq_past_wall

end LogicUnity.CrossRepo.HeightStopsSmallMuClosure
