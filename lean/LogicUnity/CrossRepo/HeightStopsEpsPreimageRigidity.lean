import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightStopsThroughChain3
import LogicUnity.CrossRepo.HeightThetaSvo
import R1Calculator

/-!
# HEIGHT (`Stops`): Unconditional Epsilon-Preimage Rigidity of `kappaVal R`,
Exact 3-Way `Stops` Classification for Epsilon Ordinals, and Sharp Reductions
at `oneInf stdΩ`, `towerID (m + 1)`, `smallVeblenOrdinal`, and `A`

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]` only:

1. **Unconditional Principal & Epsilon Preimage Rigidity of `kappaVal R`:**
   - `addPrincipal_preimage_addPrincipal`: for every `0 < ξ < A`, if `kappaVal R ξ` is additively
     principal, then `ξ` is additively principal.
   - `eps_preimage_isEps`: for every `ξ < A`, if `kappaVal R ξ` is an epsilon ordinal
     (`ω ^ (kappaVal R ξ) = kappaVal R ξ`), then `ξ` is itself an epsilon ordinal (`ω ^ ξ = ξ`).
     (Contrapositively, `kappaVal R` never maps a non-epsilon ordinal `< A` to an epsilon ordinal.)
   - `kappaVal_nextEps_isEps_iff`: for every epsilon ordinal `α < A`, `kappaVal R (nextEps α)` is
     an epsilon ordinal iff `kappaVal R (nextEps α) = nextEps α` iff `lhVal α < nextEps α` iff
     `Ordinal.log (nextEps α) (lhVal α) = 0`. In particular, no successor epsilon `< A` maps to a
     strictly larger epsilon ordinal.
   - `kappaVal_eq_self_of_isEpsLimit_smallMu_isEps`: for every small-`μ` epsilon limit `ξ < A`
     (`IsEpsLimit ξ`, `muVal R ξ ≤ ξ`), if `kappaVal R ξ` is an epsilon ordinal then
     `kappaVal R ξ = ξ` (and `TerminalCapClosed R ξ`).
   - `eps_preimage_dichotomy`: for every `ξ < A` and epsilon ordinal `E` with `kappaVal R ξ = E`,
     either `ξ = E` (`E < A`, `kappaVal R E = E`, `TerminalCapClosed R E`), or
     `ξ < E ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧ nativeChainIndex 1 < ξ`.

2. **Exact 3-Way `Stops` Classification for Every Epsilon Ordinal `E`:**
   - `stops_eps_iff` & `stops_eps_mutually_exclusive`: unconditionally for every epsilon ordinal `E`,
     `Stops R E` holds iff one of three mutually exclusive cases holds:
     (1) `E = coreBound`,
     (2) `E < A ∧ kappaVal R E = E` (equivalently `E < A ∧ TerminalCapClosed R E`), or
     (3) there exists a unique strictly smaller self-exceeding epsilon limit `ξ < min E A`
         above `nativeChainIndex 1` with `kappaVal R ξ = E`.
   - `stops_nextEps_iff_of_kappa_lt`: for every epsilon `α < A` with `kappaVal R α < nextEps α`,
     `Stops R (nextEps α) ↔ kappaVal R (nextEps α) = nextEps α ↔ lhVal α < nextEps α`.

3. **Sharp Specializations to Wilken's Tower, `smallVeblenOrdinal`, and `A`:**
   - `stops_oneInf_eps_classification`: sharpens `HeightStopsChainTower.stops_oneInf_classification`
     at `W = oneInf stdΩ`.
   - `stops_towerID_succ_eps_classification`: uniform-in-`m` sharp classification at every positive
     Wilken tower level `towerID (m + 1)` (including `BHO = towerID 1`).
   - `stops_smallVeblenOrdinal_eps_classification`: sharp classification at `smallVeblenOrdinal`.
   - `stops_canonicalAnswer_sharpened`: sharpens `HeightStopsKappaOrbits.stops_canonicalAnswer_iff`
     to `Stops R A ↔ A = coreBound ∨ ∃! ξ, ξ < A ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧ nativeChainIndex 1 < ξ ∧ kappaVal R ξ = A`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open Lanes.AstraA6 (smallVeblenOrdinal)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_zero kappaVal_add kappaVal_strictMono kappaVal_lt_coreBound
   le_kappaVal lhVal_lt_kappaVal_of_lt kappaVal_spec)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (canonicalAnswer_two_epsilon isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed oneInf_isEps)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (stops_iff_coreBound_or_exists_limit_kappaVal_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw
  (kappaVal_opow_eq_lhVal_mul_opow_sub)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (kappaVal_nextEps_unconditional kappaVal_nextEps_eq_self_iff_unconditional
   kappaVal_nextEps_quadratic_gap)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure
  (eps_succ_or_isEpsLimit_of_gt smallMu_isEpsLimit_single_point_collapse)
open LogicUnity.CrossRepo.HeightStopsThroughChain3
  (native_stops_through_nativeChainIndex_one)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
  (IsEpsLimit isEpsLimit_smallVeblenOrdinal isEpsLimit_towerID_succ isEpsLimit_oneInf isEpsLimit_A)
open LogicUnity.CrossRepo.HeightRichChainUpper (nativeChainIndex_zero_eq_eps0)
open LogicUnity.CrossRepo.HeightThetaSvo (theta_std_two_zero_opow_omega)
open LogicUnity.CrossRepo.RnAnswerCoreReduction (answer_le_coreBound)

/-! ### 0. Pure ordinal arithmetic helpers -/

section OrdinalHelpers

private theorem eps_one_lt {E : O} (hE : (ω : O) ^ E = E) : (1 : O) < E :=
  (admissible_epsilon hE).1

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (eps_one_lt hE)

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_add {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· + ·) E :=
  hE ▸ Ordinal.isPrincipal_add_omega0_opow E

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem eps0_le_of_isEps {E : O} (hE : (ω : O) ^ E = E) : (ε_ (0 : O) : O) ≤ E := by
  change Ordinal.veblen 1 0 ≤ E
  rw [show (1 : O) = 0 + 1 by simp, Ordinal.veblen_add_one, Ordinal.deriv_zero_right]
  exact Ordinal.nfp_le_fp (Ordinal.isNormal_veblen 0).monotone zero_le
    (by simpa [Ordinal.veblen_zero] using hE.le)

/-- Supremum of a nonempty bounded set of epsilon ordinals is an epsilon ordinal. -/
private theorem isEps_sSup {S : Set O} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hep : ∀ e ∈ S, (ω : O) ^ e = e) :
    (ω : O) ^ (sSup S) = sSup S := by
  apply le_antisymm
  · rcases Ordinal.zero_or_succ_or_isSuccLimit (sSup S) with h0 | ⟨u, hu⟩ | hlim
    · obtain ⟨e, heS⟩ := hne
      have hpos : (0 : O) < sSup S := (eps_pos (hep e heS)).trans_le (le_csSup hbdd heS)
      exact absurd h0 hpos.ne'
    · have hult : u < sSup S := hu ▸ lt_add_one u
      obtain ⟨e, heS, hue⟩ := (lt_csSup_iff hbdd hne).1 hult
      have heq : e = sSup S :=
        le_antisymm (le_csSup hbdd heS) (hu.symm ▸ Order.add_one_le_of_lt hue)
      exact heq ▸ (hep e heS).le
    · rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨e, heS, hxe⟩ := (lt_csSup_iff hbdd hne).1 hx
      calc (ω : O) ^ x ≤ (ω : O) ^ e := Ordinal.opow_le_opow_right Ordinal.omega0_pos hxe.le
        _ = e := hep e heS
        _ ≤ sSup S := le_csSup hbdd heS
  · exact Ordinal.right_le_opow (sSup S) Ordinal.one_lt_omega0

end OrdinalHelpers

/-! ### 1. Principal & Epsilon Preimage Rigidity of `kappaVal R` -/

section PreimageRigidity

variable {R : Rows}

/-- **Additive-principal preimage rigidity:** for every `ξ < A`, if `kappaVal R ξ` is
additively principal, then `ξ` is additively principal. -/
theorem addPrincipal_preimage_addPrincipal (hR : presents (· ≤ 2) false R)
    {ξ : O} (hξA : ξ < A)
    (hpr : IsPrincipal (· + ·) (kappaVal R ξ)) :
    IsPrincipal (· + ·) ξ := by
  intro x y hx hy
  by_contra hge
  have hle : ξ ≤ x + y := le_of_not_gt hge
  let y' : O := ξ - x
  have hdecomp : x + y' = ξ := Ordinal.add_sub_cancel_of_le hx.le
  have hy'_pos : 0 < y' := by
    by_contra h0
    have hy'0 : y' = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [hy'0, add_zero] at hdecomp
    exact hx.ne hdecomp
  have hy'_lt : y' < ξ := by
    have hy'_le_y : y' ≤ y := by
      by_contra hgt
      have hlt : y < y' := lt_of_not_ge hgt
      have h1 : x + y < x + y' := (add_lt_add_iff_left x).2 hlt
      rw [hdecomp] at h1
      exact h1.not_ge hle
    exact hy'_le_y.trans_lt hy
  have hadd : kappaVal R ξ = lhVal x + kappaVal R y' := by
    rw [← hdecomp]
    exact kappaVal_add hR (hx.trans hξA) (hy'_lt.trans hξA) hy'_pos
  have h1 : lhVal x < kappaVal R ξ := lhVal_lt_kappaVal_of_lt hR hx hξA
  have h2 : kappaVal R y' < kappaVal R ξ := kappaVal_strictMono hR hy'_lt hξA
  exact (hpr h1 h2).ne hadd.symm

/-- **Unconditional epsilon preimage rigidity of `kappaVal R`:**
for every `ξ < A`, if `kappaVal R ξ` is an epsilon ordinal (`ω ^ (kappaVal R ξ) = kappaVal R ξ`),
then `ξ` itself MUST be an epsilon ordinal (`ω ^ ξ = ξ`). -/
theorem eps_preimage_isEps (hR : presents (· ≤ 2) false R)
    {ξ : O} (hξA : ξ < A)
    (hE : (ω : O) ^ (kappaVal R ξ) = kappaVal R ξ) :
    (ω : O) ^ ξ = ξ := by
  set E := kappaVal R ξ
  have hE1 : (1 : O) < E := eps_one_lt hE
  have hEadd : IsPrincipal (· + ·) E := eps_isPrincipal_add hE
  have hEmul : IsPrincipal (· * ·) E := eps_isPrincipal_mul hE
  have hξ0 : 0 < ξ := by
    by_contra h0
    have hξz : ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have hEz : E = 0 := by dsimp only [E]; rw [hξz, kappaVal_zero hR]
    exact (eps_pos hE).ne' hEz
  have hξpr : IsPrincipal (· + ·) ξ :=
    addPrincipal_preimage_addPrincipal hR hξA hEadd
  obtain ⟨β, hξpow0⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hξpr).resolve_left hξ0.ne'
  have hξpow : ξ = (ω : O) ^ β := hξpow0.symm
  have hβ_le_ξ : β ≤ ξ := by
    rw [hξpow]; exact Ordinal.right_le_opow β Ordinal.one_lt_omega0
  rcases hβ_le_ξ.eq_or_lt with hβeq | hβlt
  · rw [← hβeq] at hξpow ⊢; exact hξpow.symm
  · -- Contradiction: `ξ = ω ^ β` with `β < ξ`
    exfalso
    have hε0_le_E : (ε_ (0 : O) : O) ≤ E := eps0_le_of_isEps hE
    have hε0_lt_ξ : (ε_ (0 : O) : O) < ξ := by
      rcases lt_trichotomy ξ (ε_ (0 : O)) with hlt | heq | hgt
      · have hε0A : (ε_ (0 : O) : O) < A := by
          rw [← nativeChainIndex_zero_eq_eps0 hR]; exact nativeChainIndex_lt_A 0
        have hε0_le_α1 : (ε_ (0 : O) : O) ≤ nativeChainIndex 1 := by
          rw [← nativeChainIndex_zero_eq_eps0 hR]
          exact (HeightStopsThroughChain3.nativeChainIndex_strictMono (by decide : 0 < 1)).le
        have hfix0 : kappaVal R (ε_ (0 : O)) = ε_ (0 : O) :=
          (native_stops_through_nativeChainIndex_one hR (Ordinal.omega0_opow_epsilon 0) hε0_le_α1).1
        have hElt : E < ε_ (0 : O) := by
          dsimp only [E]; rw [← hfix0]; exact kappaVal_strictMono hR hlt hε0A
        exact absurd hε0_le_E hElt.not_ge
      · rw [heq] at hβlt hξpow
        have hβ_eq : β = ε_ (0 : O) :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective
            (hξpow.symm.trans (Ordinal.omega0_opow_epsilon 0).symm)
        exact absurd hβ_eq hβlt.ne
      · exact hgt
    have hε0_le_β : (ε_ (0 : O) : O) ≤ β := by
      by_contra hlt
      have hβ_lt_ε0 : β < ε_ (0 : O) := lt_of_not_ge hlt
      have hξ_lt_ε0 : ξ < ε_ (0 : O) := by
        rw [hξpow, ← Ordinal.omega0_opow_epsilon 0]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hβ_lt_ε0
      exact hε0_lt_ξ.not_gt hξ_lt_ε0
    -- Take the largest epsilon ordinal `α ≤ β`
    let S : Set O := {e : O | e ≤ β ∧ (ω : O) ^ e = e}
    have hne : S.Nonempty := ⟨ε_ (0 : O), hε0_le_β, Ordinal.omega0_opow_epsilon 0⟩
    have hbdd : BddAbove S := ⟨β, fun _ h => h.1⟩
    let α : O := sSup S
    have hα_le_β : α ≤ β := csSup_le hne fun _ h => h.1
    have hα_ep : (ω : O) ^ α = α := isEps_sSup hne hbdd fun _ h => h.2
    have hα_lt_β : α < β := hα_le_β.lt_of_ne fun heq => by
      have hξ_eq : ξ = β := by rw [hξpow, ← heq, hα_ep]
      exact hβlt.ne hξ_eq.symm
    have hβ_lt_next : β < nextEps α := by
      by_contra hge
      have hle : nextEps α ≤ β := le_of_not_gt hge
      have hmem : nextEps α ∈ S := ⟨hle, nextEps_isEps α⟩
      exact (lt_nextEps α).not_ge (le_csSup hbdd hmem)
    have hα_lt_ξ : α < ξ := hα_lt_β.trans hβlt
    have hαA : α < A := hα_lt_ξ.trans hξA
    have hκ_eq : E = lhVal α * (ω : O) ^ (β - α) := by
      dsimp only [E]
      rw [hξpow]
      exact kappaVal_opow_eq_lhVal_mul_opow_sub hR hαA hα_ep hα_lt_β hβ_lt_next
    have hlh_lt_E : lhVal α < E := lhVal_lt_kappaVal_of_lt hR hα_lt_ξ hξA
    have hsub_lt_E : β - α < E :=
      ((Ordinal.sub_le_self β α).trans_lt hβlt).trans_le (le_kappaVal hR hξA)
    have hpow_lt_E : (ω : O) ^ (β - α) < E := by
      rw [← hE]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hsub_lt_E
    exact (hEmul hlh_lt_E hpow_lt_E).ne hκ_eq.symm

/-- Contrapositive of `eps_preimage_isEps`: `kappaVal R` never maps a non-epsilon ordinal `< A`
to an epsilon ordinal. -/
theorem kappaVal_not_isEps_of_not_isEps (hR : presents (· ≤ 2) false R)
    {ξ : O} (hξA : ξ < A) (hne : (ω : O) ^ ξ ≠ ξ) :
    (ω : O) ^ (kappaVal R ξ) ≠ kappaVal R ξ :=
  fun hE => hne (eps_preimage_isEps hR hξA hE)

/-- **Successor-epsilon rigidity:** for every epsilon ordinal `α < A`, `kappaVal R (nextEps α)` is
an epsilon ordinal iff `kappaVal R (nextEps α) = nextEps α` iff `lhVal α < nextEps α` iff
`Ordinal.log (nextEps α) (lhVal α) = 0`. In particular, no successor epsilon `< A` maps under
`kappaVal R` to a strictly larger epsilon ordinal. -/
theorem kappaVal_nextEps_isEps_iff (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    let E := nextEps α
    ((ω : O) ^ (kappaVal R E) = kappaVal R E ↔ kappaVal R E = E) ∧
    (kappaVal R E = E ↔ lhVal α < E) ∧
    (lhVal α < E ↔ Ordinal.log E (lhVal α) = 0) := by
  let E := nextEps α
  let q := Ordinal.log E (lhVal α)
  obtain ⟨hfix_iff, hlog_iff⟩ := kappaVal_nextEps_eq_self_iff_unconditional hR hαA hαep
  refine ⟨⟨?_, fun heq => by rw [heq]; exact nextEps_isEps α⟩, hfix_iff, hlog_iff⟩
  intro hKep
  by_contra hne
  have hEA : E < A := HeightStopsKappaOrbits.nextEps_lt_A hαA
  have hElt : E < kappaVal R E := (le_kappaVal hR hEA).lt_of_ne (Ne.symm hne)
  have hkap : kappaVal R E = E ^ (q + 1) := (kappaVal_nextEps_unconditional hR hαA hαep).2.1
  have hE0 : (0 : O) < E := eps_pos (nextEps_isEps α)
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le (RnCoreBoundEpsilonClosure.le_lhVal hαA)
  have hq_le_lh : E ^ q ≤ lhVal α := Ordinal.opow_log_le_self E hlh_pos.ne'
  have hlh_lt_K : lhVal α < kappaVal R E := lhVal_lt_kappaVal_of_lt hR (lt_nextEps α) hEA
  have hq_lt_K : E ^ q < kappaVal R E := hq_le_lh.trans_lt hlh_lt_K
  have hmul_eq : E ^ q * E = kappaVal R E := by
    rw [hkap, Ordinal.opow_add, Ordinal.opow_one]
  exact (eps_isPrincipal_mul hKep hq_lt_K hElt).ne hmul_eq

/-- **Small-`μ` epsilon-limit rigidity:** for every small-`μ` epsilon limit `ξ < A`
(`IsEpsLimit ξ`, `muVal R ξ ≤ ξ`), if `kappaVal R ξ` is an epsilon ordinal then
`kappaVal R ξ = ξ` (and `TerminalCapClosed R ξ`). -/
theorem kappaVal_eq_self_of_isEpsLimit_smallMu_isEps (hR : presents (· ≤ 2) false R)
    {ξ : O} (hξlim : IsEpsLimit ξ) (hξA : ξ < A) (hsmall : muVal R ξ ≤ ξ)
    (hKep : (ω : O) ^ (kappaVal R ξ) = kappaVal R ξ) :
    kappaVal R ξ = ξ ∧ TerminalCapClosed R ξ := by
  have hfix : kappaVal R ξ = ξ := by
    by_contra hne
    have hξlt : ξ < kappaVal R ξ := (le_kappaVal hR hξA).lt_of_ne (Ne.symm hne)
    obtain ⟨e₀, he₀ξ, _, hlin, _, _⟩ :=
      smallMu_isEpsLimit_single_point_collapse hR hξlim hξA hsmall
    have hKe₀ : kappaVal R e₀ < kappaVal R ξ := kappaVal_strictMono hR he₀ξ hξA
    have hle : kappaVal R ξ ≤ kappaVal R e₀ * ξ := hlin ξ he₀ξ.le le_rfl hξlim.1
    exact (eps_isPrincipal_mul hKep hKe₀ hξlt).not_ge hle
  exact ⟨hfix, (kappaVal_eq_self_iff_terminalCapClosed hR hξA hξlim.1).1 hfix⟩

/-- **Master epsilon-preimage dichotomy (unconditional in pure `R₂`):**
for every `ξ < A` and every epsilon ordinal `E` (`ω ^ E = E`) with `kappaVal R ξ = E`:
1. `ξ` is an epsilon ordinal (`ω ^ ξ = ξ`);
2. either `ξ = E` (with `E < A`, `kappaVal R E = E`, `TerminalCapClosed R E`), or
   `ξ < E`, `IsEpsLimit ξ`, `ξ < muVal R ξ`, and `nativeChainIndex 1 < ξ`. -/
theorem eps_preimage_dichotomy (hR : presents (· ≤ 2) false R)
    {ξ E : O} (hξA : ξ < A) (hEep : (ω : O) ^ E = E) (hκ : kappaVal R ξ = E) :
    (ω : O) ^ ξ = ξ ∧
      ((ξ = E ∧ E < A ∧ kappaVal R E = E ∧ TerminalCapClosed R E) ∨
        (ξ < E ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧ nativeChainIndex 1 < ξ)) := by
  have hξep : (ω : O) ^ ξ = ξ := eps_preimage_isEps hR hξA (hκ.symm ▸ hEep)
  refine ⟨hξep, ?_⟩
  have hξ_le_E : ξ ≤ E := hκ ▸ le_kappaVal hR hξA
  rcases hξ_le_E.eq_or_lt with rfl | hξltE
  · exact Or.inl ⟨rfl, hξA, hκ, (kappaVal_eq_self_iff_terminalCapClosed hR hξA hξep).1 hκ⟩
  · right
    have hα1_lt_ξ : nativeChainIndex 1 < ξ := by
      by_contra hle
      have hfix := (native_stops_through_nativeChainIndex_one hR hξep (le_of_not_gt hle)).1
      exact hξltE.ne (hfix.symm.trans hκ)
    have hε0_lt_ξ : (ε_ (0 : O) : O) < ξ := by
      have h01 : nativeChainIndex 0 < nativeChainIndex 1 :=
        HeightStopsThroughChain3.nativeChainIndex_strictMono (by decide : 0 < 1)
      rw [nativeChainIndex_zero_eq_eps0 hR] at h01
      exact h01.trans hα1_lt_ξ
    have hξlim : IsEpsLimit ξ := by
      rcases eps_succ_or_isEpsLimit_of_gt (Ordinal.omega0_opow_epsilon 0) hξep hε0_lt_ξ with
        ⟨α, _, hαξ, hαep, hnext⟩ | hlim
      · exfalso
        have hαA : α < A := hαξ.trans hξA
        have hKep : (ω : O) ^ (kappaVal R (nextEps α)) = kappaVal R (nextEps α) := by
          rw [hnext, hκ]; exact hEep
        have hfix := (kappaVal_nextEps_isEps_iff hR hαA hαep).1.1 hKep
        rw [hnext] at hfix
        exact hξltE.ne (hfix.symm.trans hκ)
      · exact hlim
    have hself : ξ < muVal R ξ := by
      by_contra hsm
      have hfix :=
        (kappaVal_eq_self_of_isEpsLimit_smallMu_isEps hR hξlim hξA (le_of_not_gt hsm)
          (hκ.symm ▸ hEep)).1
      exact hξltE.ne (hfix.symm.trans hκ)
    exact ⟨hξltE, hξlim, hself, hα1_lt_ξ⟩

end PreimageRigidity

/-! ### 2. Exact 3-Way `Stops` Classification for Every Epsilon Ordinal `E` -/

section EpsilonStopsClassification

variable {R : Rows}

/-- **Exact 3-way `Stops` classification for every epsilon ordinal `E` (unconditional in pure `R₂`):**
for every `E` with `(ω : O) ^ E = E`, `Stops R E` holds iff one of the following holds:
1. `E = coreBound`;
2. `E < A ∧ kappaVal R E = E` (equivalently `E < A ∧ TerminalCapClosed R E`); or
3. there exists a unique `ξ < min E A` which is a self-exceeding epsilon limit strictly above
   `nativeChainIndex 1` (`IsEpsLimit ξ ∧ ξ < muVal R ξ ∧ nativeChainIndex 1 < ξ`) with
   `kappaVal R ξ = E`. -/
theorem stops_eps_iff (hR : presents (· ≤ 2) false R) {E : O} (hEep : (ω : O) ^ E = E) :
    Stops R E ↔
      E = coreBound ∨
      (E < A ∧ kappaVal R E = E) ∨
      (∃! ξ, ξ < A ∧ ξ < E ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧
        nativeChainIndex 1 < ξ ∧ kappaVal R ξ = E) := by
  have hElim : IsSuccLimit E := eps_isSuccLimit hEep
  rw [stops_iff_coreBound_or_exists_limit_kappaVal_of_isSuccLimit hR hElim]
  constructor
  · rintro (rfl | ⟨ξ, hξA, _, hκ⟩)
    · exact Or.inl rfl
    · rcases (eps_preimage_dichotomy hR hξA hEep hκ).2 with
        ⟨_, hEA, hfix, _⟩ | ⟨hξltE, hξlim, hself, hα1⟩
      · exact Or.inr (Or.inl ⟨hEA, hfix⟩)
      · refine Or.inr (Or.inr ⟨ξ, ⟨hξA, hξltE, hξlim, hself, hα1, hκ⟩, ?_⟩)
        rintro η ⟨hηA, _, _, _, _, hηκ⟩
        rcases lt_trichotomy η ξ with hlt | heq | hgt
        · exact absurd (hηκ.trans hκ.symm) (kappaVal_strictMono hR hlt hξA).ne
        · exact heq
        · exact absurd (hκ.trans hηκ.symm) (kappaVal_strictMono hR hgt hηA).ne
  · rintro (rfl | ⟨hEA, hfix⟩ | ⟨ξ, ⟨hξA, _, hξlim, _, _, hκ⟩, _⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨E, hEA, hElim, hfix⟩
    · exact Or.inr ⟨ξ, hξA, eps_isSuccLimit hξlim.1, hκ⟩

/-- The three branches of `stops_eps_iff` are pairwise mutually exclusive. -/
theorem stops_eps_mutually_exclusive (hR : presents (· ≤ 2) false R) {E : O} :
    ¬ (E = coreBound ∧ E < A ∧ kappaVal R E = E) ∧
    ¬ (E = coreBound ∧ ∃ ξ, ξ < A ∧ kappaVal R ξ = E) ∧
    ¬ ((E < A ∧ kappaVal R E = E) ∧ ∃ ξ, ξ < A ∧ ξ < E ∧ kappaVal R ξ = E) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, hA, _⟩
    exact hA.not_ge answer_le_coreBound
  · rintro ⟨rfl, ξ, hξA, hκ⟩
    exact (kappaVal_lt_coreBound hR hξA).ne hκ
  · rintro ⟨⟨hEA, hfix⟩, ξ, _, hξltE, hκ⟩
    exact (kappaVal_strictMono hR hξltE hEA).ne (hκ.trans hfix.symm)

/-- **Exact 7-way `Stops` equivalence at any successor epsilon `nextEps α` with
`kappaVal R α < nextEps α`** (in particular whenever `kappaVal R α = α`):
`Stops R E ↔ OpenWall R E ↔ Min1 (R 1) E ↔ kappaVal R E = E ↔ TerminalCapClosed R E ↔ lhVal α < E ↔ Ordinal.log E (lhVal α) = 0`. -/
theorem stops_nextEps_tfae_of_kappa_lt (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hκlt : kappaVal R α < nextEps α) :
    let E := nextEps α
    (Stops R E ↔ OpenWall R E) ∧
    (OpenWall R E ↔ Min1 (R 1) E) ∧
    (Min1 (R 1) E ↔ kappaVal R E = E) ∧
    (kappaVal R E = E ↔ TerminalCapClosed R E) ∧
    (TerminalCapClosed R E ↔ lhVal α < E) ∧
    (lhVal α < E ↔ Ordinal.log E (lhVal α) = 0) := by
  let E := nextEps α
  have hEep : (ω : O) ^ E = E := nextEps_isEps α
  have hElim : IsSuccLimit E := eps_isSuccLimit hEep
  have hEA : E < A := HeightStopsKappaOrbits.nextEps_lt_A hαA
  have h1 : Stops R E ↔ Min1 (R 1) E := stops_iff_min1_of_isSuccLimit hR hElim
  have h2 : Min1 (R 1) E ↔ OpenWall R E := min1_iff_openWall hR E
  have h3 : kappaVal R E = E ↔ TerminalCapClosed R E :=
    kappaVal_eq_self_iff_terminalCapClosed hR hEA hEep
  obtain ⟨hfix_lh, hlh_log⟩ := kappaVal_nextEps_eq_self_iff_unconditional hR hαA hαep
  have hS_fix : Stops R E ↔ kappaVal R E = E := by
    rw [stops_eps_iff hR hEep]
    constructor
    · rintro (hcb | ⟨_, hfix⟩ | ⟨ξ, ⟨_, hξltE, hξlim, _, _, hξκ⟩, _⟩)
      · exact absurd hcb (hEA.trans_le answer_le_coreBound).ne
      · exact hfix
      · -- Since `ξ < nextEps α` is an epsilon ordinal, `ξ ≤ α`, contradicting `kappaVal R α < E`
        have hξleα : ξ ≤ α := by
          by_contra hgt
          exact hξltE.not_ge (nextEps_le_of_lt_eps (lt_of_not_ge hgt) hξlim.1)
        have hκle : kappaVal R ξ ≤ kappaVal R α := by
          rcases hξleα.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (kappaVal_strictMono hR hlt hαA).le
        rw [hξκ] at hκle
        exact absurd hκle hκlt.not_ge
    · intro hfix
      exact Or.inr (Or.inl ⟨hEA, hfix⟩)
  exact ⟨h1.trans h2, h2.symm, h1.symm.trans hS_fix, h3, h3.symm.trans hfix_lh, hlh_log⟩

end EpsilonStopsClassification

/-! ### 3. Sharp Specializations to Wilken's `oneInf stdΩ`, `towerID (m + 1)`, `smallVeblenOrdinal`, and `A` -/

section TowerSpecializations

variable {R : Rows}

/-- **Sharp `Stops R (oneInf stdΩ)` classification** (upgrading
`HeightStopsChainTower.stops_oneInf_classification`):
`Stops R (oneInf stdΩ)` holds iff `oneInf stdΩ = coreBound`, or
`oneInf stdΩ < A ∧ kappaVal R (oneInf stdΩ) = oneInf stdΩ` (`TerminalCapClosed R (oneInf stdΩ)`),
or `oneInf stdΩ = kappaVal R ξ` for a unique strictly smaller self-exceeding epsilon limit
`ξ < min (oneInf stdΩ) A` above `nativeChainIndex 1`. -/
theorem stops_oneInf_eps_classification (hR : presents (· ≤ 2) false R) :
    Stops R (oneInf stdΩ) ↔
      oneInf stdΩ = coreBound ∨
      (oneInf stdΩ < A ∧ kappaVal R (oneInf stdΩ) = oneInf stdΩ) ∨
      (∃! ξ, ξ < A ∧ ξ < oneInf stdΩ ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧
        nativeChainIndex 1 < ξ ∧ kappaVal R ξ = oneInf stdΩ) :=
  stops_eps_iff hR oneInf_isEps

/-- **Uniform-in-`m` sharp `Stops R (towerID (m + 1))` classification** for every positive Wilken
tower level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0` (including `BHO = towerID 1`). -/
theorem stops_towerID_succ_eps_classification (hR : presents (· ≤ 2) false R) (m : ℕ) :
    Stops R (towerID (m + 1)) ↔
      towerID (m + 1) = coreBound ∨
      (towerID (m + 1) < A ∧ kappaVal R (towerID (m + 1)) = towerID (m + 1)) ∨
      (∃! ξ, ξ < A ∧ ξ < towerID (m + 1) ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧
        nativeChainIndex 1 < ξ ∧ kappaVal R ξ = towerID (m + 1)) :=
  stops_eps_iff hR (isEpsLimit_towerID_succ m).1

/-- **Sharp `Stops R smallVeblenOrdinal` classification** (`smallVeblenOrdinal = ϑ²₀(Ω₁^ω)`). -/
theorem stops_smallVeblenOrdinal_eps_classification (hR : presents (· ≤ 2) false R) :
    Stops R smallVeblenOrdinal ↔
      smallVeblenOrdinal = coreBound ∨
      (smallVeblenOrdinal < A ∧ kappaVal R smallVeblenOrdinal = smallVeblenOrdinal) ∨
      (∃! ξ, ξ < A ∧ ξ < smallVeblenOrdinal ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧
        nativeChainIndex 1 < ξ ∧ kappaVal R ξ = smallVeblenOrdinal) :=
  stops_eps_iff hR isEpsLimit_smallVeblenOrdinal.1

/-- **Sharpened `Stops R A` classification** (strictly strengthening
`HeightStopsKappaOrbits.stops_canonicalAnswer_iff`):
`Stops R A` holds iff either `A = coreBound` or there exists a **unique** self-exceeding epsilon
limit `ξ < A` strictly above `nativeChainIndex 1` with `kappaVal R ξ = A`. -/
theorem stops_canonicalAnswer_sharpened (hR : presents (· ≤ 2) false R) :
    Stops R A ↔
      A = coreBound ∨
      (∃! ξ, ξ < A ∧ IsEpsLimit ξ ∧ ξ < muVal R ξ ∧
        nativeChainIndex 1 < ξ ∧ kappaVal R ξ = A) := by
  rw [stops_eps_iff hR canonicalAnswer_two_epsilon]
  constructor
  · rintro (hcb | ⟨hAA, _⟩ | ⟨ξ, ⟨hξA, _, hξlim, hself, hα1, hκ⟩, huniq⟩)
    · exact Or.inl hcb
    · exact absurd hAA (lt_irrefl A)
    · refine Or.inr ⟨ξ, ⟨hξA, hξlim, hself, hα1, hκ⟩, ?_⟩
      rintro η ⟨hηA, hηlim, hηself, hηα1, hηκ⟩
      exact huniq η ⟨hηA, hηA, hηlim, hηself, hηα1, hηκ⟩
  · rintro (hcb | ⟨ξ, ⟨hξA, hξlim, hself, hα1, hκ⟩, huniq⟩)
    · exact Or.inl hcb
    · refine Or.inr (Or.inr ⟨ξ, ⟨hξA, hξA, hξlim, hself, hα1, hκ⟩, ?_⟩)
      rintro η ⟨hηA, _, hηlim, hηself, hηα1, hηκ⟩
      exact huniq η ⟨hηA, hηlim, hηself, hηα1, hηκ⟩

end TowerSpecializations

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaSqPlusOmega : NONote := ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 .zero), by decide⟩
private def nOmegaSqPlusOmegaEnd : NONote :=
  ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nOmegaSqPlusOmegaPast : NONote :=
  ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nFive : NONote := ⟨.oadd .zero 5 .zero, by decide⟩
private def nOmegaFour : NONote := ⟨.oadd nFour.val 1 .zero, by decide⟩
private def nOmegaFourEnd : NONote := ⟨.oadd nFour.val 1 nFour.val, by decide⟩
private def nOmegaFourPast : NONote := ⟨.oadd nFour.val 1 nFive.val, by decide⟩

/-- Composite `< ε₀` check: `endpoint (ω^2 + ω) = ω^2 + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaSq_add_omega :
    endpoint nOmegaSqPlusOmega.val = nOmegaSqPlusOmegaEnd.val := by decide

theorem r1calc_interval_omegaSq_add_omega_at_wall :
    intervalCheck nOmegaSqPlusOmega nOmegaSqPlusOmegaEnd = true := by decide

theorem r1calc_interval_omegaSq_add_omega_past_wall :
    intervalCheck nOmegaSqPlusOmega nOmegaSqPlusOmegaPast = false := by decide

/-- Additively principal `< ε₀` check: `endpoint (ω^4) = ω^4 + 4` (`by decide`). -/
theorem r1calc_endpoint_omegaFour :
    endpoint nOmegaFour.val = nOmegaFourEnd.val := by decide

theorem r1calc_interval_omegaFour_at_wall :
    intervalCheck nOmegaFour nOmegaFourEnd = true := by decide

theorem r1calc_interval_omegaFour_past_wall :
    intervalCheck nOmegaFour nOmegaFourPast = false := by decide

end R1CalculatorChecks

#print axioms addPrincipal_preimage_addPrincipal
#print axioms eps_preimage_isEps
#print axioms kappaVal_not_isEps_of_not_isEps
#print axioms kappaVal_nextEps_isEps_iff
#print axioms kappaVal_eq_self_of_isEpsLimit_smallMu_isEps
#print axioms eps_preimage_dichotomy
#print axioms stops_eps_iff
#print axioms stops_eps_mutually_exclusive
#print axioms stops_nextEps_tfae_of_kappa_lt
#print axioms stops_oneInf_eps_classification
#print axioms stops_towerID_succ_eps_classification
#print axioms stops_smallVeblenOrdinal_eps_classification
#print axioms stops_canonicalAnswer_sharpened
#print axioms r1calc_endpoint_omegaSq_add_omega
#print axioms r1calc_interval_omegaSq_add_omega_at_wall
#print axioms r1calc_interval_omegaSq_add_omega_past_wall
#print axioms r1calc_endpoint_omegaFour
#print axioms r1calc_interval_omegaFour_at_wall
#print axioms r1calc_interval_omegaFour_past_wall

end LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity
