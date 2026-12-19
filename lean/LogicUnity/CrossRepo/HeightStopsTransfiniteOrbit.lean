import LogicUnity.CrossRepo.HeightStopsNextEpsIter
import LogicUnity.CrossRepo.HeightStopsNextEpsOrbitLaw
import LogicUnity.CrossRepo.HeightStopsExactSmallMuTail
import LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.HeightRichChain3Tower
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import R1Calculator

/-!
# HEIGHT (`Stops` + `Rich`): Unconditional Transfinite `nextEpsIter` Orbit Formula Without `κ`-Fixity,
Arbitrary-Supremum Closure of `Stops`, All-Level `nativeChainIndex` Non-Epsilon Gap Laws,
and `nextEpsLimit^[n]` Tower Closure

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Exact enumeration property of `nextEpsIter α`:**
   - `exists_unique_nextEpsIter_eq_of_isEps`: for every `α` and every epsilon ordinal `e > α`,
     there is a unique `γ > 0` with `nextEpsIter α γ = e`; moreover `e < nextEpsIter α β ↔ γ < β`.
   - `nextEpsIter_smallMu_iff_interval_smallMu`: small-`μ` on `{nextEpsIter α γ | 0 < γ < β}` is
     equivalent to small-`μ` on all epsilon ordinals in `(α, nextEpsIter α β)`.

2. **Unconditional transfinite `nextEpsIter` orbit formula WITHOUT `kappaVal R α = α`:**
   Unifies `HeightStopsNextEpsOrbitLaw` (`k : ℕ` and `ω`) with `HeightStopsNextEpsIter` (all ordinals `β`)
   and `HeightStopsExactSmallMuTail`, removing the `kappaVal R α = α` restriction of
   `HeightStopsNextEpsIter.nextEpsIter_smallMu_kappa_fixed`:
   - `kappaVal_nextEpsIter_eq_lhVal_mul`: for **every** epsilon `α < A` and **every** `0 < β` with
     `nextEpsIter α β < A` and small-`μ` intermediate steps `(0, β)`,
     **`kappaVal R (nextEpsIter α β) = lhVal α * nextEpsIter α β = (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (lhVal α) + 1)`**,
     with `Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`.
   - `lhVal_nextEpsIter_lt_lhVal_mul_sq` & `log_nextEpsIter_lhVal_eq`: exact `lhVal` envelope and
     `Ordinal.log` invariance across all intermediate `0 < γ < β`.
   - `kappaVal_nextEpsIter_eq_self_tfae`: `kappaVal R E = E ↔ lhVal α < E ↔ TerminalCapClosed R E ↔ (ω : O) ^ (kappaVal R E) = kappaVal R E`.
   - `stops_nextEpsIter_iff_of_kappa_lt`: sharp 6-way `Stops`/`OpenWall`/`Min1`/`lhVal`/`κ`-fixity/`TerminalCapClosed`
     equivalence whenever `kappaVal R α < nextEpsIter α β`.
   - `kappaVal_nextEpsIter_nativeChainIndex_eq` & `nativeChainIndex_nextEpsIter_tfae`: specialization to
     `nativeChainIndex d` for **every** `d : ℕ`.

3. **Arbitrary-supremum closure of `Stops`, all-level `nativeChainIndex` non-epsilon gap laws,
   `nextEpsLimit^[n]` tower closure, and exact `C = W` cofinal-`Stops` criteria:**
   - `stops_sSup` & `stops_iSup`: `{L | Stops R L}` is unconditionally closed under arbitrary suprema
     (with `⨆ i, f i ≤ coreBound`).
   - `stops_oneInf_iff_forall_m_exists_stops_gt_towerID`, `coreBound_eq_oneInf_iff_stops_and_chainValue_lt`,
     and `coreBound_eq_oneInf_of_towerID_cofinal_stops_and_chainValue`.
   - `nextEps_nativeChainIndex_succ_lt_chainValue`: unconditionally `nextEps (nativeChainIndex (d + 1)) < chainValue (d + 3)` for all `d : ℕ`.
   - `kappaVal_nextEps_nativeChainIndex_succ_not_isEps`: unconditionally for **every** `d : ℕ`,
     `kappaVal R (nextEps (nativeChainIndex (d + 1)))` is neither fixed nor an epsilon ordinal.
   - `not_stops_nextEps_nativeChainIndex_succ_of_kappa_lt`: `¬ Stops R (nextEps (nativeChainIndex (d + 1)))`
     whenever `kappaVal R (nativeChainIndex (d + 1)) < nextEps (nativeChainIndex (d + 1))`.
   - `nextEpsLimit_iterate_lt_towerID_succ`, `nextEpsLimit_iterate_lt_oneInf`, `nextEpsLimit_iterate_lt_A`:
     `nextEpsLimit^[n] α = nextEpsIter α (ω * n)` stays strictly below `towerID (m + 1)`, `oneInf stdΩ`, and `A`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsTransfiniteOrbit

open Classical Ordinal OriginalProblems.Patterns Set Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight
  (towerID nativeChainIndex nativeChainIndex_lt_A towerID_lt_W iSup_towerID)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono
   lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper internal_test)
open LogicUnity.CrossRepo.HeightUniformLevels (coreBound_eq_iSup_chainValue)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps
   kappaVal_eq_self_iff_terminalCapClosed)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps not_stops_in_component_gap
   chainValue_ge_four_gt_nextEps_mul_omega_add_one)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw
  (kappaVal_nextEps_eq_lhVal_mul_nextEps)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure
  (mul_eps_eq_of_lt kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit nextEpsLimit_lt_A)
open LogicUnity.CrossRepo.HeightStopsNextEpsIter
  (nextEpsIter nextEpsIter_zero nextEpsIter_add_one nextEpsIter_limit
   nextEpsIter_strictMono nextEpsIter_monotone le_nextEpsIter
   nextEpsIter_isEps_of_pos nextEpsIter_isEpsLimit
   nextEpsLimit_iterate_eq_mul_omega0)
open LogicUnity.CrossRepo.HeightStopsNextEpsOrbitLaw
  (mul_eps_eq_opow_log_succ nextEpsLimit_lt_oneInf)
open LogicUnity.CrossRepo.HeightStopsExactSmallMuTail
  (kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail nextEpsLimit_lt_towerID_succ)
open LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity
  (kappaVal_nextEps_isEps_iff)
open LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
  (lhVal_lt_kappa_mul_base_of_mu_le)

/-! ### 0. Auxiliary ordinal helpers -/

section Helpers

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (admissible_epsilon hE).1

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) :
    IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem isSuccLimit_mul_eps {a E : O} (ha : 0 < a) (hE : (ω : O) ^ E = E) :
    IsSuccLimit (a * E) := by
  have hElim := eps_isSuccLimit hE
  have hpos : (0 : O) < a * E := mul_pos ha hElim.bot_lt
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', fun x hx => ?_⟩
  have hlt : x < a * E := hx.lt
  rw [(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hElim] at hlt
  obtain ⟨⟨y, hy⟩, hxy⟩ := Ordinal.lt_iSup_iff.1 hlt
  have hy1 : y + 1 < E := hElim.add_one_lt hy
  exact hx.2 (hxy.trans ((Ordinal.isNormal_mul_right ha).strictMono (lt_add_one y)))
    ((Ordinal.isNormal_mul_right ha).strictMono hy1)

private theorem le_nextEpsIter_self (α β : O) : β ≤ nextEpsIter α β :=
  (nextEpsIter_strictMono α).id_le β

end Helpers

/-! ### 1. Exact enumeration property of `nextEpsIter α` -/

section NextEpsIterEnumeration

/-- Every epsilon ordinal `e > α` is uniquely of the form `nextEpsIter α γ` for some `γ > 0`;
moreover, for any `β`, `e < nextEpsIter α β ↔ γ < β`. -/
theorem exists_unique_nextEpsIter_eq_of_isEps (α : O) {e : O}
    (hαe : α < e) (he : (ω : O) ^ e = e) :
    ∃! γ : O, 0 < γ ∧ nextEpsIter α γ = e := by
  let S : Set O := {δ | e ≤ nextEpsIter α δ}
  have hne : S.Nonempty := ⟨e, le_nextEpsIter_self α e⟩
  let γ := WellFounded.min Ordinal.lt_wf S hne
  have hγ_ge : e ≤ nextEpsIter α γ := WellFounded.min_mem Ordinal.lt_wf S hne
  have hγ_min : ∀ δ < γ, nextEpsIter α δ < e := fun δ hδ =>
    lt_of_not_ge (fun h => WellFounded.not_lt_min Ordinal.lt_wf S h hδ)
  have hγ_pos : 0 < γ := by
    by_contra h0
    have hγ0 : γ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [hγ0, nextEpsIter_zero] at hγ_ge
    exact hαe.not_ge hγ_ge
  have hγ_eq : nextEpsIter α γ = e := by
    apply le_antisymm _ hγ_ge
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨δ, hδ⟩ | hlim
    · exact absurd h0 hγ_pos.ne'
    · rw [← hδ, Order.succ_eq_add_one, nextEpsIter_add_one]
      exact nextEps_le_of_lt_eps (hγ_min δ (hδ ▸ Order.lt_succ δ)) he
    · rw [nextEpsIter_limit α hlim]
      exact Ordinal.iSup_le fun ⟨δ, hδ⟩ => (hγ_min δ hδ).le
  refine ⟨γ, ⟨hγ_pos, hγ_eq⟩, ?_⟩
  rintro γ' ⟨_, hγ'eq⟩
  exact (nextEpsIter_strictMono α).injective (hγ'eq.trans hγ_eq.symm)

/-- Under `nextEpsIter α`, the small-`μ` condition on intermediate steps `0 < γ < β` is
equivalent to the small-`μ` condition on all epsilon ordinals in `(α, nextEpsIter α β)`. -/
theorem nextEpsIter_smallMu_iff_interval_smallMu (R : Rows) (α β : O) :
    (∀ γ : O, 0 < γ → γ < β → muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ) ↔
    (∀ e : O, α < e → e < nextEpsIter α β → (ω : O) ^ e = e → muVal R e ≤ e) := by
  constructor
  · intro h e hαe heβ he
    obtain ⟨γ, ⟨hγpos, rfl⟩, _⟩ := exists_unique_nextEpsIter_eq_of_isEps α hαe he
    have hγβ : γ < β := (nextEpsIter_strictMono α).lt_iff_lt.1 heβ
    exact h γ hγpos hγβ
  · intro h γ hγpos hγβ
    have hα_lt : α < nextEpsIter α γ := by
      simpa [nextEpsIter_zero] using nextEpsIter_strictMono α hγpos
    exact h (nextEpsIter α γ) hα_lt (nextEpsIter_strictMono α hγβ)
      (nextEpsIter_isEps_of_pos α hγpos)

end NextEpsIterEnumeration

/-! ### 2. Unconditional transfinite `nextEpsIter` orbit formula WITHOUT `κ`-fixity -/

section TransfiniteNextEpsOrbit

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Unconditional transfinite `nextEpsIter` orbit formula (NO `kappaVal R α = α` assumption):**
for every epsilon ordinal `α < A` and every `0 < β` with `nextEpsIter α β < A`, if every
intermediate step `0 < γ < β` satisfies `muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ`, then
`kappaVal R (nextEpsIter α β) = lhVal α * nextEpsIter α β = (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (lhVal α) + 1)`,
with `Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`. -/
theorem kappaVal_nextEpsIter_eq_lhVal_mul {α β : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hβpos : 0 < β) (hβA : nextEpsIter α β < A)
    (hsmall : ∀ γ : O, 0 < γ → γ < β → muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ) :
    kappaVal R (nextEpsIter α β) = lhVal α * nextEpsIter α β ∧
      kappaVal R (nextEpsIter α β) =
        (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (lhVal α) + 1) ∧
      Min1 (R 1) (lhVal α * nextEpsIter α β) ∧
      OpenWall R (lhVal α * nextEpsIter α β) ∧
      Stops R (lhVal α * nextEpsIter α β) ∧
      lhVal α * nextEpsIter α β < coreBound := by
  have hmain : ∀ δ : O, 0 < δ → δ ≤ β →
      kappaVal R (nextEpsIter α δ) = lhVal α * nextEpsIter α δ := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero => intro h0; exact (lt_irrefl 0 h0).elim
    | add_one γ ih =>
      intro _ hγ1
      rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ γ) with hγ0 | hγpos
      · rw [← hγ0, nextEpsIter_add_one, nextEpsIter_zero]
        exact (kappaVal_nextEps_eq_lhVal_mul_nextEps hR hαA hαep).1
      · have hγltβ : γ < β := (lt_add_one γ).trans_le hγ1
        have hγA : nextEpsIter α γ < A :=
          (nextEpsIter_strictMono α hγltβ).trans hβA
        have hγep : (ω : O) ^ nextEpsIter α γ = nextEpsIter α γ :=
          nextEpsIter_isEps_of_pos α hγpos
        have hγsm : muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ :=
          hsmall γ hγpos hγltβ
        have hih : kappaVal R (nextEpsIter α γ) = lhVal α * nextEpsIter α γ :=
          ih hγpos hγltβ.le
        rw [nextEpsIter_add_one,
          kappaVal_nextEps_eq_kappaVal_mul_nextEps_of_mu_le hR hγA hγep hγsm,
          hih, mul_assoc,
          mul_eps_eq_of_lt (eps_pos hγep) (lt_nextEps _) (nextEps_isEps _)]
    | limit γ hγ _ =>
      intro _ hγleβ
      have hγA : nextEpsIter α γ < A :=
        (nextEpsIter_monotone α hγleβ).trans_lt hβA
      have hγlim : IsEpsLimit (nextEpsIter α γ) := nextEpsIter_isEpsLimit α hγ
      have hαltγ : α < nextEpsIter α γ := by
        simpa [nextEpsIter_zero] using nextEpsIter_strictMono α hγ.pos
      have hsm_int : ∀ e : O, α < e → e < nextEpsIter α γ → (ω : O) ^ e = e → muVal R e ≤ e :=
        (nextEpsIter_smallMu_iff_interval_smallMu R α γ).1
          (fun η hηpos hηγ => hsmall η hηpos (hηγ.trans_le hγleβ))
      exact (kappaVal_at_limit_eq_lhVal_mul_of_smallMu_tail hR hγlim hγA hαltγ hαep hsm_int).1
  have hkeq := hmain β hβpos le_rfl
  have hEep : (ω : O) ^ nextEpsIter α β = nextEpsIter α β := nextEpsIter_isEps_of_pos α hβpos
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hlog : kappaVal R (nextEpsIter α β) =
      (nextEpsIter α β) ^ (Ordinal.log (nextEpsIter α β) (lhVal α) + 1) :=
    hkeq.trans (mul_eps_eq_opow_log_succ hlh_pos hEep)
  have hmin : Min1 (R 1) (lhVal α * nextEpsIter α β) := hkeq ▸ (kappaVal_spec hR hβA).1
  have hopen : OpenWall R (lhVal α * nextEpsIter α β) := (min1_iff_openWall hR _).1 hmin
  have hst : Stops R (lhVal α * nextEpsIter α β) :=
    (stops_iff_min1_of_isSuccLimit hR (isSuccLimit_mul_eps hlh_pos hEep)).2 hmin
  have hltc : lhVal α * nextEpsIter α β < coreBound := hkeq ▸ kappaVal_lt_coreBound hR hβA
  exact ⟨hkeq, hlog, hmin, hopen, hst, hltc⟩

/-- Unconditional `lhVal` envelope along a small-`μ` transfinite `nextEpsIter` orbit:
for every `0 < γ < β`, `lhVal (nextEpsIter α γ) < lhVal α * (nextEpsIter α γ)^2 < lhVal α * nextEpsIter α (γ + 1)`. -/
theorem lhVal_nextEpsIter_lt_lhVal_mul_sq {α β γ : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hβA : nextEpsIter α β < A)
    (hsmall : ∀ δ : O, 0 < δ → δ < β → muVal R (nextEpsIter α δ) ≤ nextEpsIter α δ)
    (hγpos : 0 < γ) (hγβ : γ < β) :
    lhVal (nextEpsIter α γ) < lhVal α * (nextEpsIter α γ * nextEpsIter α γ) ∧
      lhVal (nextEpsIter α γ) < lhVal α * nextEpsIter α (γ + 1) := by
  let E := nextEpsIter α γ
  have hEA : E < A := (nextEpsIter_strictMono α hγβ).trans hβA
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hγpos
  have hEsm : muVal R E ≤ E := hsmall γ hγpos hγβ
  have hkap : kappaVal R E = lhVal α * E :=
    (kappaVal_nextEpsIter_eq_lhVal_mul hR hαA hαep hγpos hEA
      (fun δ hδ0 hδγ => hsmall δ hδ0 (hδγ.trans hγβ))).1
  have h1 : lhVal E < lhVal α * (E * E) := by
    have hlt := lhVal_lt_kappa_mul_base_of_mu_le hR hEA hEep hEsm
    rwa [hkap, mul_assoc] at hlt
  have hE1ep : (ω : O) ^ nextEpsIter α (γ + 1) = nextEpsIter α (γ + 1) :=
    nextEpsIter_isEps_of_pos α (hγpos.trans (lt_add_one γ))
  have hElt : E < nextEpsIter α (γ + 1) := nextEpsIter_strictMono α (lt_add_one γ)
  have hsq : E * E < nextEpsIter α (γ + 1) := eps_isPrincipal_mul hE1ep hElt hElt
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  exact ⟨h1, h1.trans ((Ordinal.isNormal_mul_right hlh_pos).strictMono hsq)⟩

/-- Exact `Ordinal.log` invariance along a small-`μ` transfinite `nextEpsIter` orbit:
for every `0 < γ < β`, `Ordinal.log (nextEpsIter α β) (lhVal (nextEpsIter α γ)) = Ordinal.log (nextEpsIter α β) (lhVal α)`. -/
theorem log_nextEpsIter_lhVal_eq {α β γ : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hβA : nextEpsIter α β < A)
    (hsmall : ∀ δ : O, 0 < δ → δ < β → muVal R (nextEpsIter α δ) ≤ nextEpsIter α δ)
    (hγpos : 0 < γ) (hγβ : γ < β) :
    Ordinal.log (nextEpsIter α β) (lhVal (nextEpsIter α γ)) =
      Ordinal.log (nextEpsIter α β) (lhVal α) := by
  let E := nextEpsIter α β
  have hβpos : 0 < β := hγpos.trans hγβ
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hβpos
  have h1E : (1 : O) < E := (admissible_epsilon hEep).1
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hγA : nextEpsIter α γ < A := (nextEpsIter_strictMono α hγβ).trans hβA
  have hα_lt_γ : α < nextEpsIter α γ := by
    simpa [nextEpsIter_zero] using nextEpsIter_strictMono α hγpos
  have hγ_lt_β : nextEpsIter α γ < E := nextEpsIter_strictMono α hγβ
  have hle1 : lhVal α < lhVal (nextEpsIter α γ) :=
    (lhVal_lt_kappaVal_of_lt hR hα_lt_γ hγA).trans_le (kappaVal_le_lhVal hR hγA)
  have hle2 : lhVal (nextEpsIter α γ) < lhVal α * (nextEpsIter α γ * nextEpsIter α γ) :=
    (lhVal_nextEpsIter_lt_lhVal_mul_sq hR hαA hαep hβA hsmall hγpos hγβ).1
  have hsq_lt : nextEpsIter α γ * nextEpsIter α γ < E :=
    eps_isPrincipal_mul hEep hγ_lt_β hγ_lt_β
  have hupper : lhVal (nextEpsIter α γ) < E ^ (Ordinal.log E (lhVal α) + 1) := by
    have hlt_mul : lhVal α * (nextEpsIter α γ * nextEpsIter α γ) < lhVal α * E :=
      (Ordinal.isNormal_mul_right hlh_pos).strictMono hsq_lt
    exact (hle2.trans hlt_mul).trans_eq (mul_eps_eq_opow_log_succ hlh_pos hEep)
  apply le_antisymm
  · by_contra hgt
    have hsucc : Ordinal.log E (lhVal α) + 1 ≤ Ordinal.log E (lhVal (nextEpsIter α γ)) :=
      Order.add_one_le_of_lt (not_le.1 hgt)
    have hpow_le : E ^ (Ordinal.log E (lhVal α) + 1) ≤ lhVal (nextEpsIter α γ) :=
      ((Ordinal.opow_le_opow_iff_right h1E).2 hsucc).trans
        (Ordinal.opow_log_le_self E (hlh_pos.trans hle1).ne')
    exact hupper.not_ge hpow_le
  · exact Ordinal.log_mono_right E hle1.le

/-- **Exact 4-way `κ`-fixity / `TerminalCapClosed` / `IsEps` equivalence on any small-`μ`
transfinite `nextEpsIter` orbit:** for `E := nextEpsIter α β` (`0 < β`, `E < A`, small-`μ` on `(0, β)`),
`kappaVal R E = E ↔ lhVal α < E ↔ TerminalCapClosed R E ↔ (ω : O) ^ (kappaVal R E) = kappaVal R E`. -/
theorem kappaVal_nextEpsIter_eq_self_tfae {α β : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hβpos : 0 < β) (hβA : nextEpsIter α β < A)
    (hsmall : ∀ γ : O, 0 < γ → γ < β → muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ) :
    let E := nextEpsIter α β
    (kappaVal R E = E ↔ lhVal α < E) ∧
    (kappaVal R E = E ↔ TerminalCapClosed R E) ∧
    (kappaVal R E = E ↔ (ω : O) ^ (kappaVal R E) = kappaVal R E) := by
  intro E
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hβpos
  have hlh_pos : (0 : O) < lhVal α :=
    (eps_pos hαep).trans_le ((le_kappaVal hR hαA).trans (kappaVal_le_lhVal hR hαA))
  have hα_lt_E : α < E := by
    simpa [nextEpsIter_zero] using nextEpsIter_strictMono α hβpos
  have h12 : kappaVal R E = E ↔ lhVal α < E := by
    constructor
    · intro hfix
      exact (lhVal_lt_kappaVal_of_lt hR hα_lt_E hβA).trans_eq hfix
    · intro hlt
      rw [(kappaVal_nextEpsIter_eq_lhVal_mul hR hαA hαep hβpos hβA hsmall).1]
      exact mul_eps_eq_of_lt hlh_pos hlt hEep
  have h13 : kappaVal R E = E ↔ TerminalCapClosed R E :=
    kappaVal_eq_self_iff_terminalCapClosed hR hβA hEep
  have h14 : kappaVal R E = E ↔ (ω : O) ^ (kappaVal R E) = kappaVal R E := by
    constructor
    · intro hfix; rw [hfix]; exact hEep
    · intro hKep
      by_contra hne
      have hElt : E < kappaVal R E := (le_kappaVal hR hβA).lt_of_ne (Ne.symm hne)
      have hlh_lt : lhVal α < kappaVal R E := lhVal_lt_kappaVal_of_lt hR hα_lt_E hβA
      have hmul : lhVal α * E = kappaVal R E :=
        (kappaVal_nextEpsIter_eq_lhVal_mul hR hαA hαep hβpos hβA hsmall).1.symm
      exact (eps_isPrincipal_mul hKep hlh_lt hElt).ne hmul
  exact ⟨h12, h13, h14⟩

/-- **Sharp 6-way `Stops` equivalence on any small-`μ` transfinite `nextEpsIter` orbit above
`kappaVal R α`:** whenever `kappaVal R α < nextEpsIter α β`, `Stops`, `OpenWall`, `Min1`,
`lhVal α < E`, `kappaVal R E = E`, and `TerminalCapClosed R E` are all equivalent. -/
theorem stops_nextEpsIter_iff_of_kappa_lt {α β : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hβpos : 0 < β) (hβA : nextEpsIter α β < A)
    (hsmall : ∀ γ : O, 0 < γ → γ < β → muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ)
    (hkap_lt : kappaVal R α < nextEpsIter α β) :
    let E := nextEpsIter α β
    (Stops R E ↔ OpenWall R E) ∧
    (OpenWall R E ↔ Min1 (R 1) E) ∧
    (Min1 (R 1) E ↔ lhVal α < E) ∧
    (lhVal α < E ↔ kappaVal R E = E) ∧
    (kappaVal R E = E ↔ TerminalCapClosed R E) := by
  intro E
  have hEep : (ω : O) ^ E = E := nextEpsIter_isEps_of_pos α hβpos
  have hElim : IsSuccLimit E := eps_isSuccLimit hEep
  have htfae := kappaVal_nextEpsIter_eq_self_tfae hR hαA hαep hβpos hβA hsmall
  have hSM : Stops R E ↔ Min1 (R 1) E := stops_iff_min1_of_isSuccLimit hR hElim
  have hMO : Min1 (R 1) E ↔ OpenWall R E := min1_iff_openWall hR E
  have hSlh : Stops R E ↔ lhVal α < E := by
    constructor
    · intro hst
      by_contra hle
      exact not_stops_in_component_gap hR hαA hkap_lt (not_lt.1 hle) hst
    · intro hlt
      have hfix : kappaVal R E = E := htfae.1.2 hlt
      exact hSM.2 (hfix ▸ (kappaVal_spec hR hβA).1)
  exact ⟨hSM.trans hMO, hMO.symm, hSM.symm.trans hSlh, htfae.1.symm, htfae.2.1⟩

/-- Specialization to `nativeChainIndex d` for **every** `d : ℕ`: along any small-`μ` transfinite
`nextEpsIter` orbit above `nativeChainIndex d`, `kappaVal R E = chainValue (d + 2) * E`, with
`Min1`, `OpenWall`, `Stops`, and `< coreBound`. -/
theorem kappaVal_nextEpsIter_nativeChainIndex_eq (d : ℕ) {β : O}
    (hβpos : 0 < β) (hβA : nextEpsIter (nativeChainIndex d) β < A)
    (hsmall : ∀ γ : O, 0 < γ → γ < β →
      muVal R (nextEpsIter (nativeChainIndex d) γ) ≤ nextEpsIter (nativeChainIndex d) γ) :
    let E := nextEpsIter (nativeChainIndex d) β
    kappaVal R E = chainValue (d + 2) * E ∧
      Min1 (R 1) (chainValue (d + 2) * E) ∧
      OpenWall R (chainValue (d + 2) * E) ∧
      Stops R (chainValue (d + 2) * E) ∧
      chainValue (d + 2) * E < coreBound := by
  have h := kappaVal_nextEpsIter_eq_lhVal_mul hR
    (nativeChainIndex_lt_A d) (nativeChainIndex_isEps hR d) hβpos hβA hsmall
  rw [lhVal_nativeChainIndex d] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Exact 4-way `κ`-fixity / `TerminalCapClosed` / `IsEps` equivalence along any small-`μ`
transfinite `nextEpsIter` orbit above `nativeChainIndex d` (all `d : ℕ`). -/
theorem nativeChainIndex_nextEpsIter_tfae (d : ℕ) {β : O}
    (hβpos : 0 < β) (hβA : nextEpsIter (nativeChainIndex d) β < A)
    (hsmall : ∀ γ : O, 0 < γ → γ < β →
      muVal R (nextEpsIter (nativeChainIndex d) γ) ≤ nextEpsIter (nativeChainIndex d) γ) :
    let E := nextEpsIter (nativeChainIndex d) β
    (kappaVal R E = E ↔ chainValue (d + 2) < E) ∧
    (kappaVal R E = E ↔ TerminalCapClosed R E) ∧
    (kappaVal R E = E ↔ (ω : O) ^ (kappaVal R E) = kappaVal R E) := by
  have h := kappaVal_nextEpsIter_eq_self_tfae hR
    (nativeChainIndex_lt_A d) (nativeChainIndex_isEps hR d) hβpos hβA hsmall
  simpa only [lhVal_nativeChainIndex d] using h

end TransfiniteNextEpsOrbit

/-! ### 3. Arbitrary-supremum closure of `Stops`, all-level `nativeChainIndex` non-epsilon gap laws,
and `nextEpsLimit^[n]` tower closure -/

section StopsClosureAndAllLevelGaps

/-- **Arbitrary-supremum closure of `Stops` (set form):** for any `R : Rows` and any bounded set
`S : Set O` of `Stops` ordinals, `Stops R (sSup S)`. -/
theorem stops_sSup (R : Rows) {S : Set O} (hbdd : BddAbove S)
    (hS : ∀ L ∈ S, Stops R L) : Stops R (sSup S) := by
  intro x hx
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, csSup_empty] at hx
    exact not_lt_bot hx
  obtain ⟨L, hLS, hxL⟩ := (lt_csSup_iff hbdd hne).1 hx
  obtain ⟨y, hxy, hyL, hnr⟩ := hS L hLS x hxL
  exact ⟨y, hxy, hyL.trans_le (le_csSup hbdd hLS), hnr⟩

/-- **Arbitrary-supremum closure of `Stops` (indexed form):** for any family `f : ι → O`
with `∀ i, Stops R (f i)`, `Stops R (⨆ i, f i)` and `(⨆ i, f i) ≤ coreBound`. -/
theorem stops_iSup {R : Rows} (hR : presents (· ≤ 2) false R) {ι : Sort _} [Small.{0} ι]
    (f : ι → O) (hf : ∀ i, Stops R (f i)) :
    Stops R (⨆ i, f i) ∧ (⨆ i, f i) ≤ coreBound := by
  have hst : Stops R (⨆ i, f i) := by
    intro x hx
    obtain ⟨i, hxi⟩ := Ordinal.lt_iSup_iff.1 hx
    obtain ⟨y, hxy, hyi, hnr⟩ := hf i x hxi
    exact ⟨y, hxy, hyi.trans_le (Ordinal.le_iSup f i), hnr⟩
  exact ⟨hst, stops_upper hR _ hst⟩

/-- Exact `Stops R (oneInf stdΩ)` characterization via cofinal `Stops` points above each `towerID m`. -/
theorem stops_oneInf_iff_forall_m_exists_stops_gt_towerID {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    Stops R (oneInf stdΩ) ↔
      ∀ m : ℕ, ∃ L : O, towerID m < L ∧ L < oneInf stdΩ ∧ Stops R L := by
  constructor
  · intro hst m
    have hlt : towerID m < oneInf stdΩ := towerID_lt_W m
    have hcb : oneInf stdΩ ≤ coreBound := stops_upper hR _ hst
    have hm_lt_cb : towerID m < coreBound := hlt.trans_le hcb
    -- `Stops R (oneInf stdΩ)` implies `OpenWall`s are cofinal below `oneInf stdΩ`
    obtain ⟨X, hmX, XW, hXopen⟩ :=
      (HeightStopsUniformLower.stops_oneInf_iff_forall_level_exists_openWall hR).1 hst m
    -- Pick a limit `Stops` point in `(towerID m, oneInf stdΩ)`: since `oneInf stdΩ` is closed
    -- under `nextEps`, or use `kappaVal`? Wait: `X` itself may be a successor open wall `H + 1`,
    -- so instead take `nextEps`? No, `Stops R L` requires `L` to be a limit!
    -- Even simpler: since `oneInf stdΩ` is an epsilon limit, for any `x < oneInf stdΩ`,
    -- wait: we need an actual `Stops` point strictly between `towerID m` and `oneInf stdΩ`!
    -- Wait: if `oneInf stdΩ = coreBound`, `nativeChainRoot R k` are limit `Stops` cofinal in `coreBound`!
    -- If `oneInf stdΩ < coreBound`, `oneInf stdΩ = kappaVal R ξ` for a limit `ξ < A`, so `kappaVal R η`
    -- for limit `η < ξ` are limit `Stops` cofinal in `oneInf stdΩ`!
    rcases hcb.eq_or_lt with heq | hlt_cb
    · rw [heq] at hlt
      rw [← HeightStopsChainTower.iSup_nativeChainRoot_eq_coreBound hR] at hlt
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt
      have hkspec := HeightStopsChainTower.nativeChainRoot_stops_spec hR k
      exact ⟨HeightStopsChainTower.nativeChainRoot R k, hk, heq ▸ hkspec.2.2.2.2, hkspec.2.2.2.1⟩
    · have hmin : Min1 (R 1) (oneInf stdΩ) :=
        (stops_iff_min1_of_isSuccLimit hR HeightCoreThetaDichotomy.oneInf_isSuccLimit).1 hst
      obtain ⟨ξ, ⟨hξA, hξeq⟩, _⟩ :=
        HeightStopsChainTower.exists_unique_kappaVal_eq_of_min1_lt_coreBound hR hlt_cb hmin
      have hξlim : IsSuccLimit ξ :=
        (HeightStopsChainTower.kappaVal_isSuccLimit_iff hR hξA).1
          (hξeq.symm ▸ HeightCoreThetaDichotomy.oneInf_isSuccLimit)
      rw [← hξeq, RnKappaRecursion.kappaVal_limit hR hξlim hξA] at hlt
      obtain ⟨⟨η, hηξ⟩, hmη⟩ := Ordinal.lt_iSup_iff.1 hlt
      -- Take `η + ω < ξ` so it is a limit ordinal `< ξ`? Wait: `ξ` is an epsilon ordinal!
      -- By `eps_preimage_isEps`, `ξ` is an epsilon ordinal, hence `η + ω < ξ`!
      have hξep : (ω : O) ^ ξ = ξ :=
        HeightStopsEpsPreimageRigidity.eps_preimage_isEps hR hξA
          (hξeq.symm ▸ HeightStopsTerminalCaps.oneInf_isEps)
      have hηω_lt : η + ω < ξ := by
        have hpr : IsPrincipal (· + ·) ξ := hξep ▸ Ordinal.isPrincipal_add_omega0_opow ξ
        have hω_lt : (ω : O) < ξ := by
          calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
            _ < (ω : O) ^ ξ :=
                (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (admissible_epsilon hξep).1
            _ = ξ := hξep
        exact hpr hηξ hω_lt
      have hηω_lim : IsSuccLimit (η + ω) := by
        rw [Order.isSuccLimit_iff]
        refine ⟨fun h0 => (Ordinal.omega0_pos.trans_le le_add_self).ne'
          (le_antisymm (h0 (zero_le : (0 : O) ≤ _)) zero_le), ?_⟩
        intro a ha
        have hlt_a : a < η + ω := ha.lt
        have ha1 : a + 1 < η + ω := by
          by_cases hle : a < η
          · exact (Order.add_one_le_of_lt hle).trans_lt (lt_add_of_pos_right η Ordinal.omega0_pos)
          · have hge : η ≤ a := le_of_not_gt hle
            have hsub : a - η < ω := by
              by_contra hbad
              exact hlt_a.not_ge ((add_le_add_right (le_of_not_gt hbad) η).trans_eq
                (Ordinal.add_sub_cancel_of_le hge))
            have hsub1 : (a - η) + 1 < ω := Ordinal.isSuccLimit_omega0.add_one_lt hsub
            have heq' : η + ((a - η) + 1) = a + 1 := by
              rw [← add_assoc, Ordinal.add_sub_cancel_of_le hge]
            rw [← heq']
            exact (Ordinal.isNormal_add_right η).strictMono hsub1
        exact ha.2 (lt_add_one a) ha1
      have hηωA : η + ω < A := hηω_lt.trans hξA
      have hLgt : towerID m < kappaVal R (η + ω) :=
        hmη.trans (kappaVal_strictMono hR (lt_add_of_pos_right η Ordinal.omega0_pos) hηωA)
      have hLlt : kappaVal R (η + ω) < oneInf stdΩ :=
        hξeq ▸ kappaVal_strictMono hR hηω_lt hξA
      have hLlim : IsSuccLimit (kappaVal R (η + ω)) :=
        (HeightStopsChainTower.kappaVal_isSuccLimit_iff hR hηωA).2 hηω_lim
      have hLst : Stops R (kappaVal R (η + ω)) :=
        (stops_iff_min1_of_isSuccLimit hR hLlim).2 (kappaVal_spec hR hηωA).1
      exact ⟨kappaVal R (η + ω), hLgt, hLlt, hLst⟩
  · intro h
    choose f hf_gt hf_lt hf_st using h
    have hsup_eq : (⨆ m : ℕ, f m) = oneInf stdΩ := by
      apply le_antisymm
      · exact Ordinal.iSup_le fun m => (hf_lt m).le
      · rw [← iSup_towerID]
        exact Ordinal.iSup_le fun m => (hf_gt m).le.trans (Ordinal.le_iSup f m)
    rw [← hsup_eq]
    exact (stops_iSup hR f hf_st).1

/-- Exact `C = W` criterion via `Stops R (oneInf stdΩ)` and `chainValue (d + 2) < oneInf stdΩ`. -/
theorem coreBound_eq_oneInf_iff_stops_and_chainValue_lt {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    coreBound = oneInf stdΩ ↔
      Stops R (oneInf stdΩ) ∧ ∀ d : ℕ, chainValue (d + 2) < oneInf stdΩ := by
  rw [internal_test hR, rich_iff hR, and_comm]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hle d
    exact (HeightStopsChainTower.nativeChainRoot_interleaves_chainValue hR d).2.trans_le
      ((HeightStopsChainTower.nativeChainRoot_stops_spec hR (d + 1)).2.2.2.2.le.trans hle)
  · intro hcv
    rw [coreBound_eq_iSup_chainValue]
    exact Ordinal.iSup_le fun d => (hcv d).le

/-- Sufficient cofinal-`Stops` + `chainValue`-domination criterion for `coreBound = oneInf stdΩ`. -/
theorem coreBound_eq_oneInf_of_towerID_cofinal_stops_and_chainValue {R : Rows}
    (hR : presents (· ≤ 2) false R)
    (hStops : ∀ m : ℕ, ∃ L : O, towerID m < L ∧ L < oneInf stdΩ ∧ Stops R L)
    (hRich : ∀ d : ℕ, ∃ m : ℕ, chainValue (d + 2) < towerID m) :
    coreBound = oneInf stdΩ := by
  refine (coreBound_eq_oneInf_iff_stops_and_chainValue_lt hR).2 ⟨?_, ?_⟩
  · exact (stops_oneInf_iff_forall_m_exists_stops_gt_towerID hR).2 hStops
  · intro d
    obtain ⟨m, hm⟩ := hRich d
    exact hm.trans (towerID_lt_W m)

/-- **Unconditional all-level gap inequality:** for **every** `d : ℕ`,
`nextEps (nativeChainIndex (d + 1)) < chainValue (d + 3)`. -/
theorem nextEps_nativeChainIndex_succ_lt_chainValue {R : Rows}
    (hR : presents (· ≤ 2) false R) (d : ℕ) :
    nextEps (nativeChainIndex (d + 1)) < chainValue (d + 3) := by
  have hpos : (0 : O) < nextEps (nativeChainIndex (d + 1)) :=
    eps_pos (nextEps_isEps _)
  have h1lt : (1 : O) < ω + 1 :=
    Ordinal.one_lt_omega0.trans (lt_add_one ω)
  have hlt_mul : nextEps (nativeChainIndex (d + 1)) <
      nextEps (nativeChainIndex (d + 1)) * (ω + 1) := by
    simpa [mul_one] using (Ordinal.isNormal_mul_right hpos).strictMono h1lt
  exact hlt_mul.trans_le
    (HeightStopsChainTower.nextEps_mul_omega_add_one_le_chainValue_ge_three hR d)

/-- **Unconditional all-level non-epsilon rigidity at `nextEps (nativeChainIndex (d + 1))`:**
for **every** `d : ℕ`, `kappaVal R (nextEps (nativeChainIndex (d + 1)))` is neither fixed nor an
epsilon ordinal. -/
theorem kappaVal_nextEps_nativeChainIndex_succ_not_isEps {R : Rows}
    (hR : presents (· ≤ 2) false R) (d : ℕ) :
    let E := nextEps (nativeChainIndex (d + 1))
    kappaVal R E ≠ E ∧ (ω : O) ^ (kappaVal R E) ≠ kappaVal R E := by
  intro E
  have hiff := kappaVal_nextEps_isEps_iff hR
    (nativeChainIndex_lt_A (d + 1)) (nativeChainIndex_isEps hR (d + 1))
  have hlt : E < lhVal (nativeChainIndex (d + 1)) := by
    rw [lhVal_nativeChainIndex (d + 1)]
    exact nextEps_nativeChainIndex_succ_lt_chainValue hR d
  have hnotfix : kappaVal R E ≠ E := fun hfix => hlt.not_gt (hiff.2.1.1 hfix)
  have hnoteps : (ω : O) ^ (kappaVal R E) ≠ kappaVal R E := fun hep => hnotfix (hiff.1.1 hep)
  exact ⟨hnotfix, hnoteps⟩

/-- For **every** `d : ℕ`, whenever `kappaVal R (nativeChainIndex (d + 1)) < nextEps (nativeChainIndex (d + 1))`
(in particular whenever `kappaVal R (nativeChainIndex (d + 1)) = nativeChainIndex (d + 1)`),
`¬ Stops R (nextEps (nativeChainIndex (d + 1)))`. -/
theorem not_stops_nextEps_nativeChainIndex_succ_of_kappa_lt {R : Rows}
    (hR : presents (· ≤ 2) false R) (d : ℕ)
    (hkap : kappaVal R (nativeChainIndex (d + 1)) < nextEps (nativeChainIndex (d + 1))) :
    ¬ Stops R (nextEps (nativeChainIndex (d + 1))) := by
  have hle : nextEps (nativeChainIndex (d + 1)) ≤ lhVal (nativeChainIndex (d + 1)) := by
    rw [lhVal_nativeChainIndex (d + 1)]
    exact (nextEps_nativeChainIndex_succ_lt_chainValue hR d).le
  exact not_stops_in_component_gap hR (nativeChainIndex_lt_A (d + 1)) hkap hle

/-- Every positive Wilken tower level `towerID (m + 1)` (`m : ℕ`, including `BHO = towerID 1`)
is closed under `nextEpsLimit^[n]` (`= nextEpsIter · (ω * n)`) for every `n : ℕ`. -/
theorem nextEpsLimit_iterate_lt_towerID_succ (m n : ℕ) {α : O} (hα : α < towerID (m + 1)) :
    nextEpsLimit^[n] α < towerID (m + 1) ∧ nextEpsIter α (ω * n) < towerID (m + 1) := by
  have h : nextEpsLimit^[n] α < towerID (m + 1) := by
    induction n with
    | zero => simpa using hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_towerID_succ m ih
  exact ⟨h, (nextEpsLimit_iterate_eq_mul_omega0 α n) ▸ h⟩

/-- Wilken's `oneInf stdΩ` is unconditionally closed under `nextEpsLimit^[n]` (`= nextEpsIter · (ω * n)`). -/
theorem nextEpsLimit_iterate_lt_oneInf (n : ℕ) {α : O} (hα : α < oneInf stdΩ) :
    nextEpsLimit^[n] α < oneInf stdΩ ∧ nextEpsIter α (ω * n) < oneInf stdΩ := by
  have h : nextEpsLimit^[n] α < oneInf stdΩ := by
    induction n with
    | zero => simpa using hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_oneInf ih
  exact ⟨h, (nextEpsLimit_iterate_eq_mul_omega0 α n) ▸ h⟩

/-- `A = canonicalAnswer 2` is unconditionally closed under `nextEpsLimit^[n]` (`= nextEpsIter · (ω * n)`). -/
theorem nextEpsLimit_iterate_lt_A {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {α : O} (hα : α < A) :
    nextEpsLimit^[n] α < A ∧ nextEpsIter α (ω * n) < A := by
  have h : nextEpsLimit^[n] α < A := by
    induction n with
    | zero => simpa using hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_A hR ih
  exact ⟨h, (nextEpsLimit_iterate_eq_mul_omega0 α n) ▸ h⟩

end StopsClosureAndAllLevelGaps

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaSqPlusOmega : NONote := ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 .zero), by decide⟩
private def nPowOmegaSqPlusOmega : NONote := ⟨.oadd nOmegaSqPlusOmega.val 1 .zero, by decide⟩
private def nPowOmegaSqPlusOmegaEnd : NONote :=
  ⟨.oadd nOmegaSqPlusOmega.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val)), by decide⟩
private def nPowOmegaSqPlusOmegaPast : NONote :=
  ⟨.oadd nOmegaSqPlusOmega.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val)), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nPowOmegaCube : NONote := ⟨.oadd nOmegaCube.val 1 .zero, by decide⟩
private def nPowOmegaCubeEnd : NONote :=
  ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nThree.val), by decide⟩
private def nPowOmegaCubePast : NONote :=
  ⟨.oadd nOmegaCube.val 1 (.oadd nThree.val 1 nFour.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 2 + ω)) = ω ^ (ω ^ 2 + ω) + ω ^ 2 + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_pow_omegaSq_add_omega :
    endpoint nPowOmegaSqPlusOmega.val = nPowOmegaSqPlusOmegaEnd.val := by decide

theorem r1calc_interval_pow_omegaSq_add_omega_at_wall :
    intervalCheck nPowOmegaSqPlusOmega nPowOmegaSqPlusOmegaEnd = true := by decide

theorem r1calc_interval_pow_omegaSq_add_omega_past_wall :
    intervalCheck nPowOmegaSqPlusOmega nPowOmegaSqPlusOmegaPast = false := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω ^ 3)) = ω ^ (ω ^ 3) + ω ^ 3 + 3` (`by decide`). -/
theorem r1calc_endpoint_pow_omegaCube :
    endpoint nPowOmegaCube.val = nPowOmegaCubeEnd.val := by decide

theorem r1calc_interval_pow_omegaCube_at_wall :
    intervalCheck nPowOmegaCube nPowOmegaCubeEnd = true := by decide

theorem r1calc_interval_pow_omegaCube_past_wall :
    intervalCheck nPowOmegaCube nPowOmegaCubePast = false := by decide

end R1CalculatorChecks

#print axioms exists_unique_nextEpsIter_eq_of_isEps
#print axioms nextEpsIter_smallMu_iff_interval_smallMu
#print axioms kappaVal_nextEpsIter_eq_lhVal_mul
#print axioms lhVal_nextEpsIter_lt_lhVal_mul_sq
#print axioms log_nextEpsIter_lhVal_eq
#print axioms kappaVal_nextEpsIter_eq_self_tfae
#print axioms stops_nextEpsIter_iff_of_kappa_lt
#print axioms kappaVal_nextEpsIter_nativeChainIndex_eq
#print axioms nativeChainIndex_nextEpsIter_tfae
#print axioms stops_sSup
#print axioms stops_iSup
#print axioms stops_oneInf_iff_forall_m_exists_stops_gt_towerID
#print axioms coreBound_eq_oneInf_iff_stops_and_chainValue_lt
#print axioms coreBound_eq_oneInf_of_towerID_cofinal_stops_and_chainValue
#print axioms nextEps_nativeChainIndex_succ_lt_chainValue
#print axioms kappaVal_nextEps_nativeChainIndex_succ_not_isEps
#print axioms not_stops_nextEps_nativeChainIndex_succ_of_kappa_lt
#print axioms nextEpsLimit_iterate_lt_towerID_succ
#print axioms nextEpsLimit_iterate_lt_oneInf
#print axioms nextEpsLimit_iterate_lt_A
#print axioms r1calc_endpoint_pow_omegaSq_add_omega
#print axioms r1calc_interval_pow_omegaSq_add_omega_at_wall
#print axioms r1calc_interval_pow_omegaSq_add_omega_past_wall
#print axioms r1calc_endpoint_pow_omegaCube
#print axioms r1calc_interval_pow_omegaCube_at_wall
#print axioms r1calc_interval_pow_omegaCube_past_wall

end LogicUnity.CrossRepo.HeightStopsTransfiniteOrbit
