import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.HeightStopsTerminalCaps
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import R1Calculator

/-!
# HEIGHT (`Stops`): Exact `Stops`–`κ` Classification, Component `Stops`-Gaps,
and Unconditional All-`n` `nativeChainIndex` `μ`/`chainValue`/`Stops` Tower

Target: `ROADMAP.md` Queue 1 (`HEIGHT`, `C = W`, **Stops** priority).

All main theorems below are unconditional in pure `R₂` (`presents (· ≤ 2) false R`) against the
unmodified repository:

1. **Exact `Stops`–`κ` classification and component `Stops`-gaps:**
   - `exists_unique_kappaVal_eq_of_min1_lt_coreBound`: every `Min1 (R 1) L` with `L < coreBound`
     is uniquely of the form `kappaVal R ξ` for `ξ < A`.
   - `kappaVal_isSuccLimit_iff`: for `ξ < A`, `IsSuccLimit (kappaVal R ξ) ↔ IsSuccLimit ξ`.
   - `stops_iff_zero_or_coreBound_or_exists_limit_kappaVal`: for every ordinal `L`,
     `Stops R L ↔ L = 0 ∨ L = coreBound ∨ ∃ ξ < A, IsSuccLimit ξ ∧ kappaVal R ξ = L`
     (and for limit `L`, `Stops R L ↔ L = coreBound ∨ ∃ ξ < A, IsSuccLimit ξ ∧ kappaVal R ξ = L`).
   - `not_stops_in_component_gap`: for every `ξ < A` and `L ∈ (kappaVal R ξ, lhVal ξ]`,
     `¬ Stops R L`.
   - `not_stops_chainValue`: for every `n : ℕ`, `¬ Stops R (chainValue (n + 2))`.

2. **Unconditional all-`n` `nativeChainIndex` `μ`, terminal-chart, and `chainValue` structure:**
   - `nativeChainIndex_isEps`: every `nativeChainIndex n` (`n : ℕ`) is an epsilon number `< A`.
   - `nextEps_nativeChainIndex_le_succ`: `nextEps (nativeChainIndex n) ≤ nativeChainIndex (n + 1)`
     for all `n : ℕ`.
   - `nextEps_le_mu_nativeChainIndex_succ`: for **every** `n : ℕ`,
     `nextEps (nativeChainIndex (n + 1)) ≤ muVal R (nativeChainIndex (n + 1))` (generalizing
     `NativeMuFirstLevel.nextEps_le_mu_nativeChainIndex_one` from `n = 0` to all `n`).
   - `terminalCap_gt_firstPair_of_chain_ge_four`: for **every** `n : ℕ`, at
     `α := nativeChainIndex (n + 2)` (hosting `(n + 4)`-chains), the terminal chart top is
     strictly above `nextEps α * (ω + 1)`.
   - `chainValue_ge_four_gt_nextEps_mul_omega_add_one`: for **every** `n : ℕ`,
     `nextEps (nativeChainIndex (n + 2)) * (ω + 1) < chainValue (n + 4)` (showing that the exact
     `n = 0` equality `chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1)` becomes strict for
     every chain length `≥ 4`).

3. **Unconditional `Stops` / `OpenWall` tower along `nativeChainIndex` and `nextEps`,
   and exact `Stops R (oneInf stdΩ)` classification:**
   - `nextEps_lt_A`: `A = canonicalAnswer 2` is closed under `nextEps`.
   - `nativeChainRoot R n := kappaVal R (nativeChainIndex n)`: strictly increasing, cofinal in
     `coreBound`, with `nativeChainRoot R 0 = ε_ 0 = towerID 0`, `nativeChainRoot R 1 = nativeChainIndex 1`,
     `Stops R (nativeChainRoot R n)` and `OpenWall R (nativeChainRoot R n)` for all `n : ℕ`,
     strictly interleaved with `chainValue (n + 2)`.
   - `nextEpsRoot R n := kappaVal R (nextEps (nativeChainIndex n))`: unconditional limit `Stops` /
     `OpenWall` witness satisfying `chainValue (n + 2) < nextEpsRoot R n ≤ nativeChainRoot R (n + 1)`.
   - `stops_oneInf_classification` and `coreBound_eq_oneInf_iff_nativeChainRoot`: exact
     characterizations of `Stops R (oneInf stdΩ)` and `coreBound = oneInf stdΩ` via `kappaVal`
     preimages and `nativeChainRoot`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** illustrating component `Stops`-gaps
   `[x, endpoint x]` and the next open wall `endpoint x + 1`.
-/

namespace LogicUnity.CrossRepo.HeightStopsChainTower

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon rel1 rel2)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.RnKappaIndex
  (Min1 IsLh laws root root_min root_le root_le_of wall_of_isLh mem_canonicalRange_iff)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound kappaVal_strictMono kappaVal_zero
   kappaVal_succ kappaVal_limit lhVal_lt_kappaVal_of_lt kappaVal_le_lhVal le_kappaVal
   lhVal_mem lhVal_valueIndex valueIndex_lhVal kappaVal_eq_root_lhVal)
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex valueIndex_lt_answer)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal nuVal lh2)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper internal_test)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit oneInf_isSuccLimit)
open LogicUnity.CrossRepo.HeightChainReachUpsilon
  (boundedReach_of_lt_coreBound isLh_lt_coreBound)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightRichChainUpper (nativeChainIndex_zero_eq_eps0)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (nativeChainIndex_strictMono lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (firstRelativePair_eps next_le_mu_of_terminal_host' relativeChainTop_pair
   kappa_nativeChainIndex_one_fixed chainValue_three)

/-! ### 1. Exact `Stops`–`κ` classification and component `Stops`-gaps -/

section StopsClassification

/-- `Stops R 0` holds vacuously. -/
theorem stops_zero (R : Rows) : Stops R 0 := fun _ hx => (not_lt_bot hx).elim

/-- No successor ordinal satisfies `Stops R`. -/
theorem not_stops_succ (R : Rows) (a : O) : ¬ Stops R (a + 1) := by
  intro hs
  obtain ⟨y, hay, hy, _⟩ := hs a (lt_add_one a)
  exact (Order.add_one_le_of_lt hay).not_gt hy

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- Every `Min1 (R 1) L` strictly below `coreBound` is uniquely `kappaVal R ξ` for some `ξ < A`. -/
theorem exists_unique_kappaVal_eq_of_min1_lt_coreBound {L : O}
    (hL : L < coreBound) (hmin : Min1 (R 1) L) :
    ∃! ξ : O, ξ < A ∧ kappaVal R ξ = L := by
  have hbd := boundedReach_of_lt_coreBound hR hL
  obtain ⟨H, hHlh⟩ := (RnKappaIndex.exists_lh_iff_boundedReach hR).2 hbd
  have hHwall : HardWall R H := wall_of_isLh (laws hR) hmin hHlh
  have hHlt : H < coreBound := isLh_lt_coreBound hR hL hHlh
  have hHmem := (mem_canonicalRange_iff hR).2 ⟨hHlt, hHwall⟩
  let ξ : O := valueIndex ⟨H, hHmem⟩
  have hξA : ξ < A := valueIndex_lt_answer ⟨H, hHmem⟩
  have hlh : lhVal ξ = H := lhVal_valueIndex ⟨H, hHmem⟩
  have hroot : root (R 1) H = L := by
    apply le_antisymm
    · exact root_le_of hHlh.1
    · by_contra hlt
      exact hmin (root (R 1) H) (not_le.1 hlt)
        ((laws hR).between (RnKappaIndex.root_mem (laws hR) H) (not_le.1 hlt).le ((laws hR).le hHlh.1))
  have hk : kappaVal R ξ = L := by
    rw [kappaVal_eq_root_lhVal R hξA, hlh, hroot]
  refine ⟨ξ, ⟨hξA, hk⟩, ?_⟩
  rintro η ⟨hηA, hηk⟩
  rcases lt_trichotomy η ξ with hlt | heq | hgt
  · exact ((kappaVal_strictMono hR hlt hξA).ne (hηk.trans hk.symm)).elim
  · exact heq
  · exact ((kappaVal_strictMono hR hgt hηA).ne (hk.trans hηk.symm)).elim

/-- For every `ξ < A`, `kappaVal R ξ` is a limit ordinal iff `ξ` is a limit ordinal. -/
theorem kappaVal_isSuccLimit_iff {ξ : O} (hξ : ξ < A) :
    IsSuccLimit (kappaVal R ξ) ↔ IsSuccLimit ξ := by
  constructor
  · intro hlim
    have hne0 : ξ ≠ 0 := by
      rintro rfl
      rw [kappaVal_zero hR] at hlim
      exact hlim.not_isMin isMin_bot
    refine Ordinal.isSuccLimit_iff.2 ⟨hne0, ?_⟩
    intro η hη
    have hη1 : η + 1 = ξ := Order.succ_eq_of_covBy hη
    have hsucc : kappaVal R ξ = lhVal η + 1 := by
      rw [← hη1]
      exact kappaVal_succ hR (hη1.symm ▸ hξ)
    rw [hsucc] at hlim
    exact (Order.not_isSuccLimit_succ (lhVal η)) hlim
  · intro hlim
    have hpos : (0 : O) < kappaVal R ξ := by
      rw [← kappaVal_zero hR]
      exact kappaVal_strictMono hR hlim.bot_lt hξ
    refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
    intro a ha
    have ha_lt : a < kappaVal R ξ := ha.lt
    rw [kappaVal_limit hR hlim hξ] at ha_lt
    obtain ⟨η, hηlt⟩ := Ordinal.lt_iSup_iff.1 ha_lt
    have hη1 : η.1 + 1 < ξ := hlim.add_one_lt η.2
    have hstep : kappaVal R η.1 < kappaVal R (η.1 + 1) :=
      kappaVal_strictMono hR (lt_add_one η.1) (hη1.trans hξ)
    have htop : kappaVal R (η.1 + 1) < kappaVal R ξ :=
      kappaVal_strictMono hR hη1 hξ
    exact ha.2 (hηlt.trans hstep) htop

/-- **Exact global classification of `Stops R L`:**
an ordinal `L` satisfies `Stops R L` iff `L = 0`, `L = coreBound`, or `L = kappaVal R ξ` for a
limit index `ξ < A`. -/
theorem stops_iff_zero_or_coreBound_or_exists_limit_kappaVal (L : O) :
    Stops R L ↔ L = 0 ∨ L = coreBound ∨ ∃ ξ < A, IsSuccLimit ξ ∧ kappaVal R ξ = L := by
  constructor
  · intro hs
    have hle : L ≤ coreBound := stops_upper hR L hs
    rcases hle.lt_or_eq with hlt | rfl
    · rcases eq_zero_or_pos L with rfl | hpos
      · exact Or.inl rfl
      · have hlim : IsSuccLimit L := by
          refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
          intro a ha
          have heq : a + 1 = L := Order.succ_eq_of_covBy ha
          exact not_stops_succ R a (heq ▸ hs)
        have hmin : Min1 (R 1) L := (stops_iff_min1_of_isSuccLimit hR hlim).1 hs
        obtain ⟨ξ, ⟨hξA, hξk⟩, _⟩ := exists_unique_kappaVal_eq_of_min1_lt_coreBound hR hlt hmin
        have hξlim : IsSuccLimit ξ := (kappaVal_isSuccLimit_iff hR hξA).1 (hξk.symm ▸ hlim)
        exact Or.inr (Or.inr ⟨ξ, hξA, hξlim, hξk⟩)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨ξ, hξA, hξlim, rfl⟩)
    · exact stops_zero R
    · exact ((internal_test hR coreBound).1 rfl).2
    · exact (stops_iff_min1_of_isSuccLimit hR ((kappaVal_isSuccLimit_iff hR hξA).2 hξlim)).2
        (kappaVal_spec hR hξA).1

/-- Exact classification of `Stops R L` for any limit ordinal `L`. -/
theorem stops_iff_coreBound_or_exists_limit_kappaVal_of_isSuccLimit {L : O} (hlim : IsSuccLimit L) :
    Stops R L ↔ L = coreBound ∨ ∃ ξ < A, IsSuccLimit ξ ∧ kappaVal R ξ = L := by
  rw [stops_iff_zero_or_coreBound_or_exists_limit_kappaVal hR L]
  have hne : L ≠ 0 := hlim.bot_lt.ne'
  simp [hne]

/-- **Component `Stops`-gap theorem:** no ordinal strictly above `kappaVal R ξ` and at most
`lhVal ξ` satisfies `Stops R`. -/
theorem not_stops_in_component_gap {ξ L : O} (hξ : ξ < A)
    (hlo : kappaVal R ξ < L) (hhi : L ≤ lhVal ξ) : ¬ Stops R L := by
  intro hs
  obtain ⟨y, hky, hyL, hnot⟩ := hs (kappaVal R ξ) hlo
  have h1 : R 1 (kappaVal R ξ) y :=
    (laws hR).between (kappaVal_spec hR hξ).2.1.1 hky.le (hyL.le.trans hhi)
  exact hnot h1

/-- Whenever a component is nontrivial (`kappaVal R ξ < lhVal ξ`), its hard-wall top `lhVal ξ`
does not satisfy `Stops R`. -/
theorem not_stops_lhVal_of_kappaVal_lt {ξ : O} (hξ : ξ < A)
    (hlt : kappaVal R ξ < lhVal ξ) : ¬ Stops R (lhVal ξ) :=
  not_stops_in_component_gap hR hξ hlt le_rfl

/-- Every canonical chain value `chainValue (n + 2)` (`n : ℕ`) fails `Stops R`. -/
theorem not_stops_chainValue (n : ℕ) : ¬ Stops R (chainValue (n + 2)) := by
  let α := nativeChainIndex n
  have hαA : α < A := nativeChainIndex_lt_A n
  have hlh : lhVal α = chainValue (n + 2) := lhVal_nativeChainIndex n
  rw [← hlh]
  apply not_stops_lhVal_of_kappaVal_lt hR hαA
  cases n with
  | zero =>
    have h0 : nativeChainIndex 0 = ε_ 0 := nativeChainIndex_zero_eq_eps0 hR
    change kappaVal R (nativeChainIndex 0) < lhVal (nativeChainIndex 0)
    rw [h0, RnKappaRecursion.kappaVal_eps0 hR, HeightRichChainUpper.lhVal_eps0_eq hR]
    have h1 : (1 : O) < ω + 1 := Ordinal.one_lt_omega0.trans (lt_add_one ω)
    have hpos : (0 : O) < ε_ 0 := Ordinal.epsilon_pos 0
    simpa [mul_one] using (mul_lt_mul_iff_right₀ hpos).2 h1
  | succ m =>
    obtain ⟨hep, _, _⟩ := terminal_data_for_native_chain hR m
    obtain ⟨ha1, hai⟩ := admissible_epsilon hep
    have hpos : (0 : O) < muVal R α :=
      zero_lt_one.trans (Ordinal.one_lt_omega0.trans_le (RnCarlsonRow2Recurrence.omega0_le_muVal hR hαA hep))
    have hv0 := RnCarlsonRow2Recurrence.nuVal_zero hR ha1 hαA hai
    have hvlt := (RnCarlsonRow2Recurrence.nuVal_lt_nuVal_iff hR ha1 hαA hai hpos.le le_rfl).2 hpos
    have hvle := (RnCarlsonRow2Recurrence.nuVal_mem_nuSet hR ha1 hαA hai le_rfl).1.2
    exact (hv0 ▸ hvlt).trans_le hvle

end StopsClassification

/-! ### 2. Unconditional all-`n` `nativeChainIndex` `μ`, terminal-chart, and `chainValue` structure -/

section NativeChainTower

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- Every `nativeChainIndex (n + 1)` is an epsilon ordinal. -/
theorem nativeChainIndex_succ_isEps (n : ℕ) :
    (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
  (terminal_data_for_native_chain hR n).1

/-- Every `nativeChainIndex n` (`n : ℕ`) is an epsilon ordinal. -/
theorem nativeChainIndex_isEps : ∀ n : ℕ, (ω : O) ^ nativeChainIndex n = nativeChainIndex n
  | 0 => by
    rw [nativeChainIndex_zero_eq_eps0 hR]
    exact Ordinal.omega0_opow_epsilon 0
  | n + 1 => nativeChainIndex_succ_isEps hR n

/-- Every `nativeChainIndex n` (`n : ℕ`) is a limit ordinal. -/
theorem nativeChainIndex_isSuccLimit (n : ℕ) : IsSuccLimit (nativeChainIndex n) := by
  have hep := nativeChainIndex_isEps hR n
  have hpos : (0 : O) < nativeChainIndex n := zero_lt_one.trans (admissible_epsilon hep).1
  exact hep ▸ isSuccLimit_omega0_opow hpos

/-- For every `n : ℕ`, the next epsilon number above `nativeChainIndex n` is at most
`nativeChainIndex (n + 1)`. -/
theorem nextEps_nativeChainIndex_le_succ (n : ℕ) :
    nextEps (nativeChainIndex n) ≤ nativeChainIndex (n + 1) :=
  nextEps_le_of_lt_eps (nativeChainIndex_strictMono (Nat.lt_succ_self n))
    (nativeChainIndex_succ_isEps hR n)

/-- **Unconditional all-`n` `μ`-threshold:** for every `n : ℕ`, the canonical `(n + 3)`-chain host
`nativeChainIndex (n + 1)` satisfies `nextEps (nativeChainIndex (n + 1)) ≤ muVal R (nativeChainIndex (n + 1))`. -/
theorem nextEps_le_mu_nativeChainIndex_succ (n : ℕ) :
    nextEps (nativeChainIndex (n + 1)) ≤ muVal R (nativeChainIndex (n + 1)) := by
  obtain ⟨⟨aa, ep, t, ⟨f, hsm, hrel, hlast⟩, cap⟩, -⟩ := native_chain_first_terminal_host hR n
  let i0 : Fin (n + 2) := ⟨0, by omega⟩
  let i1 : Fin (n + 2) := ⟨1, by omega⟩
  have h01 : f i0 < f i1 := hsm (Fin.mk_lt_mk.2 (by decide))
  have hr01 : rel2 (nativeChainIndex (n + 1)) (f i0) (f i1) :=
    hrel i0 i1 (Fin.mk_le_mk.2 (by decide))
  have hpair : RelativeChainTop (nativeChainIndex (n + 1)) 0 (f i1) :=
    relativeChainTop_pair h01 hr01
  have hle_t : f i1 ≤ t := by
    rw [← hlast]
    exact hsm.monotone (nativeChain_le_last i1)
  have hcap1 :
      liftChart R (nativeChainIndex (n + 1))
        (nuVal R (nativeChainIndex (n + 1)) (muVal R (nativeChainIndex (n + 1)))) (f i1) ≤
      lh2 R (nuVal R (nativeChainIndex (n + 1)) (muVal R (nativeChainIndex (n + 1)))) :=
    ((chart_strictMono hR aa ep).monotone hle_t).trans cap
  exact next_le_mu_of_terminal_host' hR aa ep hpair hcap1

/-- Helper: `liftChart R α v x ≥ x` for all `x` when `α < A` is an epsilon ordinal. -/
private theorem le_liftChart {α v x : O} (aa : α < A) (ep : (ω : O) ^ α = α) :
    x ≤ liftChart R α v x := by
  have hp : (0 : O) < α := zero_lt_one.trans (admissible_epsilon ep).1
  have hαk : α ≤ kappaVal R α := le_kappaVal hR aa
  have hmod : x % α < α := Ordinal.mod_lt x hp.ne'
  have hrk : x % α ≤ kappaVal R (x % α) := le_kappaVal hR (hmod.trans aa)
  calc x = α * (x / α) + x % α := (Ordinal.div_add_mod x α).symm
    _ ≤ kappaVal R α * (x / α) + kappaVal R (x % α) :=
      add_le_add (mul_le_mul_left hαk (x / α)) hrk
    _ ≤ v + (kappaVal R α * (x / α) + kappaVal R (x % α)) := le_add_self
    _ = liftChart R α v x := by rw [liftChart, add_assoc]

/-- Helper: `lowerChart R α v d ≤ d` whenever `v ≤ d`. -/
private theorem lowerChart_le_self {α v d : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (hvd : v ≤ d) : lowerChart R α v d ≤ d := by
  have h1 : liftChart R α v (lowerChart R α v d) ≤ d :=
    (chart_adjunction hR aa ep hvd).2 le_rfl
  exact (le_liftChart hR aa ep).trans h1

/-- **Unconditional strict terminal-chart lower bound for all `4+`-chains (`n : ℕ`):**
at `α := nativeChainIndex (n + 2)` (hosting `(n + 4)`-chains), the terminal chart top lies
strictly above `nextEps α * (ω + 1)`. -/
theorem terminalCap_gt_firstPair_of_chain_ge_four (n : ℕ) :
    let α := nativeChainIndex (n + 2)
    nextEps α * (ω + 1) < lowerChart R α (nuVal R α (muVal R α)) (lhVal α) := by
  intro α
  obtain ⟨ep, _, ⟨f, hsm, hrel, hlast⟩⟩ := terminal_data_for_native_chain hR (n + 1)
  have hfp := firstRelativePair_eps ep
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : f i0 < f i1 := hsm (Fin.mk_lt_mk.2 (by decide))
  have h12 : f i1 < f i2 := hsm (Fin.mk_lt_mk.2 (by decide))
  have hr01 : rel2 α (f i0) (f i1) := hrel i0 i1 (Fin.mk_le_mk.2 (by decide))
  have hge1 : nextEps α * (ω + 1) ≤ f i1 := hfp.first_pair (f i0) (f i1) h01 hr01
  have hle_last : f i2 ≤ lowerChart R α (nuVal R α (muVal R α)) (lhVal α) := by
    rw [← hlast]
    exact hsm.monotone (nativeChain_le_last i2)
  exact (hge1.trans_lt h12).trans_le hle_last

/-- **Unconditional strict `chainValue` lower bound for all `4+`-chains (`n : ℕ`):**
`nextEps (nativeChainIndex (n + 2)) * (ω + 1) < chainValue (n + 4)`. -/
theorem chainValue_ge_four_gt_nextEps_mul_omega_add_one (n : ℕ) :
    nextEps (nativeChainIndex (n + 2)) * (ω + 1) < chainValue (n + 4) := by
  let α := nativeChainIndex (n + 2)
  have hαA : α < A := nativeChainIndex_lt_A (n + 2)
  have hep : (ω : O) ^ α = α := nativeChainIndex_succ_isEps hR (n + 1)
  obtain ⟨ha1, hai⟩ := admissible_epsilon hep
  have hvL : nuVal R α (muVal R α) ≤ lhVal α :=
    (RnCarlsonRow2Recurrence.nuVal_mem_nuSet hR ha1 hαA hai le_rfl).1.2
  have hlt := terminalCap_gt_firstPair_of_chain_ge_four hR n
  have hle : lowerChart R α (nuVal R α (muVal R α)) (lhVal α) ≤ lhVal α :=
    lowerChart_le_self hR hαA hep hvL
  rw [← lhVal_nativeChainIndex (n + 2)]
  exact hlt.trans_le hle

/-- Uniform lower bound for all `3+`-chains (`n : ℕ`):
`nextEps (nativeChainIndex (n + 1)) * (ω + 1) ≤ chainValue (n + 3)`
(equality at `n = 0`, strict inequality for all `n ≥ 1`). -/
theorem nextEps_mul_omega_add_one_le_chainValue_ge_three :
    ∀ n : ℕ, nextEps (nativeChainIndex (n + 1)) * (ω + 1) ≤ chainValue (n + 3)
  | 0 => (chainValue_three hR).ge
  | n + 1 => (chainValue_ge_four_gt_nextEps_mul_omega_add_one hR n).le

end NativeChainTower

/-! ### 3. Unconditional `Stops` / `OpenWall` tower along `nativeChainIndex` & `nextEps`,
and exact `Stops R (oneInf stdΩ)` classification -/

section StopsTowerAndOneInf

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- `A = canonicalAnswer 2` is closed under `nextEps`. -/
theorem nextEps_lt_A {x : O} (hx : x < A) : nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.1 hx
  exact (nextEps_le_of_lt_eps hxn (nativeChainIndex_isEps hR n)).trans_lt (nativeChainIndex_lt_A n)

/-- The `n`-th canonical native chain root `K n := kappaVal R (nativeChainIndex n)`. -/
noncomputable def nativeChainRoot (R : Rows) (n : ℕ) : O :=
  kappaVal R (nativeChainIndex n)

/-- The `n`-th `nextEps`-interleaved native root
`nextEpsRoot R n := kappaVal R (nextEps (nativeChainIndex n))`. -/
noncomputable def nextEpsRoot (R : Rows) (n : ℕ) : O :=
  kappaVal R (nextEps (nativeChainIndex n))

theorem nativeChainRoot_strictMono : StrictMono (nativeChainRoot R) := fun _ _ h =>
  kappaVal_strictMono hR (nativeChainIndex_strictMono h) (nativeChainIndex_lt_A _)

theorem nativeChainRoot_zero : nativeChainRoot R 0 = ε_ 0 ∧ nativeChainRoot R 0 = towerID 0 := by
  have h1 : nativeChainRoot R 0 = ε_ 0 := by
    rw [nativeChainRoot, nativeChainIndex_zero_eq_eps0 hR]
    exact RnKappaRecursion.kappaVal_eps0 hR
  exact ⟨h1, HeightRichChainUpper.kappaVal_nativeChainIndex_zero_eq_towerID_zero hR⟩

theorem nativeChainRoot_one : nativeChainRoot R 1 = nativeChainIndex 1 :=
  kappa_nativeChainIndex_one_fixed hR

/-- **Unconditional all-`n` native `Stops` / `OpenWall` tower:**
every `nativeChainRoot R n` is a limit `Min1` / `OpenWall` / `Stops` witness strictly below
`coreBound`. -/
theorem nativeChainRoot_stops_spec (n : ℕ) :
    IsSuccLimit (nativeChainRoot R n) ∧
    Min1 (R 1) (nativeChainRoot R n) ∧
    OpenWall R (nativeChainRoot R n) ∧
    Stops R (nativeChainRoot R n) ∧
    nativeChainRoot R n < coreBound := by
  have hA := nativeChainIndex_lt_A n
  have hlim : IsSuccLimit (nativeChainRoot R n) :=
    (kappaVal_isSuccLimit_iff hR hA).2 (nativeChainIndex_isSuccLimit hR n)
  have hmin : Min1 (R 1) (nativeChainRoot R n) := (kappaVal_spec hR hA).1
  have hopen : OpenWall R (nativeChainRoot R n) := (min1_iff_openWall hR _).1 hmin
  have hstops : Stops R (nativeChainRoot R n) :=
    (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  exact ⟨hlim, hmin, hopen, hstops, kappaVal_lt_coreBound hR hA⟩

/-- Strict interleaving of `nativeChainRoot R n` and `chainValue (n + 2)` for all `n : ℕ`. -/
theorem nativeChainRoot_interleaves_chainValue (n : ℕ) :
    nativeChainRoot R n < chainValue (n + 2) ∧
    chainValue (n + 2) < nativeChainRoot R (n + 1) := by
  have hA0 := nativeChainIndex_lt_A n
  have hA1 := nativeChainIndex_lt_A (n + 1)
  have hlh : lhVal (nativeChainIndex n) = chainValue (n + 2) := lhVal_nativeChainIndex n
  refine ⟨?_, ?_⟩
  · by_contra hle
    have heq : nativeChainRoot R n = chainValue (n + 2) :=
      le_antisymm (hlh ▸ kappaVal_le_lhVal hR hA0) (not_lt.1 hle)
    exact not_stops_chainValue hR n (heq ▸ (nativeChainRoot_stops_spec hR n).2.2.2.1)
  · rw [← hlh]
    exact lhVal_lt_kappaVal_of_lt hR (nativeChainIndex_strictMono (Nat.lt_succ_self n)) hA1

/-- `⨆ n, nativeChainRoot R n = coreBound`. -/
theorem iSup_nativeChainRoot_eq_coreBound : (⨆ n : ℕ, nativeChainRoot R n) = coreBound :=
  iSup_nativeChainRoots hR

/-- **Unconditional `nextEps`-interleaved `Stops` witnesses:**
for every `n : ℕ`, `nextEpsRoot R n` is a limit `Min1` / `OpenWall` / `Stops` witness strictly
below `coreBound`, sitting strictly above `chainValue (n + 2)` and at most
`nativeChainRoot R (n + 1)`. -/
theorem nextEpsRoot_stops_and_sandwich (n : ℕ) :
    IsSuccLimit (nextEpsRoot R n) ∧
    Min1 (R 1) (nextEpsRoot R n) ∧
    OpenWall R (nextEpsRoot R n) ∧
    Stops R (nextEpsRoot R n) ∧
    nextEpsRoot R n < coreBound ∧
    chainValue (n + 2) < nextEpsRoot R n ∧
    nextEpsRoot R n ≤ nativeChainRoot R (n + 1) := by
  let α := nativeChainIndex n
  let β := nextEps α
  have hβA : β < A := nextEps_lt_A hR (nativeChainIndex_lt_A n)
  have hβep : (ω : O) ^ β = β := nextEps_isEps α
  have hβlim : IsSuccLimit β :=
    hβep ▸ isSuccLimit_omega0_opow (zero_lt_one.trans (admissible_epsilon hβep).1)
  have hlim : IsSuccLimit (nextEpsRoot R n) := (kappaVal_isSuccLimit_iff hR hβA).2 hβlim
  have hmin : Min1 (R 1) (nextEpsRoot R n) := (kappaVal_spec hR hβA).1
  have hopen : OpenWall R (nextEpsRoot R n) := (min1_iff_openWall hR _).1 hmin
  have hstops : Stops R (nextEpsRoot R n) := (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hgt : chainValue (n + 2) < nextEpsRoot R n := by
    rw [← lhVal_nativeChainIndex n]
    exact lhVal_lt_kappaVal_of_lt hR (lt_nextEps α) hβA
  have hle : nextEpsRoot R n ≤ nativeChainRoot R (n + 1) := by
    have hidx := nextEps_nativeChainIndex_le_succ hR n
    rcases hidx.lt_or_eq with hlt | heq
    · exact (kappaVal_strictMono hR hlt (nativeChainIndex_lt_A (n + 1))).le
    · show kappaVal R (nextEps (nativeChainIndex n)) ≤ kappaVal R (nativeChainIndex (n + 1))
      rw [heq]
  exact ⟨hlim, hmin, hopen, hstops, kappaVal_lt_coreBound hR hβA, hgt, hle⟩

/-- **Exact `Stops R (oneInf stdΩ)` classification:**
`Stops R (oneInf stdΩ)` holds iff either `oneInf stdΩ = coreBound`, or `oneInf stdΩ = kappaVal R ξ`
for a limit index `ξ < A`. -/
theorem stops_oneInf_classification :
    Stops R (oneInf stdΩ) ↔
      oneInf stdΩ = coreBound ∨ ∃ ξ < A, IsSuccLimit ξ ∧ kappaVal R ξ = oneInf stdΩ :=
  stops_iff_coreBound_or_exists_limit_kappaVal_of_isSuccLimit hR oneInf_isSuccLimit

/-- If `Stops R (oneInf stdΩ)` holds with `oneInf stdΩ < coreBound`, then `oneInf stdΩ` is
uniquely `kappaVal R ξ` for a limit `ξ < A` with `ξ ≤ oneInf stdΩ`, and some `nativeChainRoot R n`
strictly exceeds `oneInf stdΩ`. -/
theorem stops_oneInf_lt_coreBound_structure (hs : Stops R (oneInf stdΩ))
    (hlt : oneInf stdΩ < coreBound) :
    (∃! ξ : O, ξ < A ∧ IsSuccLimit ξ ∧ kappaVal R ξ = oneInf stdΩ) ∧
    (∀ ξ < A, kappaVal R ξ = oneInf stdΩ → ξ ≤ oneInf stdΩ) ∧
    (∃ n : ℕ, oneInf stdΩ < nativeChainRoot R n) := by
  have hmin : Min1 (R 1) (oneInf stdΩ) :=
    (stops_iff_min1_of_isSuccLimit hR oneInf_isSuccLimit).1 hs
  obtain ⟨ξ, ⟨hξA, hξk⟩, huniq⟩ := exists_unique_kappaVal_eq_of_min1_lt_coreBound hR hlt hmin
  have hξlim : IsSuccLimit ξ := (kappaVal_isSuccLimit_iff hR hξA).1 (hξk.symm ▸ oneInf_isSuccLimit)
  refine ⟨⟨ξ, ⟨hξA, hξlim, hξk⟩, fun η ⟨hηA, _, hηk⟩ => huniq η ⟨hηA, hηk⟩⟩, ?_, ?_⟩
  · intro η hηA hηk
    exact hηk ▸ le_kappaVal hR hηA
  · rw [← iSup_nativeChainRoot_eq_coreBound hR] at hlt
    exact Ordinal.lt_iSup_iff.1 hlt

/-- **Exact `C = W` characterization on `nativeChainRoot` and `towerID`:**
`coreBound = oneInf stdΩ` iff `nativeChainRoot R` and `towerID` are mutually cofinal. -/
theorem coreBound_eq_oneInf_iff_nativeChainRoot :
    coreBound = oneInf stdΩ ↔
      (∀ n : ℕ, ∃ m : ℕ, towerID n < nativeChainRoot R m) ∧
      (∀ m : ℕ, nativeChainRoot R m < oneInf stdΩ) := by
  constructor
  · intro hCW
    refine ⟨fun n => ?_, fun m => ?_⟩
    · have hlt : towerID n < coreBound := hCW.symm ▸ towerID_lt_W n
      rw [← iSup_nativeChainRoot_eq_coreBound hR] at hlt
      exact Ordinal.lt_iSup_iff.1 hlt
    · exact hCW ▸ (nativeChainRoot_stops_spec hR m).2.2.2.2
  · rintro ⟨hup, hdown⟩
    apply le_antisymm
    · rw [← iSup_nativeChainRoot_eq_coreBound hR]
      exact Ordinal.iSup_le fun m => (hdown m).le
    · rw [← iSup_towerID]
      refine Ordinal.iSup_le fun n => ?_
      obtain ⟨m, hm⟩ := hup n
      exact hm.le.trans ((nativeChainRoot_stops_spec hR m).2.2.2.2.le)

end StopsTowerAndOneInf

/-! ### 4. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaSq : NONote := ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω³) = ω³ + 3`, so `(ω³, ω³ + 3]` is a pure-`R₁` component gap
and `ω³ + 4` is the next open wall. -/
theorem r1calc_endpoint_omegaCube :
    endpoint nOmegaCube.val = .oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero) := by decide

theorem r1calc_interval_omegaCube_at_wall :
    intervalCheck nOmegaCube
      ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩ = true := by decide

theorem r1calc_interval_omegaCube_past_wall :
    intervalCheck nOmegaCube
      ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 4 .zero), by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`, so `(ω^(ω²), ω^(ω²) + ω² + 2]` is a
pure-`R₁` component gap and `ω^(ω²) + ω² + 3` is the next open wall. -/
theorem r1calc_endpoint_omegaPowOmegaSq :
    endpoint nOmegaPowOmegaSq.val =
      .oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val) := by decide

theorem r1calc_interval_omegaPowOmegaSq_at_wall :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmegaSq_past_wall :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 (.oadd .zero 3 .zero)), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsChainTower

#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.exists_unique_kappaVal_eq_of_min1_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.kappaVal_isSuccLimit_iff
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.stops_iff_zero_or_coreBound_or_exists_limit_kappaVal
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.stops_iff_coreBound_or_exists_limit_kappaVal_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.not_stops_in_component_gap
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.not_stops_chainValue
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainIndex_isEps
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nextEps_nativeChainIndex_le_succ
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nextEps_le_mu_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.terminalCap_gt_firstPair_of_chain_ge_four
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.chainValue_ge_four_gt_nextEps_mul_omega_add_one
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nextEps_mul_omega_add_one_le_chainValue_ge_three
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nextEps_lt_A
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainRoot_strictMono
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainRoot_zero
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainRoot_one
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainRoot_stops_spec
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nativeChainRoot_interleaves_chainValue
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.iSup_nativeChainRoot_eq_coreBound
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.nextEpsRoot_stops_and_sandwich
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.stops_oneInf_classification
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.stops_oneInf_lt_coreBound_structure
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.coreBound_eq_oneInf_iff_nativeChainRoot
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_endpoint_omegaCube
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_interval_omegaCube_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_interval_omegaCube_past_wall
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_endpoint_omegaPowOmegaSq
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_interval_omegaPowOmegaSq_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsChainTower.r1calc_interval_omegaPowOmegaSq_past_wall
