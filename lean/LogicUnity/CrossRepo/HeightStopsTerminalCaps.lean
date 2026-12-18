import LogicUnity.CrossRepo.DotWilkenHeightBeyondCycles
import LogicUnity.CrossRepo.DotWilkenHeightFirstNativeHigh
import LogicUnity.CrossRepo.DotWilkenHeightGammaStops
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed
import LogicUnity.CrossRepo.HeightUniformLevels
import R1Calculator

/-!
# HEIGHT (`Stops`): Terminal-Cap Characterization of Native `κ`-Fixed Points & `Stops`
on Wilken's Tower, and Unconditional `Stops` Strictly Past `Γ₀`

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority):

1. **Exact terminal-cap closure interface (`TerminalCapClosed R L`):**
   - `lhVal_closed_iff_terminalCapClosed`: for every epsilon ordinal `L ≤ A`,
     `(∀ s < L, lhVal s < L) ↔ TerminalCapClosed R L`.
   - `kappaVal_eq_self_iff_terminalCapClosed`: for every epsilon ordinal `β < A`,
     `kappaVal R β = β ↔ TerminalCapClosed R β`.
   - `stops_and_walls_of_terminalCapClosed_le`: for every epsilon ordinal `L ≤ A`,
     `TerminalCapClosed R L` yields `RoadmapHeight.Stops R L` (explicitly witnessed by
     cofinal open walls `lhVal s + 1`), `Min1 (R 1) L`, `OpenWall R L`, and `L ≤ coreBound`.
   - `terminalCapClosed_iSup`: `TerminalCapClosed R` is closed under countable suprema.

2. **Unconditional native `κ`-fixed points, `OpenWall`, and `Stops` strictly past `Γ₀`:**
   - `terminalCapClosed_of_muVal_le_cycleLimit`: any epsilon `β ≤ A` whose earlier epsilon
     indices satisfy `muVal R α ≤ ω ^ (α * ω)` is `TerminalCapClosed R β`.
   - `native_epsilon_fixed_through_firstChartBeyondCycle`: generalizes
     `DotWilkenHeightGammaStops.native_epsilon_fixed_through_gamma0` (which stopped at `Γ₀`)
     and `DotWilkenHeightBeyondCycles.firstChartBeyondCycle_is_native_wall` (single top point)
     to **every** epsilon ordinal `β ≤ FirstChartBeyondCycle R`.
   - `firstNativeHighBase_lt_firstChartBeyondCycle`: `Γ₀ ≤ firstNativeHighBase < FirstChartBeyondCycle R`.
   - `native_stops_firstNativeHighBase`: unconditional `κ`-fixity, `Min1`, `OpenWall`, and `Stops`
     at `firstNativeHighBase` (already in the `muVal R α = α * ω > α` regime).
   - `nextEps_firstNativeHighBase_spec` & `native_stops_nextEps_firstNativeHighBase`:
     for `E₁ := nfp (ω ^ ·) (firstNativeHighBase + 1)` (the least epsilon number strictly above
     `firstNativeHighBase`), unconditionally `Γ₀ < E₁ ≤ FirstChartBeyondCycle R`,
     `lhVal firstNativeHighBase < E₁`, `OpenWall R (lhVal firstNativeHighBase + 1)`, and
     `kappaVal R E₁ = E₁ ∧ Min1 (R 1) E₁ ∧ OpenWall R E₁ ∧ Stops R E₁ ∧ E₁ ≤ coreBound`.

3. **Uniform-in-level Wilken tower `Stops` & `κ`-agreement interface:**
   - `oneInf_isEps`: `(ω : O) ^ oneInf stdΩ = oneInf stdΩ`.
   - `stops_oneInf_of_terminalCapClosed`: `oneInf stdΩ ≤ A → TerminalCapClosed R (oneInf stdΩ) →`
     `Stops R (oneInf stdΩ) ∧ Min1 (R 1) (oneInf stdΩ) ∧ OpenWall R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound`.
   - `towerID_kappa_agreement_iff_terminalCapClosed`: for every `n : ℕ` with `towerID n < A`,
     `kappaVal R (towerID n) = paperGlobalPrincipal (towerID n) ↔ TerminalCapClosed R (towerID n)`.
   - `stops_oneInf_of_uniform_tower_terminalCapClosed` &
     `stops_oneInf_of_cofinal_eps_terminalCapClosed`: uniform and cofinal terminal-cap criteria
     for `Stops R (oneInf stdΩ)` and `oneInf stdΩ ≤ coreBound`.

4. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightStopsTerminalCaps

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon tower)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed
  (wilken_kappa_fixed_each_tower_level)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit oneInf_isSuccLimit)
open LogicUnity.CrossRepo.HeightWitnessSplit (stops_of_cofinal_openWall min1_succ_of_hardWall)
open LogicUnity.CrossRepo.HeightTowerLocChains (isEps_thetaSup)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal kappaVal_spec lhVal lhVal_strictMono)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)

/-! ### 1. Exact terminal-cap closure interface (`TerminalCapClosed`) -/

section TerminalCapInterface

/-- Uniform boundedness of terminal chart caps below an ordinal `L`:
for every `s < L`, one `M < L` bounds `terminalCap R α η` across all epsilon `α ≤ s`
with `ω ^ η = muVal R α`. -/
def TerminalCapClosed (R : Rows) (L : O) : Prop :=
  ∀ s < L, ∃ M < L, ∀ α ≤ s, (ω : O) ^ α = α → ∀ η, (ω : O) ^ η = muVal R α →
    terminalCap R α η < M

/-- Helper: every epsilon ordinal `L` (`ω ^ L = L`) satisfies `1 < L`, `IsSuccLimit L`,
`IsPrincipal (· + ·) L`, `IsPrincipal (· * ·) L`, `ω < L`, and `∀ x < L, ω ^ x < L`. -/
private theorem eps_props {L : O} (ep : (ω : O) ^ L = L) :
    (1 : O) < L ∧ Order.IsSuccLimit L ∧ IsPrincipal (· + ·) L ∧
      IsPrincipal (· * ·) L ∧ (ω : O) < L ∧ ∀ x < L, (ω : O) ^ x < L := by
  have h1 : (1 : O) < L := (admissible_epsilon ep).1
  have hpos : (0 : O) < L := zero_lt_one.trans h1
  have hlim : Order.IsSuccLimit L := ep ▸ isSuccLimit_omega0_opow hpos
  have hadd : IsPrincipal (· + ·) L := ep ▸ Ordinal.isPrincipal_add_omega0_opow L
  have hmul : IsPrincipal (· * ·) L := by
    have U : (ω : O) ^ ((ω : O) ^ L) = L := by rw [ep, ep]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow L
  have hop : ∀ x < L, (ω : O) ^ x < L := fun x hx =>
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hx).trans_eq ep
  have hω : (ω : O) < L := by
    simpa only [Ordinal.opow_one] using hop 1 h1
  exact ⟨h1, hlim, hadd, hmul, hω, hop⟩

/-- If `L ≤ A` is an epsilon ordinal and `TerminalCapClosed R L`, then `lhVal` maps
every `s < L` strictly below `L`. -/
theorem lhVal_lt_of_terminalCapClosed {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hL : L ≤ A) (ep : (ω : O) ^ L = L) (hcap : TerminalCapClosed R L) :
    ∀ s < L, lhVal s < L := by
  obtain ⟨h1, _, hadd, _, _, hop⟩ := eps_props ep
  intro s hs
  obtain ⟨M, hML, hM⟩ := hcap s hs
  have hEnv := initial_terminal_caps_envelope hR (hs.trans_le hL) hM s le_rfl
  exact hEnv.trans (hop _ (hop _ (hadd (hadd (hop _ (hadd hML h1)) hs) h1)))

/-- **Exact equivalence for `lhVal`-closure below any epsilon ordinal `L ≤ A`:**
`L` is closed under `lhVal` iff `TerminalCapClosed R L`. -/
theorem lhVal_closed_iff_terminalCapClosed {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hL : L ≤ A) (ep : (ω : O) ^ L = L) :
    (∀ s < L, lhVal s < L) ↔ TerminalCapClosed R L := by
  refine ⟨?_, lhVal_lt_of_terminalCapClosed hR hL ep⟩
  obtain ⟨h1, _, hadd, _, _, _⟩ := eps_props ep
  intro hclosed s hs
  refine ⟨lhVal s + 1, hadd (hclosed s hs) h1, ?_⟩
  intro α hαs hαep η hη
  have hαA : α < A := (hαs.trans_lt hs).trans_le hL
  have hle : lhVal α ≤ lhVal s := by
    rcases hαs.lt_or_eq with hlt | rfl
    · exact (lhVal_strictMono hlt (hs.trans_le hL)).le
    · exact le_rfl
  exact ((terminalCap_le_wall hR hαA hαep hη).trans hle).trans_lt (lt_add_one _)

/-- **Exact characterization of native `κ`-fixed points below `A`:**
for every epsilon ordinal `β < A`, `kappaVal R β = β ↔ TerminalCapClosed R β`. -/
theorem kappaVal_eq_self_iff_terminalCapClosed {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ : β < A) (ep : (ω : O) ^ β = β) :
    kappaVal R β = β ↔ TerminalCapClosed R β := by
  obtain ⟨_, hlim, _, _, _, _⟩ := eps_props ep
  exact (RnAnswerCoreReduction.kappaVal_eq_self_iff hR hlim hβ).trans
    (lhVal_closed_iff_terminalCapClosed hR hβ.le ep)

/-- **Uniform `Stops` / `OpenWall` / `Min1` criterion at any epsilon ordinal `L ≤ A`:**
if `TerminalCapClosed R L`, then `lhVal s + 1` provides cofinal native open walls below `L`,
giving `Stops R L`, `Min1 (R 1) L`, `OpenWall R L`, and `L ≤ coreBound`. -/
theorem stops_and_walls_of_terminalCapClosed_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {L : O} (hL : L ≤ A) (ep : (ω : O) ^ L = L) (hcap : TerminalCapClosed R L) :
    Stops R L ∧ Min1 (R 1) L ∧ OpenWall R L ∧ L ≤ coreBound := by
  obtain ⟨h1, hlim, hadd, _, _, _⟩ := eps_props ep
  have hclosed := lhVal_lt_of_terminalCapClosed hR hL ep hcap
  have hStops : Stops R L := by
    apply stops_of_cofinal_openWall
    intro s hs
    have hsA : s < A := hs.trans_le hL
    have hhw := RnKappaIndex.canonical_hardWall hR ⟨lhVal s, RnKappaRecursion.lhVal_mem hsA⟩
    have hopen : OpenWall R (lhVal s + 1) :=
      (min1_iff_openWall hR _).1 (min1_succ_of_hardWall hhw)
    have hslt : s < lhVal s + 1 :=
      ((RnKappaRecursion.le_kappaVal hR hsA).trans
        (RnKappaRecursion.kappaVal_le_lhVal hR hsA)).trans_lt (lt_add_one _)
    exact ⟨lhVal s + 1, hslt, hadd (hclosed s hs) h1, hopen⟩
  have hMin : Min1 (R 1) L := (HeightCoreThetaDichotomy.stops_iff_min1_of_isSuccLimit hR hlim).1 hStops
  have hOpen : OpenWall R L := (min1_iff_openWall hR L).1 hMin
  exact ⟨hStops, hMin, hOpen, stops_upper hR L hStops⟩

/-- `TerminalCapClosed R` is preserved under countable suprema. -/
theorem terminalCapClosed_iSup {R : Rows} {f : ℕ → O}
    (hf : ∀ n : ℕ, TerminalCapClosed R (f n)) :
    TerminalCapClosed R (⨆ n : ℕ, f n) := by
  intro s hs
  obtain ⟨n, hsn⟩ := Ordinal.lt_iSup_iff.1 hs
  obtain ⟨M, hMn, hM⟩ := hf n s hsn
  exact ⟨M, hMn.trans_le (Ordinal.le_iSup f n), hM⟩

end TerminalCapInterface

/-! ### 2. Unconditional native `κ`-fixed points, `OpenWall`, and `Stops` strictly past `Γ₀` -/

section PastGammaZero

/-- Any epsilon ordinal `β ≤ A` whose earlier epsilon indices satisfy `muVal R α ≤ ω ^ (α * ω)`
is `TerminalCapClosed R β`. -/
theorem terminalCapClosed_of_muVal_le_cycleLimit {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (hβ : β ≤ A) (ep : (ω : O) ^ β = β)
    (hmu : ∀ α < β, (ω : O) ^ α = α → muVal R α ≤ (ω : O) ^ (α * ω)) :
    TerminalCapClosed R β := by
  obtain ⟨_, _, hadd, hmul, hω, _⟩ := eps_props ep
  have h2 : (2 : O) < β := (Ordinal.natCast_lt_omega0 2).trans hω
  intro s hs
  let M : O := s * (s * ω + 2)
  have hMβ : M < β := hmul hs (hadd (hmul hs hω) h2)
  refine ⟨M, hMβ, ?_⟩
  intro α hαs hαep η hη
  have hαβ : α < β := hαs.trans_lt hs
  have hαA : α < A := hαβ.trans_le hβ
  have hbound : muVal R α ≤ (ω : O) ^ (α * ω) := hmu α hαβ hαep
  have hQ : η ≤ α * ω :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_iff_le.mp (hη.trans_le hbound)
  have hC : terminalCap R α η < α * (α * ω + 2) := by
    rcases hQ.lt_or_eq with hlt | heq
    · exact (terminalCap_first_cycles hR hαA hαep hlt hη).trans_le
        (mul_le_mul_right (add_le_add_left hlt.le 2) α)
    · exact heq.symm ▸ (terminalCap_cycle_limit_exact_bounds hR hαA hαep (heq ▸ hη)).2
  exact hC.trans_le (mul_le_mul' hαs (add_le_add_left (mul_le_mul_left hαs ω) 2))

/-- **Unconditional native `κ`-fixity, `Min1`, `OpenWall`, and `Stops` for EVERY epsilon
ordinal `β ≤ FirstChartBeyondCycle R`** (strictly generalizing `native_epsilon_fixed_through_gamma0`
and `firstChartBeyondCycle_is_native_wall`). -/
theorem native_epsilon_fixed_through_firstChartBeyondCycle {R : Rows}
    (hR : presents (· ≤ 2) false R) {β : O}
    (hβ : β ≤ FirstChartBeyondCycle R) (ep : (ω : O) ^ β = β) :
    TerminalCapClosed R β ∧ kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧
      Stops R β ∧ β ≤ coreBound := by
  have hP := firstChartBeyondCycle_spec hR
  have hβA : β < A := hβ.trans_lt hP.1.1
  have hcap : TerminalCapClosed R β := by
    apply terminalCapClosed_of_muVal_le_cycleLimit hR hβA.le ep
    intro α hαβ hαep
    exact le_of_not_gt fun hgt =>
      (hαβ.trans_le hβ).not_ge (hP.2 ⟨hαβ.trans hβA, hαep, hgt⟩)
  have hkap : kappaVal R β = β := (kappaVal_eq_self_iff_terminalCapClosed hR hβA ep).2 hcap
  obtain ⟨hStops, hMin, hOpen, hle⟩ := stops_and_walls_of_terminalCapClosed_le hR hβA.le ep hcap
  exact ⟨hcap, hkap, hMin, hOpen, hStops, hle⟩

/-- `Γ₀ ≤ firstNativeHighBase < FirstChartBeyondCycle R` unconditionally. -/
theorem gamma0_le_firstNativeHighBase_lt_firstChartBeyondCycle {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (Γ₀ : O) ≤ firstNativeHighBase ∧ firstNativeHighBase < FirstChartBeyondCycle R := by
  obtain ⟨hMin, hmu, _⟩ := firstNativeHigh_exact hR
  have hαA : firstNativeHighBase < A := hMin.1.1
  have hαep : (ω : O) ^ firstNativeHighBase = firstNativeHighBase := hMin.1.2.1
  have hαgt : firstNativeHighBase < muVal R firstNativeHighBase := hMin.1.2.2
  have hΓ : (Γ₀ : O) ≤ firstNativeHighBase := by
    by_contra! hlt
    exact hαgt.not_ge (no_self_exceeding_below_gamma0 hR firstNativeHighBase hlt hαep)
  have hlt : firstNativeHighBase < FirstChartBeyondCycle R := by
    have hP := firstChartBeyondCycle_spec hR
    have hle : firstNativeHighBase ≤ FirstChartBeyondCycle R := by
      have h1 : (1 : O) < FirstChartBeyondCycle R := (admissible_epsilon hP.1.2.1).1
      have hω : (ω : O) < FirstChartBeyondCycle R := (eps_props hP.1.2.1).2.2.2.2.1
      have hlt_pow : FirstChartBeyondCycle R < (ω : O) ^ (FirstChartBeyondCycle R * ω) := by
        conv_lhs => rw [← hP.1.2.1]
        apply (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
        conv_lhs => rw [← mul_one (FirstChartBeyondCycle R)]
        exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans h1)).2 Ordinal.one_lt_omega0
      exact hMin.2 ⟨hP.1.1, hP.1.2.1, hlt_pow.trans hP.1.2.2⟩
    refine hle.lt_of_ne ?_
    intro heq
    have hgt := hP.1.2.2
    rw [← heq, hmu] at hgt
    have h1 : (1 : O) < firstNativeHighBase := (admissible_epsilon hαep).1
    have hle_pow : firstNativeHighBase * ω ≤ (ω : O) ^ (firstNativeHighBase * ω) :=
      Ordinal.right_le_opow _ Ordinal.one_lt_omega0
    exact hgt.not_ge hle_pow
  exact ⟨hΓ, hlt⟩

/-- **Unconditional native `Stops` at `firstNativeHighBase`** (already strictly beyond the
`muVal ≤ α` regime of `Γ₀`, since `muVal R firstNativeHighBase = firstNativeHighBase * ω > firstNativeHighBase`). -/
theorem native_stops_firstNativeHighBase {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₀ := firstNativeHighBase
    kappaVal R α₀ = α₀ ∧ Min1 (R 1) α₀ ∧ OpenWall R α₀ ∧ Stops R α₀ ∧ α₀ ≤ coreBound := by
  obtain ⟨hMin, _, _⟩ := firstNativeHigh_exact hR
  have hle := (gamma0_le_firstNativeHighBase_lt_firstChartBeyondCycle hR).2.le
  obtain ⟨_, hkap, hmin, hopen, hstops, hcb⟩ :=
    native_epsilon_fixed_through_firstChartBeyondCycle hR hle hMin.1.2.1
  exact ⟨hkap, hmin, hopen, hstops, hcb⟩

/-- The least epsilon number strictly above an ordinal `α`: `nextEps α := nfp (ω ^ ·) (α + 1)`. -/
noncomputable def nextEps (α : O) : O :=
  Ordinal.nfp (fun x : O => (ω : O) ^ x) (α + 1)

theorem nextEps_isEps (α : O) : (ω : O) ^ nextEps α = nextEps α :=
  Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) (α + 1)

theorem lt_nextEps (α : O) : α < nextEps α :=
  (lt_add_one α).trans_le (Ordinal.le_nfp (fun x : O => (ω : O) ^ x) (α + 1))

theorem nextEps_le_of_lt_eps {α β : O} (hαβ : α < β) (hβep : (ω : O) ^ β = β) :
    nextEps α ≤ β := by
  have hmono : Monotone (fun x : O => (ω : O) ^ x) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
  refine Ordinal.iSup_le fun l => ?_
  induction l with
  | nil => exact Order.add_one_le_of_lt hαβ
  | cons _ _ ih => exact (hmono ih).trans_eq hβep

/-- **Unconditional native `Stops` and `OpenWall` witnesses STRICTLY past `Γ₀` and strictly
past `firstNativeHighBase`:**
for `E₁ := nextEps firstNativeHighBase`, unconditionally:
- `Γ₀ < E₁` and `firstNativeHighBase < E₁ ≤ FirstChartBeyondCycle R`,
- `lhVal firstNativeHighBase < E₁` and `OpenWall R (lhVal firstNativeHighBase + 1)` with
  `firstNativeHighBase < lhVal firstNativeHighBase + 1 < E₁`,
- `kappaVal R E₁ = E₁`, `Min1 (R 1) E₁`, `OpenWall R E₁`, `Stops R E₁`, and `E₁ ≤ coreBound`. -/
theorem native_stops_nextEps_firstNativeHighBase {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₀ := firstNativeHighBase
    let E₁ := nextEps α₀
    (Γ₀ : O) < E₁ ∧ α₀ < E₁ ∧ E₁ ≤ FirstChartBeyondCycle R ∧
      lhVal α₀ < E₁ ∧ OpenWall R (lhVal α₀ + 1) ∧
      kappaVal R E₁ = E₁ ∧ Min1 (R 1) E₁ ∧ OpenWall R E₁ ∧ Stops R E₁ ∧ E₁ ≤ coreBound := by
  let α₀ := firstNativeHighBase
  let E₁ := nextEps α₀
  obtain ⟨hΓ, hlt⟩ := gamma0_le_firstNativeHighBase_lt_firstChartBeyondCycle hR
  have hP := firstChartBeyondCycle_spec hR
  have hαlt : α₀ < E₁ := lt_nextEps α₀
  have hΓlt : (Γ₀ : O) < E₁ := hΓ.trans_lt hαlt
  have hE1le : E₁ ≤ FirstChartBeyondCycle R := nextEps_le_of_lt_eps hlt hP.1.2.1
  have hE1ep : (ω : O) ^ E₁ = E₁ := nextEps_isEps α₀
  obtain ⟨hcap, hkap, hmin, hopen, hstops, hcb⟩ :=
    native_epsilon_fixed_through_firstChartBeyondCycle hR hE1le hE1ep
  have hE1A : E₁ < A := hE1le.trans_lt hP.1.1
  have hlh : lhVal α₀ < E₁ := lhVal_lt_of_terminalCapClosed hR hE1A.le hE1ep hcap α₀ hαlt
  have hhw := RnKappaIndex.canonical_hardWall hR ⟨lhVal α₀, RnKappaRecursion.lhVal_mem (hαlt.trans hE1A)⟩
  have hwall : OpenWall R (lhVal α₀ + 1) := (min1_iff_openWall hR _).1 (min1_succ_of_hardWall hhw)
  exact ⟨hΓlt, hαlt, hE1le, hlh, hwall, hkap, hmin, hopen, hstops, hcb⟩

end PastGammaZero

/-! ### 3. Uniform-in-level Wilken tower `Stops` & `κ`-agreement interface -/

section WilkenTowerStops

/-- `oneInf stdΩ` is an epsilon ordinal (`ω ^ oneInf stdΩ = oneInf stdΩ`). -/
theorem oneInf_isEps : (ω : O) ^ oneInf stdΩ = oneInf stdΩ := by
  apply le_antisymm
  · rw [show oneInf stdΩ = ⨆ n : ℕ, thetaSup stdΩ (n + 1) 0 from rfl]
    have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    have hle : ∀ n : ℕ, (ω : O) ^ thetaSup stdΩ (n + 1) 0 ≤ ⨆ k : ℕ, thetaSup stdΩ (k + 1) 0 := by
      intro n
      rw [isEps_thetaSup n]
      exact Ordinal.le_iSup (fun k : ℕ => thetaSup stdΩ (k + 1) 0) n
    -- Use limit characterization: for any x < ⨆ n, thetaSup stdΩ (n + 1) 0, ω^x < ⨆ n, ...
    have hlim : Order.IsSuccLimit (⨆ n : ℕ, thetaSup stdΩ (n + 1) 0) := oneInf_isSuccLimit
    rw [hnorm.apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun x => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 x.2
    exact (hnorm.monotone hn.le).trans (hle n)
  · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0

/-- **Direct terminal-cap criterion for `Stops R (oneInf stdΩ)` and `W ≤ C`:**
if `oneInf stdΩ ≤ A` and `TerminalCapClosed R (oneInf stdΩ)`, then `Stops R (oneInf stdΩ)`,
`Min1 (R 1) (oneInf stdΩ)`, `OpenWall R (oneInf stdΩ)`, and `oneInf stdΩ ≤ coreBound`. -/
theorem stops_oneInf_of_terminalCapClosed {R : Rows} (hR : presents (· ≤ 2) false R)
    (hWA : oneInf stdΩ ≤ A) (hcap : TerminalCapClosed R (oneInf stdΩ)) :
    Stops R (oneInf stdΩ) ∧ Min1 (R 1) (oneInf stdΩ) ∧
      OpenWall R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound :=
  stops_and_walls_of_terminalCapClosed_le hR hWA oneInf_isEps hcap

/-- **Exact level-by-level `κ`-agreement criterion on Wilken's tower:**
for every finite Wilken level `n : ℕ` with `towerID n < A`, native `kappaVal R (towerID n)`
agrees with Wilken's arithmetical `paperGlobalPrincipal (towerID n)` iff
`TerminalCapClosed R (towerID n)`. -/
theorem towerID_kappa_agreement_iff_terminalCapClosed {R : Rows}
    (hR : presents (· ≤ 2) false R) {n : ℕ} (hA : towerID n < A) :
    kappaVal R (towerID n) = paperGlobalPrincipal (towerID n) ↔
      TerminalCapClosed R (towerID n) := by
  have heq : towerID n = thetaSup stdΩ (n + 1) 0 := towerID_eq_thetaSup n
  have hW : paperGlobalPrincipal (towerID n) = towerID n := by
    rw [heq]
    exact wilken_kappa_fixed_each_tower_level n
  rw [hW]
  exact kappaVal_eq_self_iff_terminalCapClosed hR hA (heq ▸ isEps_thetaSup n)

/-- **Uniform-in-level terminal-cap criterion on Wilken's tower:**
if `oneInf stdΩ ≤ A` and every finite level `towerID n` is `TerminalCapClosed R (towerID n)`,
then every level satisfies native `κ`-fixity, Wilken `κ`-agreement, `Min1`, `OpenWall`, and
`Stops`, and the limit `oneInf stdΩ` satisfies `TerminalCapClosed`, `Stops`, and `W ≤ C`. -/
theorem stops_oneInf_of_uniform_tower_terminalCapClosed {R : Rows}
    (hR : presents (· ≤ 2) false R) (hWA : oneInf stdΩ ≤ A)
    (hlevels : ∀ n : ℕ, TerminalCapClosed R (towerID n)) :
    TerminalCapClosed R (oneInf stdΩ) ∧
      (∀ n : ℕ, kappaVal R (towerID n) = towerID n ∧
        kappaVal R (towerID n) = paperGlobalPrincipal (towerID n) ∧
        Min1 (R 1) (towerID n) ∧ OpenWall R (towerID n) ∧ Stops R (towerID n)) ∧
      Stops R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound := by
  have hcapW : TerminalCapClosed R (oneInf stdΩ) := by
    rw [← iSup_towerID]
    exact terminalCapClosed_iSup hlevels
  obtain ⟨hStopsW, _, _, hWC⟩ := stops_oneInf_of_terminalCapClosed hR hWA hcapW
  refine ⟨hcapW, fun n => ?_, hStopsW, hWC⟩
  have hnA : towerID n < A := (towerID_lt_W n).trans_le hWA
  have hnep : (ω : O) ^ towerID n = towerID n := (towerID_eq_thetaSup n) ▸ isEps_thetaSup n
  have hkap : kappaVal R (towerID n) = towerID n :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hnA hnep).2 (hlevels n)
  have hagree : kappaVal R (towerID n) = paperGlobalPrincipal (towerID n) :=
    (towerID_kappa_agreement_iff_terminalCapClosed hR hnA).2 (hlevels n)
  obtain ⟨hStops, hMin, hOpen, _⟩ :=
    stops_and_walls_of_terminalCapClosed_le hR hnA.le hnep (hlevels n)
  exact ⟨hkap, hagree, hMin, hOpen, hStops⟩

/-- **Cofinal terminal-cap criterion for `Stops R (oneInf stdΩ)`:**
even without proving `TerminalCapClosed R (towerID n)` at the exact levels `towerID n`,
having one `TerminalCapClosed R β` ordinal strictly between each `towerID n` and `oneInf stdΩ`
(together with `oneInf stdΩ ≤ A`) already implies `TerminalCapClosed R (oneInf stdΩ)`,
`Stops R (oneInf stdΩ)`, and `oneInf stdΩ ≤ coreBound`. -/
theorem stops_oneInf_of_cofinal_terminalCapClosed {R : Rows}
    (hR : presents (· ≤ 2) false R) (hWA : oneInf stdΩ ≤ A)
    (hcof : ∀ n : ℕ, ∃ β, towerID n < β ∧ β < oneInf stdΩ ∧ TerminalCapClosed R β) :
    TerminalCapClosed R (oneInf stdΩ) ∧ Stops R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound := by
  have hcapW : TerminalCapClosed R (oneInf stdΩ) := by
    intro s hs
    rw [← iSup_towerID] at hs
    obtain ⟨n, hsn⟩ := Ordinal.lt_iSup_iff.1 hs
    obtain ⟨β, hnβ, hβW, hβcap⟩ := hcof n
    obtain ⟨M, hMβ, hM⟩ := hβcap s (hsn.trans hnβ)
    exact ⟨M, hMβ.trans hβW, hM⟩
  obtain ⟨hStopsW, _, _, hWC⟩ := stops_oneInf_of_terminalCapClosed hR hWA hcapW
  exact ⟨hcapW, hStopsW, hWC⟩

end WilkenTowerStops

/-! ### 4. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaSqPlusOmega : NONote := ⟨.oadd nTwo.val 1 nOmega.val, by decide⟩
private def nOmegaPowOmegaSqPlusOmega : NONote := ⟨.oadd nOmegaSqPlusOmega.val 1 .zero, by decide⟩

private def nOmegaMul2Plus1 : NONote := ⟨.oadd nOne.val 2 nOne.val, by decide⟩
private def nOmegaPowOmegaMul2Plus1 : NONote := ⟨.oadd nOmegaMul2Plus1.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω^(ω² + ω)) = ω^(ω² + ω) + ω² + ω + 1`. -/
theorem r1calc_endpoint_pow_omegaSq_plus_omega :
    endpoint nOmegaPowOmegaSqPlusOmega.val =
      .oadd nOmegaSqPlusOmega.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val)) := by decide

theorem r1calc_interval_pow_omegaSq_plus_omega :
    intervalCheck nOmegaPowOmegaSqPlusOmega
      ⟨.oadd nOmegaSqPlusOmega.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val)), by decide⟩ =
        true := by decide

theorem r1calc_interval_pow_omegaSq_plus_omega_past_wall :
    intervalCheck nOmegaPowOmegaSqPlusOmega
      ⟨.oadd nOmegaSqPlusOmega.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val)),
        by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^(ω·2 + 1)) = ω^(ω·2 + 1) + ω·2 + 2`. -/
theorem r1calc_endpoint_pow_omegaMul2_plus_one :
    endpoint nOmegaPowOmegaMul2Plus1.val =
      .oadd nOmegaMul2Plus1.val 1 (.oadd nOne.val 2 nTwo.val) := by decide

theorem r1calc_interval_pow_omegaMul2_plus_one :
    intervalCheck nOmegaPowOmegaMul2Plus1
      ⟨.oadd nOmegaMul2Plus1.val 1 (.oadd nOne.val 2 nTwo.val), by decide⟩ = true := by decide

theorem r1calc_interval_pow_omegaMul2_plus_one_past_wall :
    intervalCheck nOmegaPowOmegaMul2Plus1
      ⟨.oadd nOmegaMul2Plus1.val 1 (.oadd nOne.val 2 (.oadd .zero 3 .zero)), by decide⟩ =
        false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsTerminalCaps

#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.lhVal_lt_of_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.lhVal_closed_iff_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.kappaVal_eq_self_iff_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.stops_and_walls_of_terminalCapClosed_le
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.terminalCapClosed_iSup
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.terminalCapClosed_of_muVal_le_cycleLimit
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.native_epsilon_fixed_through_firstChartBeyondCycle
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.gamma0_le_firstNativeHighBase_lt_firstChartBeyondCycle
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.native_stops_firstNativeHighBase
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.nextEps_isEps
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.lt_nextEps
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.nextEps_le_of_lt_eps
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.native_stops_nextEps_firstNativeHighBase
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.oneInf_isEps
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.stops_oneInf_of_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.towerID_kappa_agreement_iff_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.stops_oneInf_of_uniform_tower_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.stops_oneInf_of_cofinal_terminalCapClosed
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_endpoint_pow_omegaSq_plus_omega
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_interval_pow_omegaSq_plus_omega
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_interval_pow_omegaSq_plus_omega_past_wall
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_endpoint_pow_omegaMul2_plus_one
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_interval_pow_omegaMul2_plus_one
#print axioms LogicUnity.CrossRepo.HeightStopsTerminalCaps.r1calc_interval_pow_omegaMul2_plus_one_past_wall
