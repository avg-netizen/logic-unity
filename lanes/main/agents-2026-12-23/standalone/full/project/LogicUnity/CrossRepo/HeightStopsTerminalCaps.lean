-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightStopsTerminalCaps; 94 of 481 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotWilkenHeightCapCriterion
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.HeightWitnessSplit

/-! # HeightStopsTerminalCaps

10 of the 35 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightStopsTerminalCaps:
`TerminalCapClosed`, `kappaVal_eq_self_iff_terminalCapClosed`, `stops_and_walls_of_terminalCapClosed_le`,
`nextEps`, `nextEps_isEps`, `lt_nextEps`, `nextEps_le_of_lt_eps`.
-/

namespace LogicUnity.CrossRepo.HeightStopsTerminalCaps

open Classical Ordinal OriginalProblems.Patterns Wilken2021

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon tower)

open LogicUnity.CrossRepo.DotWilkenHeight

open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall stops_of_min1_of_isSuccLimit)

open LogicUnity.CrossRepo.HeightWitnessSplit (stops_of_cofinal_openWall min1_succ_of_hardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal kappaVal_spec lhVal lhVal_strictMono)

open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)

open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)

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

end TerminalCapInterface

section PastGammaZero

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

end PastGammaZero

end LogicUnity.CrossRepo.HeightStopsTerminalCaps
