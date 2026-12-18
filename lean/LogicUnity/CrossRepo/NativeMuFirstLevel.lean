import LogicUnity.CrossRepo.AnswerCoreFirstChainThreshold
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import LogicUnity.CrossRepo.DotWilkenHeightTerminalRank
import LogicUnity.CrossRepo.DotWilkenHeightTerminalBound
import LogicUnity.CrossRepo.DotWilkenHeightCapCriterion
import LogicUnity.CrossRepo.HeightStopsTerminalCaps

/-!
# A = C, link 5: μ at the first level and the component of the first 3-chain

`muVal R α` is the number of row-two blocks of the `≤₁`-component of `κ_α`. Write `α⁺ = nextEps α`
for the least epsilon number above `α`.

The relative rows `rel1 α`, `rel2 α` up to `α⁺·(ω+1)` are taken as a named hypothesis
`FirstLevelRelative α` (outputs of links 3 and 4 of `lanes/main/A-EQUALS-C-PLAN.md`; Dot's paper proof
`_Inbox/gemini/logic-unity/2026-12-18-0110-dot-relative-first-pair-paper.md`):

* `BelowNextRelative α` (link 3; discharged in `NativeMuFirstLevelDischarge` from `RelativeBelowEpsilon`):
  `α⁺` is the `α⁺`-th relative `≤₁`-minimal point; no relative component starting below `α⁺` reaches
  `α⁺`; no proper relative row-two pair starts below `α⁺`.
* `FirstRelativePair α` (link 4, Dot): `α⁺ ≤₁ α⁺·(ω+1)`, `α⁺·ω <₂ α⁺·(ω+1)` relative to `α`, and every
  proper relative row-two pair has its target at or above `α⁺·(ω+1)`.

Everything else below is proved from Dot's charts (`terminal_rank_window`,
`terminal_chart_bounds_relative_component`, `native_chain_first_terminal_host`, the cap envelope).

Main results.

1. `terminalCap_lt_next_of_mu_lt`: if `μ_α < α⁺` then the terminal chart of `α` stays below `α⁺`.
2. `terminal_host_of_next_le_mu`: if `α⁺ ≤ μ_α` then the terminal block of `α` holds the lift of the
   relative pair, so the component of `κ_α` holds a pure row-two chain of length 3.
3. `next_le_mu_of_terminal_host`: conversely a relative pair in the terminal chart forces `α⁺ ≤ μ_α`.
4. `nativeChainIndex_one_isLeast`: **`nativeChainIndex 1` is the least epsilon `α < A` with
   `α⁺ ≤ μ_α`.**
5. `lhVal_lt_nativeChainIndex_one`, `kappa_nativeChainIndex_one`: every component with index below
   `nativeChainIndex 1` has its wall below it, so `κ` fixes `nativeChainIndex 1`
   (`AnswerCoreChainFixed.chain_index_fixed` at `n = 0`).

The plan's heuristic (`μ_α` at least about `λ^ω`) is corrected: the threshold is `μ_α ≥ λ = ω^λ`.
-/

namespace LogicUnity.CrossRepo.NativeMuFirstLevel

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one
  rel1 rel2 rel1_refl rel2_le_rel1 tower)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)

/-! ### 0. The named hypothesis and ordinal helpers -/

/-- Carlson's relative rows at an epsilon base `α` below the next epsilon number (link 3).
`RelativeBelowEpsilon` proves all three fields (`NativeMuFirstLevelDischarge.belowNextRelative`). -/
structure BelowNextRelative (α : O) : Prop where
  index_next : relativeIndex α (nextEps α) = Ordinal.lift.{1} (nextEps α)
  short : ∀ r < nextEps α, ∀ c, rel1 α r c → c < nextEps α
  no_pair_below : ∀ x y, x < y → rel2 α x y → nextEps α ≤ x

/-- The first proper relative row-two pair at an epsilon base `α` (link 4, Dot's claim). -/
structure FirstRelativePair (α : O) : Prop where
  reach_top : rel1 α (nextEps α) (nextEps α * (ω + 1))
  pair : rel2 α (nextEps α * ω) (nextEps α * (ω + 1))
  first_pair : ∀ x y, x < y → rel2 α x y → nextEps α * (ω + 1) ≤ y

/-- Both: the relative rows at base `α` up to `α⁺·(ω+1)`. -/
structure FirstLevelRelative (α : O) : Prop extends BelowNextRelative α, FirstRelativePair α

/-- The hypothesis at every epsilon base up to `β`. It speaks only of the relative rows. -/
def FirstLevelRelUpTo (β : O) : Prop := ∀ α ≤ β, (ω : O) ^ α = α → FirstLevelRelative α

theorem eps_principal {L : O} (ep : (ω : O) ^ L = L) :
    IsPrincipal (· + ·) L ∧ IsPrincipal (· * ·) L := by
  refine ⟨ep ▸ Ordinal.isPrincipal_add_omega0_opow L, ?_⟩
  have E : (ω : O) ^ ((ω : O) ^ L) = L := (congrArg (fun x : O => ω ^ x) ep).trans ep
  exact E ▸ Ordinal.isPrincipal_mul_omega0_opow_opow L

theorem eps_limit {L : O} (ep : (ω : O) ^ L = L) (pos : 0 < L) : Order.IsSuccLimit L :=
  ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow pos

theorem nextEps_pos (α : O) : 0 < nextEps α := (bot_le : (0 : O) ≤ α).trans_lt (lt_nextEps α)

theorem opow_lt_eps {L a : O} (ep : (ω : O) ^ L = L) (h : a < L) : (ω : O) ^ a < L :=
  ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h).trans_eq ep

theorem tower_lt_eps {L a : O} (ep : (ω : O) ^ L = L) (h : a < L) : tower a < L :=
  opow_lt_eps ep (opow_lt_eps ep h)

theorem mul_absorb {α L : O} (ep : (ω : O) ^ α = α) (E : (ω : O) ^ L = L) (lt : α < L) :
    α * L = L := by
  have h : α + (ω : O) ^ L = (ω : O) ^ L := Ordinal.add_omega0_opow (by rw [E]; exact lt)
  rw [E] at h
  calc α * L = (ω : O) ^ α * (ω : O) ^ L := by rw [ep, E]
    _ = (ω : O) ^ (α + L) := (Ordinal.opow_add _ _ _).symm
    _ = L := by rw [h, E]

theorem le_opow_exp_iff {L η : O} (E : (ω : O) ^ L = L) : L ≤ (ω : O) ^ η ↔ L ≤ η := by
  conv_lhs => rw [← E]
  exact Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0

theorem opow_exp_lt_iff {L η : O} (E : (ω : O) ^ L = L) : (ω : O) ^ η < L ↔ η < L := by
  conv_lhs => rw [← E]
  exact Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0

theorem le_top {L : O} : L ≤ L * (ω + 1) :=
  Ordinal.le_mul_left L (zero_lt_one.trans_le (le_add_self : (1 : O) ≤ ω + 1))

/-- A proper relative row-two pair is a relative chain of length two. -/
theorem relativeChainTop_pair {ρ x y : O} (xy : x < y) (r : rel2 ρ x y) :
    RelativeChainTop ρ 0 y := by
  refine ⟨![x, y], ?_, ?_, rfl⟩
  · intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all [rel2_refl]

/-! ### 1. Relative ranks against `α⁺` -/

theorem lt_next_of_rank_lt {α c : O} (H : BelowNextRelative α)
    (rk : relativeIndex α (relRoot α c) < Ordinal.lift.{1} (nextEps α)) : c < nextEps α := by
  have hr : relRoot α c < nextEps α := by
    by_contra h
    push Not at h
    have m := relativeIndex_monotone α h
    rw [H.index_next] at m
    exact absurd (m.trans_lt rk) (lt_irrefl _)
  exact H.short _ hr c (relRoot_reaches α c)

theorem next_le_root_of_rank {α c : O} (H : BelowNextRelative α) (p : 0 < α)
    (rk : Ordinal.lift.{1} (nextEps α) ≤ relativeIndex α (relRoot α c)) :
    nextEps α ≤ relRoot α c := by
  by_contra h
  push Not at h
  have m := relativeIndex_strict h (relRoot_minimal (b := c) p)
  rw [H.index_next] at m
  exact absurd (rk.trans_lt m) (lt_irrefl _)

/-! ### 2. Small μ: the terminal chart stays below `α⁺` -/

/-- **If `μ_α < α⁺` then the terminal chart of `α` stays below `α⁺`.** -/
theorem terminalCap_lt_next_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α η : O} (aa : α < A) (ep : (ω : O) ^ α = α) (H : BelowNextRelative α)
    (h : (ω : O) ^ η = muVal R α) (small : η < nextEps α) :
    terminalCap R α η < nextEps α := by
  obtain ⟨γ, -, -, -, hi⟩ := terminal_rank_window hR aa ep h
  have E := nextEps_isEps α
  have lim := eps_limit E (nextEps_pos α)
  have hb : α * (η + 1) < nextEps α :=
    (eps_principal E).2 (lt_nextEps α) (lim.add_one_lt small)
  exact lt_next_of_rank_lt H (hi.trans (Ordinal.lift_lt.2 hb))

/-! ### 3. Large μ: the terminal block holds the first relative pair -/

/-- **If `α⁺ ≤ μ_α`, the terminal block of `α` holds the lift of the relative pair
`α⁺·ω <₂ α⁺·(ω+1)`.** -/
theorem terminal_host_of_next_le_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) (H : FirstLevelRelative α)
    (big : nextEps α ≤ muVal R α) :
    RelativeChainTop α 0 (nextEps α * (ω + 1)) ∧
      liftChart R α (nuVal R α (muVal R α)) (nextEps α * (ω + 1)) ≤
        lh2 R (nuVal R α (muVal R α)) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have E : (ω : O) ^ nextEps α = nextEps α := nextEps_isEps α
  have Lp := nextEps_pos α
  obtain ⟨η, -, hη⟩ := muVal_exists_opow hR aa ep
  have Lη : nextEps α ≤ η := (le_opow_exp_iff E).1 (hη ▸ big)
  obtain ⟨γ, -, ηγ, lo, -⟩ := terminal_rank_window hR aa ep hη.symm
  have lim := eps_limit E Lp
  have Lγ : nextEps α ≤ γ := by
    by_contra h
    push Not at h
    exact (lim.add_one_lt h).not_ge (Lη.trans ηγ)
  have rk : Ordinal.lift.{1} (nextEps α) ≤ relativeIndex α (relRoot α (terminalCap R α η)) :=
    (Ordinal.lift_le.2 (Lγ.trans (Ordinal.le_mul_right γ p))).trans lo
  have Ltc : nextEps α ≤ terminalCap R α η :=
    (next_le_root_of_rank H.toBelowNextRelative p rk).trans (relRoot_le (rel1_refl _ _))
  have tcdef : terminalCap R α η = lowerChart R α (nuVal R α (muVal R α)) (lhVal α) := by
    rw [terminalCap, hη]
  rw [tcdef] at Ltc
  have Ttc := terminal_chart_bounds_relative_component hR aa ep Lp Ltc H.reach_top
  let g := nextEps α * (ω + 1)
  have hT : nextEps α * (ω + 1) = α * g := by
    change nextEps α * (ω + 1) = α * (nextEps α * (ω + 1))
    rw [← mul_assoc, mul_absorb ep E (lt_nextEps α)]
  let v := nuVal R α (muVal R α)
  let k := kappaVal R α
  have liftT : liftChart R α v (nextEps α * (ω + 1)) = v + k * g := by
    rw [hT, ← add_zero (α * g), lift_mul_add p, kappaVal_zero hR, add_zero]
  have vL := (nuVal_mem_nuSet hR a1 aa ai le_rfl).1.2
  have Lft := (chart_adjunction hR aa ep vL).2 Ttc
  rw [liftT] at Lft
  have bar : v + k * g ∈ blockJBar R α (muVal R α) := by
    simp only [blockJBar, lt_irrefl, ↓reduceIte]
    exact ⟨le_self_add, Lft⟩
  have dv := (nuVal_mem_nuSet hR a1 aa ai le_rfl).2.1
  have r2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai le_rfl).2
    ⟨bar, dvd_add dv (dvd_mul_right _ _)⟩
  have cap := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai le_rfl).1 r2).1.2
  refine ⟨relativeChainTop_pair ?_ H.pair, liftT.trans_le cap⟩
  rw [mul_add_one]
  exact lt_add_of_pos_right _ Lp

theorem nativeChainIndex_one_le_of_next_le_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) (H : FirstLevelRelative α)
    (big : nextEps α ≤ muVal R α) : nativeChainIndex 1 ≤ α := by
  obtain ⟨F, cap⟩ := terminal_host_of_next_le_mu hR aa ep H big
  exact (native_chain_first_terminal_host hR 0).2 ⟨aa, ep, _, F, cap⟩

/-- **A relative pair in the terminal chart forces `α⁺ ≤ μ_α`.** -/
theorem next_le_mu_of_terminal_host {R : Rows} (hR : presents (· ≤ 2) false R)
    {α t : O} (aa : α < A) (ep : (ω : O) ^ α = α) (H : BelowNextRelative α)
    (F : RelativeChainTop α 0 t)
    (cap : liftChart R α (nuVal R α (muVal R α)) t ≤ lh2 R (nuVal R α (muVal R α))) :
    nextEps α ≤ muVal R α := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  obtain ⟨η, -, hη⟩ := muVal_exists_opow hR aa ep
  by_contra hlt
  push Not at hlt
  have E := nextEps_isEps α
  have ηs : η < nextEps α := (opow_exp_lt_iff E).1 (hη ▸ hlt)
  have tc := terminalCap_lt_next_of_mu_lt hR aa ep H hη.symm ηs
  rw [terminalCap, ← hη] at tc
  obtain ⟨f, sm, edge, last⟩ := F
  have f01 : f nativeChainFirst < f nativeChainLast := sm (by decide)
  have Lt : nextEps α ≤ t :=
    last ▸ (H.no_pair_below _ _ f01 (edge _ _ (by decide))).trans f01.le
  have vL := (nuVal_mem_nuSet hR a1 aa ai le_rfl).1.2
  have tle : t ≤ lowerChart R α (nuVal R α (muVal R α)) (lhVal α) :=
    (chart_adjunction hR aa ep vL).1 (cap.trans (nuVal_le_lh2_le_lhVal hR a1 aa ai le_rfl).2.1)
  exact (Lt.trans tle).not_gt tc

/-! ### 4. The component of the first 3-chain -/

/-- **`nativeChainIndex 1` is the least epsilon index `α < A` with `α⁺ ≤ μ_α`.** -/
theorem nativeChainIndex_one_isLeast {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : FirstLevelRelUpTo (nativeChainIndex 1)) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α} (nativeChainIndex 1) := by
  obtain ⟨⟨aa, ep, t, F, cap⟩, -⟩ := native_chain_first_terminal_host hR 0
  refine ⟨⟨aa, ep, next_le_mu_of_terminal_host hR aa ep (H _ le_rfl ep).toBelowNextRelative F cap⟩,
    ?_⟩
  rintro α ⟨aa', ep', big⟩
  by_contra h
  push Not at h
  exact (nativeChainIndex_one_le_of_next_le_mu hR aa' ep' (H _ h.le ep') big).not_gt h

/-- Below the first 3-chain component every epsilon index has `μ_β < β⁺`. -/
theorem mu_lt_next_below_chainIndex {R : Rows} (hR : presents (· ≤ 2) false R)
    {β : O} (bα : β < nativeChainIndex 1) (ep : (ω : O) ^ β = β) (H : FirstLevelRelative β) :
    muVal R β < nextEps β := by
  by_contra h
  push Not at h
  exact (nativeChainIndex_one_le_of_next_le_mu hR (bα.trans (nativeChainIndex_lt_A 1))
    ep H h).not_gt bα

/-- Below the first 3-chain component every terminal chart stays below the next epsilon. -/
theorem terminalCap_lt_next_below_chainIndex {R : Rows} (hR : presents (· ≤ 2) false R)
    {β η : O} (bα : β < nativeChainIndex 1) (ep : (ω : O) ^ β = β) (H : FirstLevelRelative β)
    (h : (ω : O) ^ η = muVal R β) : terminalCap R β η < nextEps β := by
  have μs := mu_lt_next_below_chainIndex hR bα ep H
  rw [← h] at μs
  exact terminalCap_lt_next_of_mu_lt hR (bα.trans (nativeChainIndex_lt_A 1)) ep
    H.toBelowNextRelative h ((opow_exp_lt_iff (nextEps_isEps β)).1 μs)

/-- **Every component with index below `nativeChainIndex 1` has its wall below it.** -/
theorem lhVal_lt_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : ∀ β < nativeChainIndex 1, (ω : O) ^ β = β → FirstLevelRelative β) :
    ∀ x < nativeChainIndex 1, lhVal x < nativeChainIndex 1 := by
  intro x hx
  have aE : nativeChainIndex 1 < A := nativeChainIndex_lt_A 1
  have epE : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
    (terminal_data_for_native_chain hR 0).1
  have Ep : 0 < nativeChainIndex 1 := (bot_le : (0 : O) ≤ x).trans_lt hx
  have lim := eps_limit epE Ep
  have xA := hx.trans aE
  have capβ : ∀ β ≤ x, (ω : O) ^ β = β → ∀ η, (ω : O) ^ η = muVal R β →
      terminalCap R β η < nextEps β := fun β bx ep η hη =>
    terminalCap_lt_next_below_chainIndex hR (bx.trans_lt hx) ep (H β (bx.trans_lt hx) ep) hη
  obtain ⟨M, ME, hM⟩ : ∃ M < nativeChainIndex 1, ∀ β ≤ x, (ω : O) ^ β = β →
      ∀ η, (ω : O) ^ η = muVal R β → terminalCap R β η < M := by
    by_cases hb : ∃ β ≤ x, (ω : O) ^ β = β ∧ x < nextEps β
    · obtain ⟨β₀, b0x, ep0, xb0⟩ := hb
      obtain ⟨η₀, -, hη₀⟩ := muVal_exists_opow hR (b0x.trans_lt xA) ep0
      refine ⟨max (x + 1) (terminalCap R β₀ η₀ + 1),
        max_lt (lim.add_one_lt hx) (lim.add_one_lt ?_), ?_⟩
      · exact (capβ β₀ b0x ep0 η₀ hη₀.symm).trans_le
          (nextEps_le_of_lt_eps (b0x.trans_lt hx) epE)
      · intro β bx ep η hη
        by_cases xb : x < nextEps β
        · have e : β = β₀ := by
            rcases lt_trichotomy β β₀ with h | h | h
            · exact absurd ((nextEps_le_of_lt_eps h ep0).trans b0x) (not_le.2 xb)
            · exact h
            · exact absurd ((nextEps_le_of_lt_eps h ep).trans bx) (not_le.2 xb0)
          subst e
          have e' : η = η₀ :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hη.trans hη₀)
          subst e'
          exact (lt_add_one _).trans_le (le_max_right _ _)
        · push Not at xb
          exact (((capβ β bx ep η hη).trans_le xb).trans (lt_add_one x)).trans_le
            (le_max_left _ _)
    · push Not at hb
      exact ⟨x + 1, lim.add_one_lt hx, fun β bx ep η hη =>
        ((capβ β bx ep η hη).trans_le (hb β bx ep)).trans (lt_add_one x)⟩
  have env := initial_terminal_caps_envelope hR xA hM x le_rfl
  refine env.trans (tower_lt_eps epE (lim.add_one_lt ((eps_principal epE).1
    (opow_lt_eps epE (lim.add_one_lt ME)) hx)))

/-- **`κ` fixes the index of the first 3-chain component.** -/
theorem kappa_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : ∀ β < nativeChainIndex 1, (ω : O) ^ β = β → FirstLevelRelative β) :
    kappaVal R (nativeChainIndex 1) = nativeChainIndex 1 :=
  AnswerCoreChainFixed.chain_index_fixed hR 0 (lhVal_lt_nativeChainIndex_one hR H)

end LogicUnity.CrossRepo.NativeMuFirstLevel

open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms terminalCap_lt_next_of_mu_lt
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms terminal_host_of_next_le_mu
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms next_le_mu_of_terminal_host
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nativeChainIndex_one_isLeast
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms lhVal_lt_nativeChainIndex_one
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms kappa_nativeChainIndex_one
