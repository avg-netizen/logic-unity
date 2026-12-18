import LogicUnity.CrossRepo.RelativeEdgeStops
import LogicUnity.CrossRepo.RelativeMuFirstLevel

/-! `μ ≤ ω` at an exceptional index whose smaller exceptional indices are bounded below it.

Let `i` be an epsilon number above the additively indecomposable base `ρ`, with bounded
exceptional reaches up to `i`, and let some `j < i` be at least every exceptional index below `i`
(this holds when `i` is the next epsilon number after some ordinal).  Then the relative component
of `K = κ_i` has at most `ω` row-two blocks before its last one:

* `mu_le_omega`: `relMuVal ρ K L ≤ ω`.  If `ω < μ`, the widths of the blocks at `1` and at `ω`
  differ (`RelativeMuFirstLevel.relNuWidth_strict_power_nonterminal`), so `ν_ω` has a proper
  row-two edge, hence the edge `ν_ω ≤₂ ν_ω + K`; by `RelativeEdgeStops.wall_of_edge` the wall is
  `ν_ω + K`, which is below `ν_(ω+1)`.
* `wall_lt_nextEps`: if also `K` is below the next epsilon number after `i`, so is the wall. -/

namespace LogicUnity.CrossRepo.RelativeEdgeStops

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel1_between)
open RnKappaIndex (Min1 IsLh BoundedReach)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton (RelBlockLaws RelNuSet relMuVal relNuVal relBlockJ nuVal_mem_nuSet
  relNuVal_succ_eq_lh2_add_kappa rel2_nuVal_iff_mem_blockJ_dvd nuVal_le_lh2_le_L)
open RelativeRowTwoLaws (relLh2)
open RelativeWallWitness (BoundedExceptions)
open RelativeChartHypBounded (exceptional_smallIntervals exceptional_of_later_epsilon)
open RelativeMuFirstLevel (relNuWidth relNuWidth_endpoint relNuWidth_strict_power_nonterminal
  bundle_of_bounded_smallIntervals relLh_lt_next_of_mu_lt)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps lt_nextEps)

/-- **`μ ≤ ω`** at an epsilon index above `ρ` whose smaller exceptional indices are all `≤ j`
for some `j` below it. -/
theorem mu_le_omega {ρ i j : O} (hρ : AddIndec ρ) (ρi : ρ < i) (ep : (ω : O) ^ i = i)
    (hb : BoundedExceptions ρ i) (ji : j < i)
    (top : ∀ η < i, ρ * (ω : O) ^ η = η → η ≤ j) :
    relMuVal ρ (relKappa ρ i) (relLh ρ (relKappa ρ i)) ≤ ω := by
  have p := hρ.pos
  have fix := exceptional_of_later_epsilon hρ ρi ep
  have hb' : ∀ η < i, BoundedExceptions ρ η := fun η h n hn => hb n (hn.trans h.le)
  have T := exceptional_smallIntervals hρ fix hb'
  obtain ⟨C, W, B, lim, -⟩ := bundle_of_bounded_smallIntervals hρ ρi ep hb T
  by_contra gt
  have lt : ω < relMuVal ρ (relKappa ρ i) (relLh ρ (relKappa ρ i)) := not_le.1 gt
  have one_lt : (1 : O) < relMuVal ρ (relKappa ρ i) (relLh ρ (relKappa ρ i)) :=
    Ordinal.one_lt_omega0.trans lt
  have hw := relNuWidth_strict_power_nonterminal (η₁ := 0) (η₂ := 1) C W B lim zero_lt_one
    (by rw [opow_one]; exact lt)
  rw [opow_zero, opow_one] at hw
  set K := relKappa ρ i with hK
  set L := relLh ρ K with hL
  have K0 : 0 < K := B.pos
  -- the block at `1` is at least one cell wide
  have e1 := relNuWidth_endpoint p B one_lt
  have s1 := relNuVal_succ_eq_lh2_add_kappa p B one_lt
  have Kle : K ≤ relNuWidth ρ K L 1 := by
    refine (add_le_add_iff_left (relNuVal ρ K L 1)).1 ?_
    rw [e1, s1]
    exact add_le_add (nuVal_le_lh2_le_L p B one_lt.le).1 le_rfl
  -- so the block at `ω` is more than one cell wide
  have eω := relNuWidth_endpoint p B lt
  have sω := relNuVal_succ_eq_lh2_add_kappa p B lt
  obtain ⟨νle, lhL, lhdvd⟩ := nuVal_le_lh2_le_L p B lt.le
  have νmem := nuVal_mem_nuSet p B lt.le
  have big : relNuVal ρ K L ω + K < relLh2 ρ (relNuVal ρ K L ω) + K := by
    rw [← sω, ← eω]
    exact (add_lt_add_iff_left _).2 (Kle.trans_lt hw)
  have νlt : relNuVal ρ K L ω < relLh2 ρ (relNuVal ρ K L ω) := by
    refine lt_of_le_of_ne νle fun e => ?_
    rw [← e] at big
    exact lt_irrefl _ big
  have step : relNuVal ρ K L ω + K ≤ relLh2 ρ (relNuVal ρ K L ω) := by
    obtain ⟨a, ha⟩ := νmem.2.1
    obtain ⟨b, hb2⟩ := lhdvd
    rw [hb2, ha] at νlt ⊢
    have ab : a < b := ((Ordinal.isNormal_mul_right K0).strictMono.lt_iff_lt).1 νlt
    calc K * a + K = K * (a + 1) := by rw [mul_add, mul_one]
      _ ≤ K * b := (Ordinal.isNormal_mul_right K0).strictMono.monotone (Order.add_one_le_of_lt ab)
  have edge : rel2 ρ (relNuVal ρ K L ω) (relNuVal ρ K L ω + K) :=
    (rel2_nuVal_iff_mem_blockJ_dvd p B lt.le).2
      ⟨⟨le_self_add, step⟩, dvd_add νmem.2.1 (dvd_refl K)⟩
  have reach : rel1 ρ K (relNuVal ρ K L ω + K) :=
    rel1_between (νmem.1.1.trans le_self_add) (step.trans lhL) B.lh.1
  have wall := wall_of_edge hρ fix hb' ji top νmem.2.1 νmem.1.1 reach edge
  have next := (nuVal_mem_nuSet p B (Order.add_one_le_of_lt lt)).1.2
  rw [sω] at next
  have : relLh2 ρ (relNuVal ρ K L ω) + K ≤ relNuVal ρ K L ω + K := by
    rw [← wall]
    exact next
  exact (big.trans_le this).false

/-- **The wall stays below the next epsilon number** at such an index, when the minimum does. -/
theorem wall_lt_nextEps {ρ i j : O} (hρ : AddIndec ρ) (ρi : ρ < i) (ep : (ω : O) ^ i = i)
    (hb : BoundedExceptions ρ i) (ji : j < i)
    (top : ∀ η < i, ρ * (ω : O) ^ η = η → η ≤ j)
    (hκ : relKappa ρ i < nextEps i) :
    relLh ρ (relKappa ρ i) < nextEps i := by
  have fix := exceptional_of_later_epsilon hρ ρi ep
  have hb' : ∀ η < i, BoundedExceptions ρ η := fun η h n hn => hb n (hn.trans h.le)
  have T := exceptional_smallIntervals hρ fix hb'
  obtain ⟨C, W, B, lim, dbl⟩ := bundle_of_bounded_smallIntervals hρ ρi ep hb T
  have ipos : 0 < i := hρ.pos.trans ρi
  have ωi : (ω : O) ≤ i := by
    have := Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.one_le_iff_pos.2 ipos)
    rwa [opow_one, ep] at this
  exact relLh_lt_next_of_mu_lt C W B ep lim dbl hκ
    ((mu_le_omega hρ ρi ep hb ji top).trans_lt (ωi.trans_lt (lt_nextEps i)))

end LogicUnity.CrossRepo.RelativeEdgeStops

#print axioms LogicUnity.CrossRepo.RelativeEdgeStops.mu_le_omega
#print axioms LogicUnity.CrossRepo.RelativeEdgeStops.wall_lt_nextEps
