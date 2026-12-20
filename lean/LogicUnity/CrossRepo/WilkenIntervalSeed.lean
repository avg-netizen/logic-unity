import LogicUnity.CrossRepo.WilkenIntervalIndex

/-!
# Two finite patterns exclude all earlier components at once

The two patterns and their reflection are from A-R2189. We retain
the first pattern's original rank bound after reflection.
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact native_pair_at_mu_omega)
open RnCanonicalValueLimit
open private HasGapSeed seedMap_comp_local canonical_positive_seed_rank_le_local
  from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

/-- Two finite positive patterns, one before and one after a row-two edge. -/
abbrev PairSeed (R : Rows) (P T : Finset O) (u : O) := HasGapSeed R P T u

/-- A positive seed witnessing the least possible upper bound of its image. -/
def Ranks (R : Rows) (Y : Finset O) (m : O) :=
  ∀ f : O → O, SeedMap R Y f → (∀ p ∈ Y, 0 < f p) →
    ∀ t : O, (∀ p ∈ Y, f p ≤ t) → m ≤ t

theorem seed_for_wall {R : Rows} (hR : presents (· ≤ 2) false R) {a : O} (aa : a < A) :
    ∃ Y, (∀ p ∈ Y, 0 < p ∧ p ≤ lhVal a) ∧ Ranks R Y (lhVal a) :=
  canonical_positive_seed_rank_le_local hR (lhVal_mem aa)

theorem Ranks.nonempty {R : Rows} {Y : Finset O} {m : O}
    (D : Ranks R Y m) (p : 0 < m) : Y.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact p.not_ge (D (fun _ => 0) ⟨by simp [h], by simp [h], by simp [h]⟩
    (by simp [h]) 0 (by simp [h]))

/-- The first seed already lies below the target wall in absolute
coordinates. No estimate on the width of a block in b is needed. -/
theorem Ranks.below {R : Rows} (hR : presents (· ≤ 2) false R)
    {a b u v : O} {Y : Finset O} {f : O → O}
    (aa : a < A) (D : Ranks R Y (lhVal a)) (M : SeedMap R Y f)
    (B : ∀ q ∈ Y, u < f q ∧ f q < v) (V : v < lhVal b) : a < b := by
  have X := D f M (fun q h => zero_le.trans_lt (B q h).1) v (fun q h => (B q h).2.le)
  apply lt_of_not_ge
  intro h
  rcases h.eq_or_lt with rfl|h
  · exact V.not_ge X
  exact V.not_ge (((lhVal_lt_kappaVal_of_lt hR h aa).le.trans (kappaVal_le_lhVal hR aa)).trans X)

set_option maxHeartbeats 1000000 in
/-- Reflect the two finite patterns from a strict wall overrun. -/
theorem pair_below {R : Rows} (hR : presents (· ≤ 2) false R)
    {a m : O} (aa : a < A) (ep : IsEps a) (ka : kappaVal R a = a)
    (μa : muVal R a = ω) {Y_pre Y_tail : Finset O}
    (hY_pre_B : ∀ q ∈ Y_pre, 0 < q ∧ q < a)
    (hY_tail_B : ∀ p ∈ Y_tail, 0 < p ∧ p ≤ m)
    (hlhz_lt_a : m < a) (hbad : a * (ω + 1) + m < lhVal a) :
    ∃ u < a, PairSeed R Y_pre Y_tail u := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  let u : O := a * ω
  let v : O := a * (ω + 1)
  have huv : u < v := (Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one ω)
  have h2_uv : R 2 u v := by
    simpa only [u, v, ka] using native_pair_at_mu_omega hR aa ep μa
  have hR1_u_all : ∀ y, u ≤ y → y ≤ lhVal a → R 1 u y := by
    intro y huy hyl
    have hv_eq : nuVal R a ω = u := by
      simpa only [u, ka] using native_nu_omega_exact hR aa ep μa
    have hν := nuVal_mem_nuSet hR a1 aa ai (ξ := ω) μa.ge
    have hlh1 := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hν.1 hν.2.1 hν.2.2
    rw [hv_eq] at hlh1
    exact (laws hR).between hlh1.1 huy hyl
  have ha_le_u : a ≤ u := Ordinal.le_mul_left a omega0_pos
  have hu_lt_lh : u < lhVal a := huv.trans (le_self_add.trans_lt hbad)
  have hv_lt_lh : v < lhVal a := le_self_add.trans_lt hbad
  let Z : Finset O := ({u, v} ∪ Y_pre.image (fun q => u + q)) ∪ Y_tail.image (fun p => v + p)
  have hZ_band : ∀ y ∈ Z, kappaVal R a ≤ y ∧ y < lhVal a := by
    intro y hy
    rw [ka]
    rcases Finset.mem_union.1 hy with hy1 | hy2
    · rcases Finset.mem_union.1 hy1 with hy0 | hy_pre
      · rcases Finset.mem_insert.1 hy0 with rfl | hy0'
        · exact ⟨ha_le_u, hu_lt_lh⟩
        · rw [Finset.mem_singleton.1 hy0']
          exact ⟨ha_le_u.trans huv.le, hv_lt_lh⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy_pre
        have hqB := hY_pre_B q hq
        have huq_lt_v : u + q < v := by
          change a * ω + q < a * (ω + 1)
          rw [mul_add_one]
          exact (add_lt_add_iff_left _).2 hqB.2
        exact ⟨ha_le_u.trans le_self_add, huq_lt_v.trans hv_lt_lh⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy2
      have hpB := hY_tail_B p hp
      exact ⟨ha_le_u.trans (huv.le.trans le_self_add),
        ((add_le_add_iff_left v).2 hpB.2).trans_lt hbad⟩
  have hpull : nativePull R (kappaVal R a) (lhVal a) (fun _ _ => True) := by
    have hclause := ((RnCoreConverse313.clauses hR (lhVal_lt_coreBound aa) (kappaVal R a)).1).1
      (kappaVal_spec hR aa).2.1.1
    exact nativePull_iff.2 ((DotWilkenHeightPure.pull_one_first hclause.1).2 hclause.2)
  obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band
  simp only [Finset.empty_union] at hgc
  have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hvZ : v ∈ Z := Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hpreZ {q : O} (hq : q ∈ Y_pre) : u + q ∈ Z :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  have htailZ {p : O} (hp : p ∈ Y_tail) : v + p ∈ Z :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  have hSeed_pre_at_u : SeedMap R Y_pre (fun q => u + q) := by
    refine ⟨fun x _ y _ h => (add_lt_add_iff_left u).2 h, ?_, ?_⟩
    · intro x hx y hy hxy hr
      have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
        ((hY_pre_B y hy).2.le.trans_eq ka.symm)).1.2 hr
      simpa only [u, ka] using h
    · intro x hx y hy hxy hr
      have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
        ((hY_pre_B y hy).2.le.trans_eq ka.symm)).2.2 hr
      simpa only [u, ka] using h
  have hSeed_tail_at_v : SeedMap R Y_tail (fun p => v + p) := by
    refine ⟨fun x _ y _ h => (add_lt_add_iff_left v).2 h, ?_, ?_⟩
    · intro x hx y hy hxy hr
      have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
        (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).1.2 hr
      simpa only [v, ka] using h
    · intro x hx y hy hxy hr
      have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
        (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).2.2 hr
      simpa only [v, ka] using h
  have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
  have hgu_wit : HasGapSeed R Y_pre Y_tail (g u) := by
    refine ⟨g v, fun q => g (u + q), fun p => g (v + p),
      hgc.1 u huZ v hvZ huv, hgc.2.2 u huZ v hvZ h2_uv, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hqB := hY_pre_B q hq
      have huq_lt_v : u + q < v := by
        change a * ω + q < a * (ω + 1)
        rw [mul_add_one]
        exact (add_lt_add_iff_left _).2 hqB.2
      exact ⟨hgc.1 u huZ (u + q) (hpreZ hq) (lt_add_of_pos_right u hqB.1),
        hgc.1 (u + q) (hpreZ hq) v hvZ huq_lt_v⟩
    · exact seedMap_comp_local hSeed_pre_at_u
        (fun x hx y hy h => hgc.1 _ (hpreZ hx) _ (hpreZ hy) h)
        (fun x hx y hy _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy) hr)
        (fun x hx y hy _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy) hr)
    · intro p hp
      have hpB := hY_tail_B p hp
      have hv_lt_vp : v < v + p := lt_add_of_pos_right v hpB.1
      have hvp_le_lh : v + p ≤ lhVal a := ((add_le_add_iff_left v).2 hpB.2).trans hbad.le
      exact ⟨hgc.1 v hvZ (v + p) (htailZ hp) hv_lt_vp,
        hgc.2.1 u huZ (v + p) (htailZ hp) (hR1_u_all (v + p) (huv.le.trans hv_lt_vp.le) hvp_le_lh)⟩
    · exact seedMap_comp_local hSeed_tail_at_v
        (fun x hx y hy h => hgc.1 _ (htailZ hx) _ (htailZ hy) h)
        (fun x hx y hy _ hr => hgc.2.1 _ (htailZ hx) _ (htailZ hy) hr)
        (fun x hx y hy _ hr => hgc.2.2 _ (htailZ hx) _ (htailZ hy) hr)
  exact ⟨_, hgu_lt_a, hgu_wit⟩

#print axioms Ranks.below
#print axioms pair_below

end
end LogicUnity.CrossRepo.WilkenInterval
