import LogicUnity.CrossRepo.DotWilkenShiftedDegreeRaw

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeMark
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid)
open RnCarlsonRow2Recurrence RnCarlsonRecurrence RnKappaRecursion RnCarlsonIncompressible
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenPolynomialSpan
open DotWilkenShiftedDegreeBound DotWilkenShiftedDegreeRaw
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeGridCoordinates
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenDegreeExhaustDigits (degree_factor_pos)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenCompositeCoefficientStep (grid_residual_bound)
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows)
open RnKappaIndex (laws)
noncomputable section
set_option maxHeartbeats 10500000

theorem shifted_coef_split {a g c i : O} (d : ℕ)
    (L : g ≤ i) (U : i < shiftedExp a g d c) :
    ∃ β < c,∃ r < degreeFactor a d,i=shiftedExp a g d β+r := by
  obtain ⟨x,X⟩ := exists_add_of_le L
  let f := degreeFactor a d
  have F : 0 < f := degree_factor_pos a d
  let β := x/f
  let r := x%f
  have Q : f*β+r=x := Ordinal.div_add_mod x f
  have Y : x < f*c := (add_lt_add_iff_left _).1 (X.symm.trans_lt U)
  have B : β < c := (mul_lt_mul_iff_right₀ F).1 (le_self_add.trans_lt (Q.trans_lt Y))
  exact ⟨β,B,r,Ordinal.mod_lt _ F.ne',by rw [X,shiftedExp,add_assoc,Q]⟩

theorem shifted_signed_step_reads {R : Rows} (hR : presents (· ≤ 2) false R)
    {a g c ξ s p u q η start : O} {N d : ℕ}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (DP : 0 < d) (DN : d ≤ N)
    (G0 : PrefixGrid a g N) (CP : 0 < c) (CA : c < a)
    (Ceiling : shiftedExp a g d c ≤ degreeFactor a (N+1))
    (Cut : ackQ a ≤ muVal R a) (Small : muVal R a < (ω:O)^shiftedExp a g d c)
    (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a) (EA : η < a)
    (Start : nuVal R a ξ+a*shiftedExp a g d start ≤ s) (SP : s < p)
    (RP : R 2 (nuVal R a ξ) p) (F : InnerFan R (nuVal R a ξ) p d u) (UQ : u ≤ q) (RQ : R 1 p q)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (B : ∀ y∈Y,u < f y ∧ f y ≤ q) (Rank : SeedRank R Y (lhVal η)) :
    ∃ β,start < β ∧ β < c ∧ (ω:O)^η∣β ∧ p=nuVal R a ξ+a*shiftedExp a g d β := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have RU := (inner_fan_rows F).2
  have UB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RU
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD UB.2 (in_bar_lower UB.1)
  have I0 : p=v+a*i := I.trans (by rw [K])
  have J0 : u=v+a*j := J.trans (by rw [K])
  have PI : shiftedExp a g d start < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Start.trans_lt (SP.trans_eq I0)))
  have Gi : g < i := le_self_add.trans_lt PI
  have GC : ackExp a < shiftedExp a g d c :=
    G0.floor.trans_lt (lt_add_of_pos_right _ (mul_pos (degree_factor_pos a d) CP))
  have I1 := aligned_grid_before hR AH E Ceiling (shifted_exp_aligned E DP G0.aligned) GC Cut Small Q PB.1 I
  obtain ⟨β,BC,r,Ra,X⟩ := shifted_coef_split d Gi.le I1
  have βA := BC.trans CA
  have F' : InnerFan R v (v+a*i) d u := I0 ▸ F
  have PU := (inner_fan_rows F).1
  have Reach : R 1 (v+a*i) u := I0 ▸ (laws hR).between RQ PU UQ
  obtain ⟨bb,RR⟩ := native_fan_span_index hR AH E Q F' Reach
  have BB : v+kappaVal R a*(i+d)+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero]
    exact bb
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+d) Gi.bot_lt
    (kappaVal_strictMono hR a1.pos AA) BB).1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
  have Raw := M RR
  have R0 : r=0 := by
    by_contra! N
    exact shifted_positive_tail_no_span E DP DN (shifted_prefix E DP DN G0 βA)
      (pos_of_ne_zero N) Ra (X ▸ Raw)
  rw [R0,add_zero] at X
  have BP : 0 < β := by
    apply pos_iff_ne_zero.2
    intro Z
    rw [X,Z,shiftedExp,mul_zero,add_zero] at Gi
    exact (lt_irrefl _ Gi)
  have B0 : start < β := by
    have H := PI.trans_eq X
    rw [shiftedExp,shiftedExp] at H
    exact (mul_lt_mul_iff_right₀ (degree_factor_pos a d)).1 ((add_lt_add_iff_left _).1 H)
  obtain ⟨j',J',L'⟩ := native_fan_index_lower hR AH E Q F'
  have JEq : j'=j := (isNormal_mul_right a1.pos).strictMono.injective (add_left_cancel (J'.symm.trans J0))
  have L : i+d ≤ j := JEq ▸ L'
  have ρA := (logend_le_self β).trans_lt βA
  have Stop (z : O) (Z : rel1 a (a*i) z) : z ≤ a*j+logend β := by
    have T := (shifted_grid_wall E DP G0 BP βA).2.2.2 (X ▸ Z)
    rw [←X,←add_assoc] at T
    exact T.trans (add_le_add_left ((mul_add _ _ _).symm.trans_le (mul_le_mul_right L a)) _)
  have QR := grid_residual_bound hR AA E Q Gi.bot_lt ρA W PU UQ I J RU RQ Stop
  have B1 := (lhVal_lt_kappaVal_of_lt hR ρA AA).trans_eq K
  have L := seeded_rank_read_inside_any_grid_cell hR AA E K UB.2 UQ (QR.trans_lt B1) Seed B Rank
  have Lη : η ≤ logend β := le_of_not_gt fun H=>(lhVal_strictMono H (EA.trans AA)).not_ge (L.trans QR)
  exact ⟨β,B0,BC,(positive_last_exponent_divisibility BP).2 Lη,I0.trans (congrArg (fun x=>v+a*x) X)⟩

#print axioms shifted_signed_step_reads
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeMark
