import LogicUnity.CrossRepo.DotWilkenBridgeDisjointRank
import LogicUnity.CrossRepo.DotWilkenBridgeCofinalFanLimit
import LogicUnity.CrossRepo.HeightStopsThroughChain3

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeDisjointRankReflection (Q fan_yields_Q)
open DotWilkenBridgeDisjointRank (sec_dvd_Q)
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeCarryNormalForm (native_finite_disjoint_carry_gate)
open DotWilkenBridgeCofinalFanLimit DotWilkenBridgeFiniteFanMin DotWilkenBridgePureLimitTail
open DotWilkenBridgePolyDerivative (native_mu_admits_finite_section_degree)
open DotWilkenBridgePolyPhase (scale phase phase_power)
open RnTernaryVeblen
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1600000

/-- The finite native carry threshold is bounded below by the
matching arithmetic section. This follows from a disjoint fan
rank, and does not require a nested row-one chain between pairs. -/
theorem section_le_of_native_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (n : ℕ)
    (H : (ω:O)^(a*((n+1:ℕ):O))≤muVal R a) :
    sec (n+1) 0≤a := by
  by_contra! N
  have cut := sec_lt_phiOmega00 (n+1)
  have W := HeightStopsThroughChain3.lhVal_lt_eps_of_le_nativeChainIndex_one hR
    (DotWilkenBridgeTernaryFinite.finite_ternary_fixed n)
    (cut.le.trans phiOmega00_le_valueIndex_chain2) a N
  obtain ⟨ξ,hξ,x,y,P,J⟩ := (native_finite_disjoint_carry_gate hR aA E (Nat.succ_pos n)).1 H
  let v := nuVal R a ξ
  let X i := cutGrid R a ξ (x i)
  let Y i := cutGrid R a ξ (y i)
  let d := Y (Fin.last n)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  have U := (nuVal_mem_nuSet hR a1 aA ai hξ).1
  have Pl (i : Fin (n+1)) :
      v<X i ∧ X i<Y i ∧ R 2 v (X i) ∧ R 2 v (Y i) ∧ R 1 (X i) (Y i) := by
    have W := P i
    exact ⟨lt_add_of_pos_right _ (mul_pos kp W.1),
      (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ kp).2 W.2.1),
      W.2.2.1,W.2.2.2.1,W.2.2.2.2⟩
  have disj (i j : Fin (n+1)) (h : i<j) : Y i<X j :=
    (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ kp).2 (J i j h))
  have yd (i : Fin (n+1)) : Y i≤d := by
    rcases (Fin.le_last i).lt_or_eq with l|e
    · exact ((disj i (Fin.last n) l).trans (Pl (Fin.last n)).2.1).le
    · exact congrArg Y e |>.le
  have P' : Q R (n+1) v d :=
    fan_yields_Q ((Pl (Fin.last n)).1.trans (Pl (Fin.last n)).2.1)
      (Pl (Fin.last n)).2.2.2.1 X Y
      (fun i=>⟨(Pl i).1,(Pl i).2.1,yd i,(Pl i).2.2⟩) disj
  have div := sec_dvd_Q hR P'
  have vp := (native_kappa_gt_one hR aA E).pos.trans_le U.1
  exact W.not_ge ((Ordinal.le_of_dvd vp.ne' div).trans U.2)

theorem finite_fan_hosts_exact_sections {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {b : O} (F : FanHost R (n+1) b) :
    b=sec (n+1) 0 := by
  have H := fanHost_first_admitted_power hR (Nat.succ_pos n) F
  have lower := section_le_of_native_power hR H.1.1 H.1.2.1 n H.1.2.2
  let a := sec (n+1) 0
  have ep := DotWilkenBridgeTernaryFinite.finite_ternary_fixed n
  have ha := (sec_lt_phiOmega00 (n+1)).le.trans phiOmega00_le_valueIndex_chain2
  have sa := native_mu_admits_finite_section_degree hR n 0 ha
  have Sa : (ω:O)^(a*((n+1:ℕ):O))=scale a (n+1) := by
    simpa only [phase,opow_zero,mul_one,add_zero] using (phase_power ep (n+1) 0).symm
  have upper := H.2 ⟨ha.trans_lt (nativeChainIndex_lt_A 1),ep,Sa.trans_le sa⟩
  exact upper.antisymm lower

theorem native_mu_matches_finite_ternary_anchors {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    muVal R (sec (n+1) 0)=muBase 1 (sec (n+1) 0) := by
  obtain ⟨t,a,T,L,F⟩ := fanHost_exists hR (Nat.succ_pos n)
  have I := finite_fan_hosts_exact_sections hR F
  have E := (fanHost_first_admitted_power hR (Nat.succ_pos n) F).1.2.1
  obtain ⟨B,M,aA,_,_,_,lo,hi⟩ := F
  have nom := DotWilkenBridgeAlignedPhase.native_mu_ne_aligned_power hR aA E (Nat.succ_pos n)
  have S : (ω:O)^(a*((n+1:ℕ):O))=scale a (n+1) := by
    simpa only [phase,opow_zero,mul_one,add_zero] using (phase_power E (n+1) 0).symm
  have A := DotWilkenBridgeAlignedPhase.next_phase_at_aligned hR aA E (Nat.succ_pos n)
    (S.symm.trans_le lo)
  have Pc : phase a (n+1) 1=(ω:O)^(a*((n+1:ℕ):O)+1) := phase_power E (n+1) 1
  have M' := hi.antisymm (Pc.symm.trans_le A)
  rw [opow_add,opow_mul,E,opow_one,I] at M'
  exact M'.trans (DotWilkenBridgeTernaryFinite.finite_ternary_wilken_mu n).symm

theorem sup_positive_sections_exact : (⨆ n : ℕ, sec (n+1) 0)=phiOmega00 := by
  rw [phiOmega00_eq_iSup]
  refine le_antisymm (Ordinal.iSup_le fun n=>Ordinal.le_iSup (fun n : ℕ=>sec n 0) (n+1)) ?_
  refine Ordinal.iSup_le fun n=>?_
  cases n with
  | zero =>
    rw [sec_zero_eq,F,opow_zero]
    exact (one_lt_of_eps (DotWilkenBridgeTernaryFinite.finite_ternary_fixed 0)).le.trans
      (Ordinal.le_iSup (fun n : ℕ=>sec (n+1) 0) 0)
  | succ n => exact Ordinal.le_iSup (fun n : ℕ=>sec (n+1) 0) n

theorem ternary_is_least_native_tail {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a | TailHost R a} phiOmega00 := by
  obtain ⟨f,FS,F,M⟩ := first_tail_host_is_sup_finite_hosts hR
  have S : (⨆ n,f n)=phiOmega00 := by
    have A : f=(fun n=>sec (n+1) 0) := funext fun n=>finite_fan_hosts_exact_sections hR (F n)
    rw [A,sup_positive_sections_exact]
  rwa [S] at M

theorem native_mu_matches_ternary_limit {R : Rows} (hR : presents (·≤2) false R) :
    muVal R phiOmega00=muBase 1 phiOmega00 := by
  obtain ⟨t,T,_,E⟩ := DotWilkenBridgeLeastPureTail.least_tail_absolute_value_at_first_host hR
  have U := ternary_is_least_native_tail hR
  have eq : t=phiOmega00 := (T.2 U.1).antisymm (U.2 T.1)
  rw [eq] at E
  exact E.1.trans DotWilkenBridgeTernaryLimit.ternary_limit_wilken_mu.symm

#print axioms section_le_of_native_power
#print axioms finite_fan_hosts_exact_sections
#print axioms native_mu_matches_finite_ternary_anchors
#print axioms ternary_is_least_native_tail
#print axioms native_mu_matches_ternary_limit
end
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryCutoffExact
