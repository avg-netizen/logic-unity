import LogicUnity.CrossRepo.DotWilkenPolynomialGrid

namespace LogicUnity.CrossRepo.DotWilkenPolynomialSpan
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 rel1_between on_grid native_kappa_gt_one admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenPolynomialGrid
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows inner_fan_support)
open DotWilkenCompositeCoefficientSupport
open RnKappaIndex (laws)
noncomputable section
set_option maxHeartbeats 8500000

theorem raw_span_iff {a i r : O} (E : IsEps a) (RA : r < a)
    {n m : ℕ} (W : ReachWall (rel1 a) (a*i) (a*i+(a*n+r))) :
    rel1 a (a*i) (a*(i+m)) ↔ m ≤ n := by
  constructor
  · intro H
    by_contra! N
    have P : a*i+(a*n+r) < a*(i+m) := by
      calc
        _ < a*i+a*n+a := by
          simp only [add_assoc]
          exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 RA)
        _ = a*(i+↑(n+1)) := by rw [Nat.cast_succ,←add_assoc,mul_add_one,mul_add]
        _ ≤ _ := mul_le_mul_right ((add_le_add_iff_left _).2 (by exact_mod_cast Nat.succ_le_of_lt N)) _
    exact P.not_ge (W.2 H)
  · intro N
    apply rel1_between (mul_le_mul_right le_self_add _) _ W.1
    rw [mul_add]
    exact (add_le_add_iff_left _).2 ((mul_le_mul_right (by exact_mod_cast N : (m:O) ≤ ↑n) _).trans le_self_add)

theorem polynomial_span_iff_last {a : O} (E : IsEps a) {N n m : ℕ} {c : O}
    {u : List Term} (OK : PolyOK a N (u++[(n,c)])) (CP : 0 < c) :
    let i := polysum a 0 (u++[(n,c)])
    rel1 a (a*i) (a*(i+m)) ↔ m ≤ n := by
  have CA := (OK (n,c) (by simp)).2.2
  exact raw_span_iff E ((Wilken2021.logend_le_self c).trans_lt CA)
    (polynomial_last_positive E OK CP).2.2

theorem native_exact_span_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ i r : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    {m n : ℕ} (IP : 0 < i) (RA : r < a)
    (B : nuVal R a ξ+a*(i+m)∈blockJBar R a ξ)
    (W : ReachWall (rel1 a) (a*i) (a*i+(a*n+r))) :
    R 1 (nuVal R a ξ+a*i) (nuVal R a ξ+a*(i+m)) ↔ m ≤ n := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have B' : nuVal R a ξ+kappaVal R a*(i+m)+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero]; exact B
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+m) IP
    (kappaVal_strictMono hR a1.pos AA) B').1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
  exact M.trans (raw_span_iff E RA W)

theorem native_fan_index_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ i q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    {m : ℕ} (F : InnerFan R (nuVal R a ξ) (nuVal R a ξ+a*i) m q) :
    ∃ j,q=nuVal R a ξ+a*j ∧ i+m ≤ j := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Grid {t : O} (RT : R 2 (nuVal R a ξ) t) : ∃ j,t=nuVal R a ξ+a*j := by
    have V := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 V.2 (in_bar_lower V.1)
    rw [K] at J
    exact (show ∃ j,t=nuVal R a ξ+a*j from ⟨j,J⟩)
  induction m generalizing q with
  | zero =>
    obtain ⟨rfl,_⟩ := F
    exact ⟨i,rfl,by rw [Nat.cast_zero,add_zero]⟩
  | succ m IH =>
    obtain ⟨t,T,Prev,RT⟩ := F
    obtain ⟨k,L,B⟩ := IH Prev
    obtain ⟨j,J⟩ := Grid RT
    have M : k < j := (mul_lt_mul_iff_right₀ a1.pos).1 ((add_lt_add_iff_left _).1 (L.symm.trans_lt (T.trans_eq J)))
    refine ⟨j,J,?_⟩
    rw [Nat.cast_succ,←add_assoc]
    exact add_one_le_of_lt (B.trans_lt M)

theorem native_fan_span_index {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ i q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    {m : ℕ} (F : InnerFan R (nuVal R a ξ) (nuVal R a ξ+a*i) m q)
    (Reach : R 1 (nuVal R a ξ+a*i) q) :
    let v := nuVal R a ξ
    v+a*(i+m)∈blockJBar R a ξ ∧ R 1 (v+a*i) (v+a*(i+m)) := by
  obtain ⟨j,J,L⟩ := native_fan_index_lower hR AH E Q F
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have QB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 (inner_fan_rows F).2
  have U := ((add_le_add_iff_left _).2 (mul_le_mul_right L a)).trans_eq J.symm
  exact ⟨bar_bounds QB.1 le_self_add U,(laws hR).between Reach
    ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a)) U⟩

#print axioms polynomial_span_iff_last
#print axioms native_exact_span_iff
#print axioms native_fan_span_index
end
end LogicUnity.CrossRepo.DotWilkenPolynomialSpan
