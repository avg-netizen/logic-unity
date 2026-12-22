import LogicUnity.CrossRepo.DotWilkenPolynomialSpan

namespace LogicUnity.CrossRepo.DotWilkenQuinaryVertexRead
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 on_grid native_kappa_gt_one admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenPolynomialSpan
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingRead DotWilkenMixedLeadingBound
open DotWilkenQuartExactCut
open DotWilkenAckermannEndpointRaw (ackExp pre_ack_grid_wall_bound)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
noncomputable section
set_option maxHeartbeats 9000000

theorem factor_one {a : O} (E : IsEps a) : degreeFactor a 1=a := by
  rw [degreeFactor,Nat.cast_one,mul_one,E]

theorem factor_two {a : O} (E : IsEps a) : degreeFactor a 2=ackExp a := by
  rw [degreeFactor,Nat.cast_two,Ordinal.mul_two a,opow_add,E,ackExp]

theorem factor_three {a : O} (E : IsEps a) : degreeFactor a 3=headExp a a := by
  have Q : (↑(3:ℕ):O)=2+1 := by norm_num
  rw [degreeFactor,Q,mul_add_one,opow_add,E,headExp,ackExp,Ordinal.mul_two a,opow_add,E]

theorem raw_no_three_before_arity {a i : O} (E : IsEps a)
    (L : diagonalExp a ≤ i) (U : i < headExp a a) :
    ¬rel1 a (a*i) (a*(i+3)) := by
  intro H
  rcases lt_or_ge i (ackExp a) with B|B
  · have T := pre_ack_grid_wall_bound E L B _ H
    have W : i+1+1 ≤ i+3 := by
      rw [add_assoc]
      exact (add_le_add_iff_left _).2 (by norm_num : (1:O)+1 ≤ 3)
    exact T.not_ge (mul_le_mul_right W a)
  obtain ⟨k,KP,KA,c,CA,r,RA,X⟩ := head_split E B U
  rcases eq_zero_or_pos r with rfl|RP
  · rcases eq_zero_or_pos c with rfl|CP
    · have I : i=polysum a 0 [(2,k)] := by
        rw [X,polysum,polysum,zero_add,factor_two E,mixExp,mul_zero,add_zero,add_zero,headExp]
      have OK : PolyOK a 2 (([]:List Term)++[(2,k)]) := by
        rintro t T
        simp only [List.nil_append,List.mem_singleton] at T
        subst t
        exact ⟨by norm_num,le_rfl,KA⟩
      have F := (polynomial_span_iff_last E (m:=3) OK KP).1 (I ▸ H)
      exact (by decide : ¬(3:ℕ) ≤ 2) F
    · have I : i=polysum a 0 [(2,k),(1,c)] := by
        rw [X,polysum,polysum,polysum,zero_add,factor_two E,factor_one E,mixExp,headExp,add_zero]
      have OK : PolyOK a 2 ([(2,k)]++[(1,c)]) := by
        rintro t T
        simp at T
        rcases T with rfl|rfl
        · exact ⟨by norm_num,le_rfl,KA⟩
        · exact ⟨by norm_num,by norm_num,CA⟩
      have F := (polynomial_span_iff_last E (m:=3) OK CP).1 (I ▸ H)
      exact (by decide : ¬(3:ℕ) ≤ 1) F
  · have G := mixed_positive_tail E KP KA CA RP RA
    have W : DotWilkenBridgeRankedCapRaw.ReachWall (rel1 a) (a*i) (a*i+(a*(0:ℕ)+logend r)) := by
      rw [X]
      simpa only [Nat.cast_zero,mul_zero,zero_add] using G
    have F := (raw_span_iff E ((Wilken2021.logend_le_self r).trans_lt RA) (m:=3) W).1 H
    exact (by decide : ¬(3:ℕ) ≤ 0) F

theorem native_grid_before_arity {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ p i : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Cut : ackQ a ≤ muVal R a)
    (Small : muVal R a < (ω:O)^headExp a a) (Q : ξ ≤ muVal R a)
    (B : p∈blockJBar R a ξ) (X : p=nuVal R a ξ+kappaVal R a*i) :
    i < headExp a a := by
  have ap := (one_lt_of_eps E).pos
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have U := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (M.symm.trans_lt Small)
  have N : IsNormal (headExp a) := isNormal_mul_right (mul_pos ap ap)
  have L := NativeMuFirstLevel.eps_limit E ap
  obtain ⟨d,D,V⟩ := (N.lt_iff_exists_lt L).1 U
  let k := max d 2
  have K : k < a := max_lt D ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have F : muVal R a < (ω:O)^headExp a k := M.trans_lt
    ((isNormal_opow one_lt_omega0).strictMono (V.trans_le (N.monotone (le_max_left d 2))))
  exact (native_grid_before_head hR AH E (le_max_right d 2) K Cut F Q B X).trans (N.strictMono K)

#print axioms raw_no_three_before_arity
#print axioms native_grid_before_arity
end
end LogicUnity.CrossRepo.DotWilkenQuinaryVertexRead
