import LogicUnity.CrossRepo.DotWilkenQuartExactLocal

namespace LogicUnity.CrossRepo.DotWilkenQuartExactRepairedLocal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenLeadingInnerMode DotWilkenLeadingInnerBase DotWilkenLeadingInnerSuffix
open DotWilkenMixedLeadingGeometry
open DotWilkenQuartExactLocal DotWilkenFiniteDegreeGrid
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open WilkenLocation (LocalValue finite_logend modeExp)
open DotWilkenMixedLeadingWidth (widthResid)
open WilkenBridgeBelowBHOPriorElimination (trackingPair_empty_total_lt_eps_of_le_BHO)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W22Witness hiding A
open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 9000000

theorem unit_one_eq {a : O} (E : IsEps a) :
    degreeUnit a 1=a*a := by rw [degreeUnit,degreeFactor,Nat.cast_one,mul_one,E]

theorem unit_two_eq {a : O} (E : IsEps a) :
    degreeUnit a 2=a*ackExp a := by
  rw [degreeUnit,degreeFactor,Nat.cast_two,Ordinal.mul_two a,opow_add,E,ackExp]

theorem leading_resid_formula (k c δ : O) :
    leadingResid k c δ=if δ=0 then innerLog k c else logend δ := by
  rcases eq_zero_or_pos δ with rfl|D
  · rw [leading_resid_zero,if_pos rfl]
  · rw [if_neg D.ne']
    rcases lt_or_ge δ ω with B|B
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 B
      by_cases Z : innerLog k c=0
      · unfold leadingResid
        rw [innerAdm,if_pos Z,one_add_eq_modeExp,modeExp,if_pos (natCast_lt_omega0 n),
          widthResid,if_neg (show (n:O)+1≠0 from (lt_add_one (n:O)).bot_lt.ne'),
          finite_logend_add_one,finite_logend]
      · rw [leadingResid,innerAdm,if_neg Z,widthResid,if_neg D.ne']
    · rw [leading_resid_infinite B]

theorem quart_local_prepared {a k c δ r : O} (E : IsEps a) (H : a ≤ towerID 1)
    (KP : 0 < k) (K : k < a) (C : c < a) (D : δ < a) (R : r < a) :
    LocalValue a (a*(mixExp a k c+δ)+r)
      (a*mixExp a k c+a*((innerLen c:O)+1)+(trackingPair [] (innerLog k c)).total+
        (a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total)) := by
  let x := a*δ+r
  let v := a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total
  let Y := ((trackingPair [] (logend k)).total)
  have A := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E A.pos
  have X : x < a*a := by
    have U : x < a*(δ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    exact U.trans ((isNormal_mul_right A.pos).strictMono (Lim.add_one_lt D))
  have Z : x=0→v=0 := by
    intro J
    have B := add_eq_zero_iff.1 J
    have D0 := (mul_eq_zero.1 B.1).resolve_left A.pos.ne'
    change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=0
    rw [D0,B.2,mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,zero_add]
  have V := local_small_grid_tail E H D R
  have E2 := unit_two_eq E
  have E1 := unit_one_eq E
  have X2 : a*a ≤ degreeUnit a 2 :=
    mul_le_mul_right (degree_factor_above E (show 0 < (2:ℕ) by decide)) a
  rcases eq_zero_or_pos c with rfl|CP
  · have X3 := local_degree_all E H K KP (n:=2) (by decide) (X.trans_le X2) Z V
    have P : mixExp a k 0=headExp a k := by rw [mixExp,mul_zero,add_zero]
    rw [P,headExp,innerLen,if_pos rfl,innerLog,if_pos rfl]
    simpa only [E2,show (↑(2:ℕ):O)=2 by norm_num,Nat.cast_one,one_add_one_eq_two,mul_add,mul_assoc,
      add_assoc,x,v] using X3
  · have LL := local_degree_all E H C CP (n:=1) (by decide) (by simpa only [E1] using X) Z V
    rw [E1,Nat.cast_one,mul_one] at LL
    let y := a*a*c+x
    let w := a*a*c+a+(trackingPair [] (logend c)).total+v
    have L : y < degreeUnit a 2 := by
      rw [E2]
      calc
        _ < a*a*(c+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 X
        _ < _ := ((isNormal_mul_right (mul_pos A.pos A.pos)).strictMono
          (Lim.add_one_lt C)).trans_eq (by rw [ackExp,mul_assoc])
    have Pos : 0 < y := (mul_pos (mul_pos A.pos A.pos) CP).trans_le le_self_add
    have TT := local_degree_all E H K KP (n:=2) (by decide) L (fun J=>(Pos.ne' J).elim) (fun _=>LL)
    have Eq : a*(mixExp a k c+δ)+r=degreeUnit a 2*k+y := by
      simp only [E2,mixExp,headExp,mul_add,mul_assoc,add_assoc,y,x]
    rw [Eq,innerLen,if_neg CP.ne',Nat.cast_zero,zero_add,mul_one,innerLog,if_neg CP.ne']
    change LocalValue a (degreeUnit a 2*k+y) (a*mixExp a k c+a+(trackingPair [] (logend c)).total+v)
    have G : a*mixExp a k c=degreeUnit a 2*k+a*a*c := by
      simp only [E2,mixExp,headExp,mul_add,mul_assoc]
    have RY := trackingPair_empty_total_lt_eps_of_le_BHO E H _ ((Wilken2021.logend_le_self k).trans_lt K)
    have Abs : (a*2+Y)+a*a*c=a*a*c := by
      obtain ⟨j,J⟩ := exists_add_of_le (one_le_iff_pos.2 CP)
      have P : IsPrincipal (·+·) (a*a) := by
        rw [←E1,←degree_unit_principal E 1]
        exact isPrincipal_add_omega0_opow _
      have B : a*2+Y < a*a := by
        simpa only [Nat.cast_two] using small_mul_nat_tail E RY 2
      rw [J,mul_add,mul_one,←add_assoc,P.add_eq_right B]
    change LocalValue a (degreeUnit a 2*k+y) (degreeUnit a 2*k+a*(2:O)+Y+w) at TT
    have Out : degreeUnit a 2*k+a*2+Y+w=a*mixExp a k c+a+(trackingPair [] (logend c)).total+v := by
      rw [G]
      calc
        _ = degreeUnit a 2*k+((a*2+Y)+a*a*c)+a+(trackingPair [] (logend c)).total+v := by simp only [w,add_assoc]
        _ = _ := by rw [Abs]
    rwa [Out] at TT

theorem quart_local {a k c δ r : O} (E : IsEps a) (H : a ≤ towerID 1)
    (KP : 0 < k) (K : k < a) (C : c < a) (D : δ < a) (R : r < a) :
    LocalValue a (a*(mixExp a k c+δ)+r)
      (leadingGrid a k c δ+(trackingPair [] (leadingResid k c δ)).total+(trackingPair [] r).total) := by
  have J := quart_local_prepared E H KP K C D R
  have G : a*mixExp a k c+a*((innerLen c:O)+1)+a*δ=leadingGrid a k c δ := by
    simp only [leadingGrid,leadingGridExp,mul_add]
  rw [leading_resid_formula]
  rcases eq_zero_or_pos δ with rfl|DP
  · rw [if_pos rfl]
    rw [mul_zero,add_zero] at G
    simpa only [mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,
      zero_add,G,add_assoc] using J
  · rw [if_neg DP.ne']
    have RA : innerLog k c < a := by
      unfold innerLog
      split
      · exact (Wilken2021.logend_le_self _).trans_lt K
      · exact (Wilken2021.logend_le_self _).trans_lt C
    have L := trackingPair_empty_total_lt_eps_of_le_BHO E H _ RA
    have Abs : (trackingPair [] (innerLog k c)).total+a*δ=a*δ := by
      obtain ⟨z,W⟩ := exists_add_of_le (one_le_iff_pos.2 DP)
      rw [W,mul_add,mul_one,←add_assoc,(principal_of_eps E).add_eq_right L]
    have F : a*mixExp a k c+a*((innerLen c:O)+1)+(trackingPair [] (innerLog k c)).total+
        (a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total) =
        leadingGrid a k c δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total := by
      calc
        _ = a*mixExp a k c+a*((innerLen c:O)+1)+((trackingPair [] (innerLog k c)).total+a*δ)+
          (trackingPair [] (logend δ)).total+(trackingPair [] r).total := by simp only [add_assoc]
        _ = _ := by rw [Abs,G]
    rwa [F] at J

#print axioms quart_local
end
end LogicUnity.CrossRepo.DotWilkenQuartExactRepairedLocal
