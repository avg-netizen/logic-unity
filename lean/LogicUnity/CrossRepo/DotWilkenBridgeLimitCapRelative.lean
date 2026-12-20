import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsFull
import LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRelative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartLimit DotWilkenBridgeUniformRestartCore
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2200000

def limitExp (a : O) : O := a*ω+ω

theorem limitExp_is_limit (a : O) : IsSuccLimit (limitExp a) :=
  isSuccLimit_add (a*ω) isSuccLimit_omega0

theorem limitExp_lt_next {a : O} (E : IsEps a) : limitExp a < nextEps a := by
  have J := lt_nextEps a
  have W := (omega0_le_of_opow_self E).trans_lt J
  have B := nextEps_isEps a
  exact (principal_of_eps B) ((epsMult₁₉ B).1 J W) W

theorem limitRelative_lt_next {a : O} (E : IsEps a) : a*limitExp a < nextEps a :=
  (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (limitExp_lt_next E)

theorem finite_phase_index_sup_is_limit {a : O} :
    (⨆ n : ℕ,phaseIndex a n)=(ω:O)^limitExp a := limit_phase_index_sup a

theorem relative_limit_second_carry {a : O} (E : IsEps a) :
    relKappa a (a*limitExp a)=a*limitExp a ∧
    relativeWallIndex a (a*limitExp a)=a*limitExp a+1 ∧
    rel1 a (a*limitExp a) (a*limitExp a+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have A := addIndec_of_eps E
  have aW : a < nextEps a := lt_nextEps a
  have OW := (omega0_le_of_opow_self E).trans_lt aW
  have LW := limitRelative_lt_next E
  have yW : a*(a*ω) < nextEps a := (le_self_add.trans_eq (mul_add a (a*ω) ω).symm).trans_lt LW
  have zW : a*ω < nextEps a := (le_add_self.trans_eq (mul_add a (a*ω) ω).symm).trans_lt LW
  have ωE : IsPrincipal (·+·) (a*ω) := by
    rw [←show (ω:O)^(a+1)=a*ω by rw [opow_add_one,E]]
    exact isPrincipal_add_omega0_opow _
  have R0 : relativeWallIndex a a=a := by
    have J := relativeWall_add_base (x:=0) E (a1.pos.trans aW)
    simpa only [relativeWall_lt_base E a1.pos,zero_add] using J
  have R1 : relativeWallIndex a (a+1)=a+1 := by
    rw [relativeWall_add_subbase E aW a1,R0]
  have Rz : relativeWallIndex a (a*ω)=a*ω+1 := by
    have Z := relativeWall_principal_grid (b:=1) E (by simpa only [opow_one] using zW)
    simpa only [opow_one,relativeWall_lt_base E a1] using Z
  have Ry : relativeWallIndex a (a*(a*ω))=a*(a*ω)+a+1 := by
    have AE : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
    have Y := relativeWall_principal_grid (b:=a+1) E (by rwa [AE])
    rw [AE,R1,←add_assoc] at Y
    exact Y
  have az : a+1 < a*ω := by
    have X : a+1 < a+a := (add_lt_add_iff_left _).2 a1
    rw [←Ordinal.mul_two] at X
    exact X.trans ((isNormal_mul_right a1.pos).strictMono
      (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
  have F : relativeWallIndex a (a*limitExp a)=a*limitExp a+1 := by
    rw [limitExp,mul_add,relativeWall_add E (by simpa only [limitExp,mul_add] using LW),Ry,Rz]
    rw [←add_assoc,add_assoc (a*(a*ω)) a 1,add_assoc (a*(a*ω)),ωE.add_eq_right az]
  have Zκ : relKappa a (a*ω)=a*ω := by
    have B := belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) zW
    have G := relKappa_mul_opow_eq A 1 (by simpa only [opow_one] using B)
    simpa only [opow_one] using G
  obtain ⟨Q,QB⟩ := has_below_nextEps A (nextEps_spec a) yW
  obtain ⟨Z,ZB⟩ := has_below_nextEps A (nextEps_spec a) zW
  have D := (relLh_mul_add_opow_shift (q₀:=a*ω) (β:=1) A zero_lt_one Q QB
    (by simpa only [opow_one] using Z) (by simpa only [opow_one] using ZB)).2
  rw [opow_one] at D
  change relativeWallIndex a (a*limitExp a)-relKappa a (a*limitExp a)=relativeWallIndex a (a*ω)-relKappa a (a*ω) at D
  rw [F,Rz,Zκ,Ordinal.add_sub_cancel] at D
  obtain ⟨X,XB⟩ := has_below_nextEps A (nextEps_spec a) LW
  have U := relKappa_le_relLh A.pos XB
  change relKappa a (a*limitExp a) ≤ relativeWallIndex a (a*limitExp a) at U
  rw [F] at U
  have K := Ordinal.add_sub_cancel_of_le U
  rw [D] at K
  have G : relKappa a (a*limitExp a)=a*limitExp a := Order.succ_injective
    (by rw [Order.succ_eq_add_one,Order.succ_eq_add_one]; exact K)
  refine ⟨G,F,?_⟩
  have R := (relLh_spec A.pos XB).1
  change rel1 a (relKappa a (a*limitExp a)) (relativeWallIndex a (a*limitExp a)) at R
  rwa [G,F] at R

theorem relative_finite_successor_cells_cannot_move {a i : O} (E : IsEps a)
    (I : a*ω < i) (B : i < limitExp a) {z : O} (Z : a*i < z) :
    ¬rel1 a (a*i) z := by
  obtain ⟨r,R⟩ := exists_add_of_le I.le
  have R0 : 0 < r := pos_of_ne_zero fun Z=>I.ne (R.trans (by rw [Z,add_zero])).symm
  have Rω : r < ω := (add_lt_add_iff_left _).1 (R.symm.trans_lt B)
  obtain ⟨k,K⟩ := Ordinal.lt_omega0.1 Rω
  have KP : 0 < k := by exact_mod_cast (K ▸ R0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero KP.ne'
  have S : i=(a*ω+(n:O))+1 := by rw [R,K,Nat.cast_succ,←add_assoc]
  rw [S] at Z ⊢
  exact fun F=>(rel_isLh_succ_mul (one_lt_of_eps E).pos).2 F |>.not_gt Z

theorem limit_nonterminal_width_exact {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a < A) (E : IsEps a) (H : limitPhaseIndex a < muVal R a) :
    nuWidth R a (limitPhaseIndex a)=kappaVal R a*(limitExp a+1) := by
  have V := (relative_limit_second_carry E).2.1
  have No : ¬∃ j,relativeWallIndex a (a*limitExp a)=a*(j+1) := by
    rw [V]
    rintro ⟨j,J⟩
    have Q : (a*limitExp a+1)%a=0 := by rw [J,mul_mod]
    rw [mul_add_mod_self,Ordinal.mod_eq_of_lt (one_lt_of_eps E)] at Q
    exact one_ne_zero Q
  have C := (nonterminal_limit_cap_exact hR AA E (limitExp_is_limit a) H).2 No
  rw [V,add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E),←mul_add_one] at C
  have K : powerWidthIdx R a (limitExp a)=limitExp a+1 := mul_left_cancel₀ (one_lt_of_eps E).pos.ne' C
  change nuWidth R a ((ω:O)^limitExp a)=_
  have H' : (ω:O)^limitExp a<muVal R a := H
  rw [←powerWidthIdx_mul hR AA E H',K]

#print axioms relative_limit_second_carry
#print axioms relative_finite_successor_cells_cannot_move
#print axioms limit_nonterminal_width_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRelative
