import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondGlobal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {L:O}
private theorem post_cap_squeeze (Lpos:0 < L) (r:ℕ):
    L*ω^(ω+(r:O))≤postPeriodCap L r∧postPeriodCap L r≤(L*ω^(ω+(r:O)))*2:=by
  have oneL:1≤L:=Order.one_le_iff_pos.2 Lpos
  have wBound:∀ m:ℕ,postWidth L m≤L*ω+L*ω:=by
    intro m
    unfold postWidth
    rw [add_assoc]
    have h:1+L*(m:O)≤L+L*(m:O):=add_le_add oneL le_rfl
    have e:L+L*(m:O)=L*((m+1:ℕ):O):=(mul_succ_left L m).symm
    exact (add_le_add_iff_left _).2 (h.trans (e ▸ ((mul_lt_mul_iff_right₀ Lpos).2 (natCast_lt_omega0 (m+1))).le))
  have ww:L*ω+L*ω< L*ω^ω:=by
    rw [show L*ω+L*ω=(L*ω)*2 by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one],mul_assoc]
    apply (mul_lt_mul_iff_right₀ Lpos).2
    have low:ω*(2:O)<ω*ω:=(mul_lt_mul_iff_right₀ omega0_pos).2 (by simpa using natCast_lt_omega0 2)
    have e:(ω:O)^((2:ℕ):O)=ω*ω:=by rw [show (2:ℕ)=1+1 by decide,Nat.cast_succ,opow_add_one,Nat.cast_one,opow_one]
    exact low.trans_le (e ▸ (isNormal_opow one_lt_omega0).monotone (natCast_lt_omega0 2).le)

  induction r with
  | zero=>
    rw [postPeriodCap,limitCap,limitTarget,limitRoot_formula,Nat.cast_zero,add_zero]
    refine ⟨le_self_add.trans le_self_add,?_⟩
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,add_assoc]
    exact (add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 (oneL.trans (Ordinal.le_mul_left L omega0_pos)) |>.trans ww.le)
  | succ r ih=>
    let X:=L*ω^(ω+(r:O))
    have mul:postPeriodCap L r*ω=X*ω:=by
      refine le_antisymm ?_ (mul_le_mul_left ih.1 _)
      have h:=mul_le_mul_left ih.2 ω
      rwa [mul_assoc,show (2:O)*ω=ω from by simpa using (natCast_mul_omega0 (n:=2) (by decide))] at h
    have e:X*ω=L*ω^(ω+((r+1:ℕ):O)):=by dsimp [X];rw [Nat.cast_succ,←add_assoc,opow_add_one,mul_assoc]
    have wX:postWidth L (r+1)≤X*ω:=(wBound _).trans (ww.le.trans (by rw [e];exact mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone le_self_add) L))
    rw [postPeriodCap,PostPeriod.nextCap,mul,←e]
    exact ⟨le_self_add,by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one];exact (add_le_add_iff_left _).2 wX⟩

theorem secondRoot_formula (Lpos:0 < L):secondRoot L=L*ω^(ω*2):=by
  have eq:(⨆ r:ℕ,ω+(r:O))=ω*2:=by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,←Ordinal.iSup_natCast,Ordinal.add_iSup]
  have sup:(⨆ r:ℕ,(ω:O)^(ω+(r:O)))=ω^(ω*2):=
    ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm.trans (congrArg (fun a:O=>ω^a) eq)
  have low:∀ r:ℕ,L*ω^(ω+(r:O))≤postPeriodCap L r:=fun r=>(post_cap_squeeze Lpos r).1
  have hi:∀ r:ℕ,postPeriodCap L r≤L*ω^(ω+((r+1:ℕ):O)):=by
    intro r
    refine (post_cap_squeeze Lpos r).2.trans ?_
    rw [Nat.cast_succ,←add_assoc,opow_add_one,←mul_assoc]
    exact mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) _
  refine le_antisymm (Ordinal.iSup_le fun r=>(hi r).trans (by rw [←sup,Ordinal.mul_iSup];exact Ordinal.le_iSup _ (r+1))) ?_
  rw [←sup,Ordinal.mul_iSup]
  exact Ordinal.iSup_le fun r=>(low r).trans (Ordinal.le_iSup _ r)

#print axioms secondRoot_formula
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
