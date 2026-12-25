import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitGlobal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
def CommonMarker (i:O):Prop:=∀ r:ℕ,FiniteMarker r i

theorem commonMarker_epsilon {i:O} (H:CommonMarker i):ω^i=i:=finiteMarker_epsilon (H 0)
theorem commonMarker_range (i:O):CommonMarker i↔∃ a:O,veblen ω a=i:=by
  rw [←show i∈Set.range (veblen ω)↔∃ a:O,veblen ω a=i from Iff.rfl,mem_range_veblen omega0_pos.ne']
  constructor
  · intro H b bw
    obtain ⟨r,eq⟩:=Ordinal.lt_omega0.1 bw
    rcases Nat.eq_zero_or_pos r with z|p
    · rw [eq,z,Nat.cast_zero,veblen_zero];exact commonMarker_epsilon H
    · obtain ⟨r',rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
      rw [eq];exact H r'
  · intro H r
    exact H _ (natCast_lt_omega0 _)

theorem commonMarker_self {i:O}:MarkDepth CommonMarker i i↔veblen ω i=i:=by
  constructor
  · intro H
    exact mark_self_fixed (isNormal_veblen ω) commonMarker_range (commonMarker_epsilon (markDepth_mark H)) H
  · intro H
    have mark:CommonMarker i:=(commonMarker_range i).2 ⟨i,H⟩
    exact (mark_self_iff_fixed (isNormal_veblen ω) commonMarker_range (commonMarker_epsilon mark)).2 H

theorem finitePeriod_formula (L:O) (r:ℕ):
    finitePeriod L r=L*(ω^((r+1:ℕ):O)+(r+1:ℕ)):=by
  induction r with
  | zero=>simp [finitePeriod,mul_add]
  | succ r ih=>
    have nω:((r+1:ℕ):O)≤ω^((r+1:ℕ):O):=
      (natCast_lt_omega0 _).le.trans (by
        have h:(1:O)≤((r+1:ℕ):O):=by exact_mod_cast (Nat.succ_pos r)
        simpa using (isNormal_opow one_lt_omega0).monotone h)
    let X:O:=ω^((r+1:ℕ):O)
    have low:X≤X+((r+1:ℕ):O):=le_self_add
    have high:X+((r+1:ℕ):O)≤X*2:=by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one];exact (add_le_add_iff_left _).2 nω
    have eq:(X+((r+1:ℕ):O))*ω=X*ω:=by
      refine le_antisymm ?_ (mul_le_mul_left low _)
      have h:=mul_le_mul_left high ω
      rwa [mul_assoc,show (2:O)*ω=ω from by simpa using (natCast_mul_omega0 (n:=2) (by decide))] at h
    rw [finitePeriod,ForkPeriod.nextCap,ih,mul_assoc,eq,←opow_add_one,←Nat.cast_succ,←mul_add]

theorem limitRoot_formula (L:O):limitRoot L=L*ω^ω:=by
  have cofinal:(⨆ r:ℕ, (ω:O)^((r+1:ℕ):O))=ω^ω:=by
    have eq: (⨆ r:ℕ,((r+1:ℕ):O))=ω:=by
      refine le_antisymm (Ordinal.iSup_le fun r=>(natCast_lt_omega0 _).le) ?_
      rw [←iSup_natCast];exact Ordinal.iSup_le fun r=>(by exact_mod_cast Nat.le_succ r : (r:O)≤((r+1:ℕ):O)).trans (Ordinal.le_iSup _ r)
    calc
      (⨆ r:ℕ,(ω:O)^((r+1:ℕ):O))=ω^(⨆ r:ℕ,((r+1:ℕ):O)):=((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
      _=ω^ω:=congrArg (fun a:O=>ω^a) eq
  have low:∀ r:ℕ,L*ω^((r+1:ℕ):O)≤finitePeriod L r:=by
    intro r;rw [finitePeriod_formula,mul_add];exact le_self_add
  have high:∀ r:ℕ,finitePeriod L r≤L*ω^((r+2:ℕ):O):=by
    intro r
    rw [finitePeriod_formula]
    apply mul_le_mul_right
    have h:((r+1:ℕ):O)≤ω^((r+1:ℕ):O):=(natCast_lt_omega0 _).le.trans (by simpa using (isNormal_opow one_lt_omega0).monotone (by exact_mod_cast Nat.succ_pos r : (1:O)≤((r+1:ℕ):O)))
    let X:O:=ω^((r+1:ℕ):O)
    have e:ω^((r+2:ℕ):O)=X*ω:=by rw [show (r+2:ℕ)=r+1+1 by omega,Nat.cast_succ,opow_add_one]
    have hn:X+X=X*((2:ℕ):O):=by rw [show (2:ℕ)=1+1 by decide,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact ((add_le_add_iff_left _).2 h).trans (by change X+X≤_;rw [hn,e];exact mul_le_mul_right (natCast_lt_omega0 2).le _)

  refine le_antisymm (Ordinal.iSup_le fun r=>(high r).trans (mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone (natCast_lt_omega0 _).le) L)) ?_
  rw [←cofinal,Ordinal.mul_iSup]
  exact Ordinal.iSup_le fun r=>(low r).trans (Ordinal.le_iSup _ r)

#print axioms commonMarker_self
#print axioms limitRoot_formula
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
