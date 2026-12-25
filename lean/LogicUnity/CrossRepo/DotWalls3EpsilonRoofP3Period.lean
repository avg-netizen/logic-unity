import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Anchor
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H P:O}

theorem P3Glued.down_period (B:Period R n L H P) (k:ℕ)
    (T:P3Glued R n q p D E x y z t) (ax:P*(k:O)≤x):
    P3Glued R n q p D E (x-P*(k:O)) (y-P*(k:O)) (z-P*(k:O)) (t-P*(k:O)):=by
  apply T.down B.base.hR B.base.hn ax
  intro a b Aa xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have le:a-P*(k:O)≤b-P*(k:O):=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using B.shift_mul k le j1 jn

/-- More targets than a period's universal roots can have:
the full signed demand must fit in a single period. -/
theorem Period.p3_inside_period (B:Period R n L H P)
    (absent:∀ x < P,R 1 x P→¬HasP3 R x) (T:P3Glued R n q p D E x y z t) (xQ:x < P*ω):
    ∃ x' y' z' t',t'< P∧P3Glued R n q p D E x' y' z' t' := by
  have xt:=(T.bounds.1.trans T.bounds.2.1).trans_le T.bounds.2.2
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a < P:=Ordinal.mod_lt _ B.pos.ne'
  have e:P*(k:O)+a=x:=decomp
  let A:=P*(k:O)
  have Ax:A≤x:=e ▸ le_self_add
  have tP:t < P*((k+1:ℕ):O):=by
    by_contra! no
    have xp:x < P*((k+1:ℕ):O):=by rw [←e,mul_succ_right];exact (add_lt_add_iff_left _).2 al
    have reach:=(rowsN_laws1 B.base.hR B.base.n1).between T.2.2 xp.le no
    have rel:R 1 a P:=(B.shift_mul k al.le le_rfl B.base.n1).1 (by rw [e,←mul_succ_right P k];exact reach)
    exact absent a al rel (B.down_p3 k (e.symm ▸ T.p3))
  have U:=T.down_period B k Ax
  have tp:t-A < P:=(add_lt_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←mul_succ_right P k];exact tP)
  exact ⟨_,_,_,_,tp,U⟩


#print axioms Period.p3_inside_period
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
