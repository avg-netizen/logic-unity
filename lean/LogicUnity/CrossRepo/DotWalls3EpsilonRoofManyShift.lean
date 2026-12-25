import LogicUnity.CrossRepo.DotWalls3EpsilonRoofManyDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x z t A L H P:O}

theorem satPos_down (hR:presents (·≤n) false R) {k:ℕ} {F:PosDemand n k} {u:Fin (k+1)→O}
    (sat:SatPos R n k F u) (ax:A≤x) (lo:∀ i,x≤u i) (hi:∀ i,u i≤t)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    SatPos R n k F (fun i=>u i-A):=by
  have eu:∀ i,A+(u i-A)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans (lo i))
  refine ⟨fun i j ij=>(add_lt_add_iff_left A).1 (by simp only [eu];exact sat.1 ij),?_⟩
  intro i j r d
  have rel:=sat.2 i j r d
  exact (shift _ _ (ax.trans (lo i)) (lo i) (rowsN_le hR (by omega) rel) (hi j) _ (by omega) (by omega)).1 rel

theorem ManyNested.down (hR:presents (·≤n) false R) (hn:2≤n) (T:ManyNested R n q D m x z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    ManyNested R n q D m (x-A) (z-A):=by
  obtain ⟨u,us,ux,uz⟩:=manyTuple_sat hn T
  have sat:=satPos_down hR us ax (fun i=>ux ▸ us.1.monotone (Fin.zero_le i))
    (fun i=>uz ▸ us.1.monotone (Fin.le_last i)) shift
  have V:=manyTuple_decode hn sat
  simpa only [ux,uz] using V

theorem ManyGlued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ManyGlued R n q p D E m x z t) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    ManyGlued R n q p D E m (x-A) (z-A) (t-A):=by
  obtain ⟨xz,zt⟩:=T.bounds
  obtain ⟨fork,⟨u,us,uz,ut⟩,one⟩:=T
  refine ⟨fork.down hR hn ax (fun a b Aa xa ab bz j j1 jn=>shift a b Aa xa ab (bz.trans zt) j j1 jn),
    ⟨fun i=>u i-A,?_,congrArg (fun a=>a-A) uz,congrArg (fun a=>a-A) ut⟩,
    (shift x t ax le_rfl (xz.le.trans zt) le_rfl 1 le_rfl (by omega)).1 one⟩
  exact satPos_down hR us ax (fun i=>xz.le.trans (uz ▸ us.1.monotone (Fin.zero_le i)))
    (fun i=>ut ▸ us.1.monotone (Fin.le_last i)) shift

theorem ManyGlued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ManyGlued R n q p D E m x z t) (hw:Wall (R 1) A) (ax:A≤x):
    ManyGlued R n q p D E m (x-A) (z-A) (t-A):=by
  apply T.down hR hn ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq:a-A≤b-A:=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem ManyGlued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ManyGlued R n q p D E m x z t) (hm:Min1 (R 1) A) (ax:A < x):
    ManyGlued R n q p D E m (x-A) (z-A) (t-A):=by
  apply T.down hR hn ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq:a-A≤b-A:=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  have ap:0 < a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

theorem ManyGlued.down_period (B:Period R n L H P) (k:ℕ)
    (T:ManyGlued R n q p D E m x z t) (ax:P*(k:O)≤x):
    ManyGlued R n q p D E m (x-P*(k:O)) (z-P*(k:O)) (t-P*(k:O)):=by
  apply T.down B.base.hR B.base.hn ax
  intro a b Aa xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have le:a-P*(k:O)≤b-P*(k:O):=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using B.shift_mul k le j1 jn

/-- More targets than a period's universal roots can have:
the full signed demand must fit in a single period. -/
theorem ForkPeriod.many_inside_period (B:ForkPeriod R n L H P l)
    (count:l+1≤m+1) (T:ManyGlued R n q p D E m x z t) (xQ:x < P*ω):
    ∃ x' z' t',t'< P∧ManyGlued R n q p D E m x' z' t' := by
  have xt:=T.bounds.1.trans_le T.bounds.2
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a < P:=Ordinal.mod_lt _ B.period.pos.ne'
  have e:P*(k:O)+a=x:=decomp
  let A:=P*(k:O)
  have Ax:A≤x:=e ▸ le_self_add
  have tP:t < P*((k+1:ℕ):O):=by
    by_contra! no
    have xp:x < P*((k+1:ℕ):O):=by rw [←e,mul_succ_right];exact (add_lt_add_iff_left _).2 al
    have reach:=(rowsN_laws1 B.period.base.hR B.period.base.n1).between T.2.2 xp.le no
    have rel:R 1 a P:=(B.period.shift_mul k al.le le_rfl B.period.base.n1).1 (by rw [e,←mul_succ_right P k];exact reach)
    have fork:=ForkAt.down_period B.period k (e.symm ▸ T.1.fork)
    exact B.count a al rel (ForkAt.mono count fork)
  have U:=T.down_period B.period k Ax
  have tp:t-A < P:=(add_lt_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←mul_succ_right P k];exact tP)
  exact ⟨_,_,_,tp,U⟩

#print axioms ManyGlued.down
#print axioms ManyGlued.shift_wall
#print axioms ManyGlued.shift_min
#print axioms ForkPeriod.many_inside_period
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
