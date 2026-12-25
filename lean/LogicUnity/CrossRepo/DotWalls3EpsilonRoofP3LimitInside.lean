import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Finite
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {L H x y z t s v:O}
namespace LimitPeriods
local notation "Q" => limitRoot L
local notation "M" => limitTarget L
local notation "C" => limitCap L

theorem p3_inside (B:LimitPeriods R n L H) (sL:s < L) (sv:s < v)
    (min:IsPosMinOf R n p E v) (T:P3Glued R n q p D E x y z t) (tt:t≤C+s):
    ∃ x' y' z' t',t'< L∧P3Glued R n q p D E x' y' z' t':=by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  have xt: x < t:=(xy.trans yz).trans_le zt
  rcases lt_trichotomy x Q with low|eq|high
  · obtain ⟨r,hr⟩:=B.cofinal low
    have tr:t < finitePeriod L r:=by
      by_contra! no
      have rel: R 1 x (finitePeriod L r):=(rowsN_laws1 B.base.hR B.base.n1).between T.2.2 hr.le no
      exact finite_period_no_p3 (fun j _=>B.all j) hr rel T.p3
    exact finite_period_p3_inside r (fun j _=>B.all j) B.base.pos T (by simpa using tr.le)
  · subst x
    have ym:y=M:=by
      rcases lt_trichotomy y M with low|eq|high
      · obtain ⟨a,ea⟩:=exists_add_of_le xy.le
        have ap:0 < a:=by simpa [ea] using xy
        have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
        obtain ⟨k,kp,ee⟩:=B.finite_targets_only ap al (ea ▸ T.1.1.1)
        have yk:y=Q+L*(k:O):=by rw [ea,ee]
        exact False.elim (B.cap_dead kp (yk ▸ yz) (yk ▸ T.1.2.2))
      · exact eq
      · exact False.elim (B.no_extra_target high T.1.1.1)
    have zc:z=C:=by
      have low:C≤z:=Order.add_one_le_of_lt (ym ▸ yz)
      have le:z≤C:=by
        by_contra! high
        exact B.M_sharp high (ym ▸ T.1.2.2)
      exact le_antisymm le low
    obtain ⟨u,us,uz,ut⟩:=T.2.1
    have lu:∀ i,C≤u i:=fun i=>by rw [←zc,←uz];exact us.1.monotone (Fin.zero_le _)
    have uu:∀ i,u i≤t:=fun i=>ut ▸ us.1.monotone (Fin.le_last _)
    have eu:∀ i,C+(u i-C)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (lu i)
    have lim:∀ i,u i-C≤s:=fun i=>(add_le_add_iff_left C).1 (by rw [eu];exact (uu i).trans tt)
    have sat:SatPos R n p E (fun i=>u i-C):=by
      refine ⟨fun i j ij=>(add_lt_add_iff_left C).1 (by simp only [eu];exact us.1 ij),?_⟩
      intro i j r h
      have rel:=us.2 i j r h
      have le:u i-C≤u j-C:=(add_le_add_iff_left C).1 (by simp only [eu];exact rowsN_le B.base.hR (by omega) rel)
      exact (B.global_shift le (by omega) (by omega)).1 (by simpa only [eu] using rel)
    exact False.elim (sv.not_ge ((min.2 _ sat).trans (lim (Fin.last p))))
  rcases lt_trichotomy x M with low|eq|high'
  · obtain ⟨a,ea⟩:=exists_add_of_le high.le
    have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
    obtain ⟨m,hm⟩:=lt_mul_nat al
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
    have ul:u.1 < m:=by
      rcases uf.1.lt_or_eq with low|eq
      · exact low
      · exact False.elim (not_lt_zero (uf.2.2 eq))
    let Z:=Q+L*(u.1:O)
    let Y:=Q+L*((u.1+1:ℕ):O)
    have ex:x=Z+u.2:=by rw [ea,←ue,MultiFrame.off,←add_assoc]
    have zx:Z≤x:=ex ▸ le_self_add
    have uL:u.2 < L:=uf.2.1 ul
    have xy':x < Y:=by rw [ex];change Z+u.2 < Q+L*((u.1+1:ℕ):O);rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 uL
    have ap:0 < u.2:=by
      rcases eq_zero_or_pos u.2 with e|p
      swap;exact p
      have up:0 < u.1:=by
        by_contra! no
        have z0:u.1=0:=by omega
        exact high.ne (by simp [ex,Z,e,z0])
      have eZ:x=Q+L*(u.1:O):=by simpa [e,Z] using ex
      exact False.elim (B.cap_dead up (eZ ▸ xt) (eZ ▸ T.2.2))
    have ty:t < Y:=by
      by_contra! no
      exact (B.builder (u.1+1)).closed_inner_no_reach (B.all_frames (u.1+1)) high xy'
        ((rowsN_laws1 B.base.hR B.base.n1).between T.2.2 xy'.le no)
    have tl:t-Z < L:=(add_lt_add_iff_left Z).1 (by
      rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le)]
      change t < Q+L*(u.1:O)+L
      rwa [add_assoc,←mul_succ_right])
    refine ⟨x-Z,y-Z,z-Z,t-Z,tl,T.down B.base.hR B.base.hn zx ?_⟩
    intro a b za xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le za
    have eb:=Ordinal.add_sub_cancel_of_le (za.trans ab)
    have aa:0 < a-Z:=(add_lt_add_iff_left Z).1 (by rw [add_zero,ea];exact (ex ▸ lt_add_of_pos_right Z ap).trans_le xa)
    have le:a-Z≤b-Z:=(add_le_add_iff_left Z).1 (by rwa [ea,eb])
    have bl:b-Z≤L:=(add_le_add_iff_left Z).1 (by rw [eb];change b≤Q+L*(u.1:O)+L;rw [add_assoc,←mul_succ_right];exact bt.trans ty.le)
    have sh:=(B.all_frames (u.1+1)).shift u.1 (by omega) (a-Z) (b-Z) le bl (Or.inr aa) j j1 jn
    change R j (Z+(a-Z)) (Z+(b-Z))↔_ at sh
    simpa only [ea,eb] using sh
  · subst x
    have cy:C≤y:=Order.add_one_le_of_lt xy
    have strict:C < y:=by
      refine lt_of_le_of_ne cy fun eq=>?_
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn le_rfl B.base.hn xy T.1.1.1
      rw [←eq] at lim
      exact Order.not_isSuccLimit_succ M (by simpa [limitCap,Order.succ_eq_add_one] using lim)
    exact False.elim (B.M_sharp strict (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T.1.1.1))
  have cx:C≤x:=Order.add_one_le_of_lt high'
  have tl:t-C < L:=((add_le_add_iff_left C).1 (by rw [Ordinal.add_sub_cancel_of_le (cx.trans xt.le)];exact tt)).trans_lt sL
  refine ⟨x-C,y-C,z-C,t-C,tl,T.down B.base.hR B.base.hn cx ?_⟩
  intro a b ca xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le ca
  have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
  have le:a-C≤b-C:=(add_le_add_iff_left C).1 (by rwa [ea,eb])
  have sh:R j (C+(a-C)) (C+(b-C))↔R j (a-C) (b-C):=B.global_shift le j1 jn
  simpa only [ea,eb] using sh

#print axioms p3_inside
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
