import LogicUnity.CrossRepo.DotWalls3EpsilonRoofForkGlueShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω
local notation "Fcap" => Q+L+L

theorem Q_targets_only (B:LongBase R n L H) {y:O} (qy:Q<y) (T:R 2 Q y):
    y=Q+L∨y=Fcap := by
  rcases lt_trichotomy y (Q+L) with low|eq|high
  · obtain ⟨a,rfl⟩:=exists_add_of_le qy.le
    exact False.elim (no_short_second B a (by simpa using qy) ((add_lt_add_iff_left _).1 low) T)
  · exact .inl eq
  rcases lt_trichotomy y Fcap with low|eq|high'
  · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    exact False.elim (no_short_after_second B a (by simpa using high) ((add_lt_add_iff_left _).1 low) T)
  · exact .inr eq
  · exact False.elim (no_third_target_Q B high' T)

theorem ForkGlued.down_period (B:LongBase R n L H) (m:ℕ)
    (T:ForkGlued R n q p D E x y z t) (ax:P*(m:O)≤x):
    ForkGlued R n q p D E (x-P*(m:O)) (y-P*(m:O)) (z-P*(m:O)) (t-P*(m:O)) := by
  apply ForkGlued.down B.base.hR B.base.hn T ax
  intro a b Aa xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have le:a-P*(m:O)≤b-P*(m:O):=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using cap_shift_mul B.base m le j1 jn

/-- The initial finite period stack cannot contain a long
fork source reaching beyond its own period. The whole
glued demand therefore shifts down, including its tail. -/
theorem forkGlue_inside_period (B:LongBase R n L H)
    (T:ForkGlued R n q p D E x y z t) (xQ:x<Q):
    ∃ x' y' z' t',t'<L∧ForkGlued R n q p D E x' y' z' t' := by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  have xt: x<t:=(xy.trans yz).trans_le zt
  obtain ⟨m,hm⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hm] at decomp
  let a:=x%P
  have al:a<P:=Ordinal.mod_lt _ B.pos.ne'
  have e:P*(m:O)+a=x:=decomp
  let A:=P*(m:O)
  have Ax:A≤x:=e ▸ le_self_add
  have tP:t<P*((m+1:ℕ):O):=by
    by_contra! no
    have xp:x<P*((m+1:ℕ):O):=by rw [←e,mul_succ_right];exact (add_lt_add_iff_left _).2 al
    have reach:= (rowsN_laws1 B.base.hR B.base.n1).between T.2.2 xp.le no
    have rel: R 1 a P:=(cap_shift_mul B.base m al.le le_rfl B.base.n1).1 (by rw [e,←mul_succ_right P m];exact reach)
    obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
    obtain ⟨c,ec⟩:=exists_add_of_le (Ax.trans (xy.trans yz).le)
    have ab:a<b:=(add_lt_add_iff_left A).1 (by rwa [show A+a=x from e,←eb])
    have bc:b<c:=(add_lt_add_iff_left A).1 (by rwa [←eb,←ec])
    have t1:R 2 a b:=(cap_shift_mul B.base m ab.le (by decide) B.base.hn).1 (by rw [e,←eb];exact T.1.1.1)
    have t2:R 2 a c:=(cap_shift_mul B.base m (ab.trans bc).le (by decide) B.base.hn).1 (by rw [e,←ec];exact T.1.2.2)
    exact period_fork_impossible B.base al rel ab bc t1 t2
  have U:=ForkGlued.down_period B m T Ax
  have tp:t-A<P:=(add_lt_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←mul_succ_right P m];exact tP)
  rcases lt_or_ge (t-A) L with low|high
  · exact ⟨_,_,_,_,low,U⟩
  · have lx:L≤x-A:=by
      by_contra! low
      exact B.base.m _ low ((rowsN_laws1 B.base.hR B.base.n1).between U.2.2 low.le high)
    exact forkGlue_inside_base B.base (s:=0) B.base.pos U lx (by simpa using tp.le)

/-- At a shorter zeta-derivative roof, a fork whose glued
tail demand needs strictly more than s must descend into
the base. Unlike the previous ordinary-cap exclusion,
the two target locations are now both permitted, but a
third is impossible and the tail must fit. -/
theorem forkGlue_inside_long (B:LongBase R n L H) {s v:O} (sL:s<L) (sv:s<v)
    (min:IsPosMinOf R n p E v) (T:ForkGlued R n q p D E x y z t)
    (tt:t≤Fcap+s):∃ x' y' z' t',t'<L∧ForkGlued R n q p D E x' y' z' t' := by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  have xt: x<t:=(xy.trans yz).trans_le zt
  rcases lt_trichotomy x Q with xQ|eq|high
  · exact forkGlue_inside_period B T xQ
  · subst x
    rcases Q_targets_only B xy T.1.1.1 with y1|y2
    · rcases Q_targets_only B (xy.trans yz) T.1.2.2 with z1|z2
      · exact False.elim (yz.ne (y1.trans z1.symm))
      obtain ⟨u,us,uz,ut⟩:=T.2.1
      let A:=Fcap
      have lu:∀ i,A≤u i:=fun i=>by change Fcap≤u i;rw [←z2,←uz];exact us.1.monotone (Fin.zero_le _)
      have uu:∀ i,u i≤t:=fun i=>ut ▸ us.1.monotone (Fin.le_last _)
      have eu:∀ i,A+(u i-A)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (lu i)
      have lim:∀ i,u i-A≤s:=fun i=>(add_le_add_iff_left A).1 (by rw [eu];exact (uu i).trans tt)
      have st:SatPos R n p E (fun i=>u i-A):=by
        refine ⟨fun i j ij=>(add_lt_add_iff_left A).1 (by simp only [eu];exact us.1 ij),?_⟩
        intro i j r h
        have rel:=us.2 i j r h
        have le:u i-A≤u j-A:=(add_le_add_iff_left A).1 (by simp only [eu];exact rowsN_le B.base.hR (by omega) rel)
        have Q':R (r.val+1) (A+(u i-A)) (A+(u j-A)) ↔ R (r.val+1) (u i-A) (u j-A):=
          global_postfork_shift B le (by omega) (by omega)
        exact Q'.1 (by simpa only [eu] using rel)
      exact False.elim (sv.not_ge ((min.2 _ st).trans (lim (Fin.last p))))
    · exact False.elim (no_third_target_Q B (y2 ▸ yz) T.1.2.2)
  rcases lt_trichotomy x (Q+L) with low|eq|high'
  · let A:=Q
    have tc:t<Q+L:=by
      by_contra! no
      obtain ⟨a,ea⟩:=exists_add_of_le high.le
      have ap:0<a:=by simpa [ea] using high
      have al:a<L:=(add_lt_add_iff_left _).1 (ea ▸ low)
      exact no_second_inner_to_cap B ap al le_rfl B.base.n1
        (ea ▸ (rowsN_laws1 B.base.hR B.base.n1).between T.2.2 low.le no)
    have tl:t-A<L:=(add_lt_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (high.le.trans xt.le)];exact tc)
    refine ⟨x-A,y-A,z-A,t-A,tl,ForkGlued.down B.base.hR B.base.hn T high.le ?_⟩
    intro u v Au xu uv vt j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact high.trans_le xu)
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vt.trans tc.le)
    have h:=shift_second B up le vl j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at h
    simpa only [eu,ev] using h
  · subst x
    exact False.elim (second_cap_no_successor B ((rowsN_laws1 B.base.hR B.base.n1).between T.2.2 le_self_add (Order.add_one_le_of_lt xt)))
  rcases lt_or_ge x Fcap with low|high''
  · let A:=Q+L
    have tc:t<Fcap:=by
      by_contra! no
      obtain ⟨a,ea⟩:=exists_add_of_le high'.le
      have ap:0<a:=by simpa [ea] using high'
      have al:a<L:=(add_lt_add_iff_left _).1 (ea ▸ low)
      exact B.base.m a al ((shift_after_second B al.le le_rfl le_rfl B.base.n1).1
        (ea ▸ (rowsN_laws1 B.base.hR B.base.n1).between T.2.2 low.le no))
    have tl:t-A<L:=(add_lt_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (high'.le.trans xt.le)];exact tc)
    refine ⟨x-A,y-A,z-A,t-A,tl,ForkGlued.down B.base.hR B.base.hn T high'.le ?_⟩
    intro u v Au xu uv vt j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vt.trans tc.le)
    have h:=shift_after_second B le vl j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at h
    simpa only [eu,ev] using h
  · let A:=Fcap
    have tl:t-A≤s:=(add_le_add_iff_left A).1 (by rw [Ordinal.add_sub_cancel_of_le (high''.trans xt.le)];exact tt)
    refine ⟨x-A,y-A,z-A,t-A,tl.trans_lt sL,ForkGlued.down B.base.hR B.base.hn T high'' ?_⟩
    intro u v Au xu uv vt j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have h:=global_postfork_shift B le j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at h
    simpa only [eu,ev] using h

#print axioms forkGlue_inside_period
#print axioms forkGlue_inside_long
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
