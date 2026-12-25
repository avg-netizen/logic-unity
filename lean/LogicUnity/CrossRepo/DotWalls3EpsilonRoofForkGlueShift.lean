import LogicUnity.CrossRepo.DotWalls3EpsilonRoofForkGlueDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}

theorem ForkGlued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkGlued R n q p D E x y z t) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    ForkGlued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  obtain ⟨fork,⟨u,us,uz,ut⟩,one⟩:=T
  have ul:∀ i,z≤u i:=fun i=>uz ▸ us.1.monotone (Fin.zero_le _)
  have uu:∀ i,u i≤t:=fun i=>ut ▸ us.1.monotone (Fin.le_last _)
  have eu:∀ i,A+(u i-A)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans ((xy.trans yz).le.trans (ul i)))
  refine ⟨ForkNested.down hR hn fork ax (fun a b aa xa ab bz j j1 jn=>shift a b aa xa ab (bz.trans zt) j j1 jn),
    ⟨fun i=>u i-A,⟨?_,?_⟩,congrArg (fun a=>a-A) uz,congrArg (fun a=>a-A) ut⟩,
    (shift x t ax le_rfl (xy.le.trans (yz.le.trans zt)) le_rfl 1 le_rfl (by omega)).1 one⟩
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [eu];exact us.1 ij)
  · intro i j r d
    have rel:=us.2 i j r d
    have xu:x≤u i:=(xy.trans yz).le.trans (ul i)
    exact (shift _ _ (ax.trans xu) xu (rowsN_le hR (by omega) rel) (uu j) _ (by omega) (by omega)).1 rel

theorem ForkGlued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkGlued R n q p D E x y z t) (hw:Wall (R 1) A) (ax:A≤x):
    ForkGlued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  apply ForkGlued.down hR hn T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem ForkGlued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkGlued R n q p D E x y z t) (hm:Min1 (R 1) A) (ax:A<x):
    ForkGlued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  apply ForkGlued.down hR hn T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

/-- General no-fork descent through an ordinary first cap
including an arbitrary tail demand reached in row one. -/
theorem forkGlue_inside_base (B:Base R n L) {s:O} (sL:s<L)
    (T:ForkGlued R n q p D E x y z t) (lx:L≤x) (tt:t≤L*ω+L+s):
    ∃ x' y' z' t',t'<L∧ForkGlued R n q p D E x' y' z' t' := by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  have xt: x<t:=(xy.trans yz).trans_le zt
  let cap:=L*ω+L
  rcases lt_or_ge x cap with xcap|cx
  · obtain ⟨site,fit,eq⟩:=Site.site_of_point B lx xcap.le
    cases site with
    | finite m a =>
      change a<L at fit
      let A:=L*((m+1:ℕ):O)
      let J:=L*((m+2:ℕ):O)
      change A+a=x at eq
      have Ax:A≤x:=eq ▸ le_self_add
      have xJ:x<J:=eq ▸ Site.fin_upper m fit
      have a0:0<a:=by
        by_contra! na
        have az:a=0:=le_antisymm na zero_le
        rw [az,add_zero] at eq
        exact no_root_two_global B m (by change A<y;rw [eq];exact xy) (by change R 2 A y;rw [eq];exact T.1.1.1)
      have tJ:t<J:=by
        by_contra! no
        have h:R 1 (A+a) J:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xJ.le no
        exact a0.ne' ((Base.finite_block_next_type B m fit le_rfl B.n1).mp h).1
      have AJ:J=A+L:=mul_succ_right L (m+1)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←AJ])
      refine ⟨x-A,y-A,z-A,t-A,tL,ForkGlued.down B.hR B.hn T Ax ?_⟩
      intro u v Au xu uv vt j j1 jn
      have eu:=Ordinal.add_sub_cancel_of_le Au
      have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
      have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
      have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
      have Q:=B.up (m+1) up le j1 jn
      change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
      simpa only [eu,ev] using Q
    | tail a =>
      change a<L at fit
      let A:=L*ω
      change A+a=x at eq
      have Ax:A≤x:=eq ▸ le_self_add
      have ap:0<a:=by
        by_contra! no
        have az:a=0:=le_antisymm no zero_le
        rw [az,add_zero] at eq
        have zy:z≤cap:=by by_contra! high;exact no_second_top_target B high (by change R 2 A z;rw [eq];exact T.1.2.2)
        obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
        have bp:0<b:=by simpa [←eq,eb] using xy
        have bl:b<L:=(add_lt_add_iff_left _).1 (eb ▸ yz.trans_le zy)
        exact B.no_short b bp bl (by change R 2 A (A+b);rw [←eb,eq];exact T.1.1.1)
      have tc:t<cap:=by
        by_contra! no
        exact Base.after_root_cap_type B ap fit le_rfl B.n1
          (eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xcap.le no)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le)])
      refine ⟨x-A,y-A,z-A,t-A,tL,ForkGlued.down B.hR B.hn T Ax ?_⟩
      intro u v Au xu uv vt j j1 jn
      have eu:=Ordinal.add_sub_cancel_of_le Au
      have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
      have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ ap).trans_le (eq.symm ▸ xu))
      have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
      have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vt.trans tc.le)
      have Q:=B.shift_top up le vl j1 jn
      change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
      simpa only [eu,ev] using Q
    | cap=>exact False.elim (xcap.ne eq.symm)
  · have tlim:t-cap≤s:=(add_le_add_iff_left cap).1 (by rw [Ordinal.add_sub_cancel_of_le (cx.trans xt.le)];exact tt)
    refine ⟨x-cap,y-cap,z-cap,t-cap,tlim.trans_lt sL,ForkGlued.down B.hR B.hn T cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-cap≤b-cap:=(add_le_add_iff_left cap).1 (by rwa [ea,eb])
    have Q:=global_postcap_shift B le j1 jn
    change R j (cap+(a-cap)) (cap+(b-cap)) ↔ R j (a-cap) (b-cap) at Q
    simpa only [ea,eb] using Q

#print axioms ForkGlued.down
#print axioms forkGlue_inside_base
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
