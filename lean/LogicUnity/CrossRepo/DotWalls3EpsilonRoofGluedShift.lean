import LogicUnity.CrossRepo.DotWalls3EpsilonRoofGluedDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z A L:O}

theorem Glued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Glued R n q p D E x y z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))) :
    Glued R n q p D E (x-A) (y-A) (z-A) := by
  obtain ⟨⟨two,w,sat,xw,wy⟩,⟨u,us,uy,uz⟩,one⟩:=T
  have wl:∀ i,x<w i:=fun i=>xw.trans_le (sat.1.monotone (Fin.zero_le _))
  have wu:∀ i,w i<y:=fun i=>(sat.1.monotone (Fin.le_last _)).trans_lt wy
  have ul:∀ i,y≤u i:=fun i=>uy ▸ us.1.monotone (Fin.zero_le _)
  have uu:∀ i,u i≤z:=fun i=>uz ▸ us.1.monotone (Fin.le_last _)
  have xy:x<y:=(wl 0).trans (wu 0)
  have yz:y≤z:=(ul (Fin.last p)).trans (uu (Fin.last p))
  have xz:=xy.trans_le yz
  have ex:A+(x-A)=x:=Ordinal.add_sub_cancel_of_le ax
  have ey:A+(y-A)=y:=Ordinal.add_sub_cancel_of_le (ax.trans xy.le)
  have ew:∀ i,A+(w i-A)=w i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans (wl i).le)
  have eu:∀ i,A+(u i-A)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans (xy.le.trans (ul i)))
  refine ⟨⟨(shift x y ax le_rfl xy.le yz 2 (by decide) hn).1 two,
    fun i=>w i-A,⟨?_,?_⟩,?_,?_⟩,⟨fun i=>u i-A,⟨?_,?_⟩,congrArg (fun t=>t-A) uy,congrArg (fun t=>t-A) uz⟩,
    (shift x z ax le_rfl xz.le le_rfl 1 le_rfl (by omega)).1 one⟩
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [ew];exact sat.1 ij)
  · intro i j r d
    have rel:=sat.2 i j r d
    exact (shift _ _ (ax.trans (wl i).le) (wl i).le (rowsN_le hR (by omega) rel) ((wu j).le.trans yz) _ (by omega) (by omega)).1 rel
  · exact (add_lt_add_iff_left A).1 (by rwa [ex,ew])
  · exact (add_lt_add_iff_left A).1 (by rwa [ew,ey])
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [eu];exact us.1 ij)
  · intro i j r d
    have rel:=us.2 i j r d
    exact (shift _ _ (ax.trans (xy.le.trans (ul i))) (xy.le.trans (ul i)) (rowsN_le hR (by omega) rel)
      (uu j) _ (by omega) (by omega)).1 rel

theorem Glued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Glued R n q p D E x y z) (hw:Wall (R 1) A) (ax:A≤x):
    Glued R n q p D E (x-A) (y-A) (z-A) := by
  apply Glued.down hR hn T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem Glued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Glued R n q p D E x y z) (hm:Min1 (R 1) A) (ax:A<x):
    Glued R n q p D E (x-A) (y-A) (z-A) := by
  apply Glued.down hR hn T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

/-- If the glued tail demand needs more than s, an occurrence
inside the larger closed band with offset s must shift back
wholly into the base, including both demands. -/
theorem glued_inside_base (B:Base R n L) {s v:O} (sL:s<L) (sv:s<v)
    (min:IsPosMinOf R n p E v) (T:Glued R n q p D E x y z)
    (lx:L≤x) (zz:z≤L*ω+L+s):
    ∃ x' y' z',z'<L∧Glued R n q p D E x' y' z' := by
  have xy:=T.bounds.1
  have yz:=T.bounds.2
  let cap:=L*ω+L
  rcases lt_or_ge x cap with xcap|cx
  · obtain ⟨site,fit,eq⟩:=Site.site_of_point B lx xcap.le
    cases site with
    | finite k a =>
      change a<L at fit
      let A:=L*((k+1:ℕ):O)
      let H:=L*((k+2:ℕ):O)
      change A+a=x at eq
      have Ax:A≤x:=eq ▸ le_self_add
      have xH:x<H:=eq ▸ Site.fin_upper k fit
      have yH:y<H:=by by_contra! no;exact B.cut (k+2) x xH y no T.1.1
      have AH:H=A+L:=mul_succ_right L (k+1)
      have a0:0<a:=by
        by_contra! na
        have az:a=0:=le_antisymm na zero_le
        have xA:x=A:=by simpa [az] using eq.symm
        obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
        have bp:0<b:=by simpa [xA,eb] using xy
        have bL:b<L:=(add_lt_add_iff_left _).mp (by rw [←AH,←eb];exact yH)
        have h:R 2 A (A+b):=by rw [←eb,←xA];exact T.1.1
        exact (by omega:¬(2:ℕ)=1) ((Base.finite_block_root_type B k bp (bL.trans B.L_lt_top) (by decide) B.hn).mp h)
      have zH:z<H:=by
        by_contra! no
        have h:R 1 (A+a) H:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xH.le no
        exact a0.ne' ((Base.finite_block_next_type B k fit le_rfl B.n1).mp h).1
      have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.le.trans yz)),←AH])
      refine ⟨x-A,y-A,z-A,zL,Glued.down B.hR B.hn T Ax ?_⟩
      intro u v Au xu uv vz j j1 jn
      have eu:=Ordinal.add_sub_cancel_of_le Au
      have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
      have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
      have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
      have Q:=B.up (k+1) up le j1 jn
      change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
      simpa only [eu,ev] using Q
    | tail a =>
      change a<L at fit
      let A:=L*ω
      change A+a=x at eq
      have Ax:A≤x:=eq ▸ le_self_add
      rcases eq_zero_or_pos a with rfl|a0
      · exfalso
        have xA:x=A:=by simpa using eq.symm
        have ycap:y≤cap:=by
          by_contra! high
          obtain ⟨b,eb⟩:=exists_add_of_le high.le
          have bs:b≤s:=(add_le_add_iff_left _).1 (eb ▸ yz.trans zz)
          have bp:0<b:=by simpa [eb] using high
          exact no_rowTwo_past_cap B b bp (bs.trans_lt sL) (by change R 2 A (cap+b);rw [←eb,←xA];exact T.1.1)
        have yeq:y=cap:=by
          rcases ycap.lt_or_eq with low|h
          · obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
            have bp:0<b:=by simpa [xA,eb] using xy
            have bl:b<L:=(add_lt_add_iff_left _).1 (eb ▸ low)
            exact False.elim (B.no_short b bp bl (by change R 2 A (A+b);rw [←eb,←xA];exact T.1.1))
          · exact h
        obtain ⟨u,us,uy,uz⟩:=T.2.1
        have lu:∀ i,cap≤u i:=fun i=>yeq ▸ (uy ▸ us.1.monotone (Fin.zero_le _))
        have uu:∀ i,u i≤z:=fun i=>uz ▸ us.1.monotone (Fin.le_last _)
        have eu:∀ i,cap+(u i-cap)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (lu i)
        have lim:∀ i,u i-cap≤s:=fun i=>(add_le_add_iff_left cap).1 (by rw [eu];exact (uu i).trans zz)
        have st:SatPos R n p E (fun i=>u i-cap):=by
          refine ⟨fun i j ij=>(add_lt_add_iff_left cap).1 (by simp only [eu];exact us.1 ij),?_⟩
          intro i j r h
          have Rj:=us.2 i j r h
          have le:u i-cap≤u j-cap:=(add_le_add_iff_left cap).1 (by simp only [eu];exact rowsN_le B.hR (by omega) Rj)
          -- Row numbers are positive; instantiate the lower-bound parameter explicitly.
          have Q': R (r.val+1) (cap+(u i-cap)) (cap+(u j-cap)) ↔ R (r.val+1) (u i-cap) (u j-cap) :=
            postcap_shift B le ((lim j).trans sL.le) (by omega) (by omega)
          apply Q'.1
          simpa only [eu] using Rj
        exact sv.not_ge ((min.2 _ st).trans (lim (Fin.last p)))
      · have zcap:z<cap:=by
          by_contra! no
          exact Base.after_root_cap_type B a0 fit le_rfl B.n1
            (eq.symm ▸ ((rowsN_laws1 B.hR B.n1).between T.2.2 xcap.le no))
        have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.le.trans yz))])
        refine ⟨x-A,y-A,z-A,zL,Glued.down B.hR B.hn T Ax ?_⟩
        intro u v Au xu uv vz j j1 jn
        have eu:=Ordinal.add_sub_cancel_of_le Au
        have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
        have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
        have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
        have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vz.trans zcap.le)
        have Q:=B.shift_top up le vl j1 jn
        change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
        simpa only [eu,ev] using Q
    | cap => exact False.elim (xcap.ne eq.symm)
  · have zlim:z-cap≤s:=(add_le_add_iff_left cap).1 (by rw [Ordinal.add_sub_cancel_of_le (cx.trans (xy.le.trans yz))];exact zz)
    refine ⟨x-cap,y-cap,z-cap,zlim.trans_lt sL,Glued.down B.hR B.hn T cx ?_⟩
    intro a b ca xa ab bz j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-cap≤b-cap:=(add_le_add_iff_left cap).1 (by rwa [ea,eb])
    have bl:b-cap≤L:=(add_le_add_iff_left cap).1 (by rw [eb];exact bz.trans (zz.trans ((add_le_add_iff_left cap).2 sL.le)))
    have Q:=postcap_shift B le bl j1 jn
    change R j (cap+(a-cap)) (cap+(b-cap)) ↔ R j (a-cap) (b-cap) at Q
    simpa only [ea,eb] using Q

#print axioms Glued.down
#print axioms glued_inside_base
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
