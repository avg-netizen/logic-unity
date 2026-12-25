import LogicUnity.CrossRepo.DotWalls3EpsilonRoofForkDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {x y z A L:O}

theorem ForkNested.toContinued (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkNested R n q D x y z):Continued R n q D x y z:=
  ⟨T.1,T.2.1,rowsN_mono hR le_rfl (by decide) hn T.2.2⟩

theorem ForkNested.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkNested R n q D x y z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    ForkNested R n q D (x-A) (y-A) (z-A):=by
  have C:=T.toContinued hR hn
  have U:=Continued.down hR hn C ax shift
  exact ⟨U.1,U.2.1,(shift x z ax le_rfl (C.bounds.1.trans C.bounds.2).le le_rfl 2 (by decide) hn).1 T.2.2⟩
theorem ForkNested.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkNested R n q D x y z) (hw:Wall (R 1) A) (ax:A≤x):
    ForkNested R n q D (x-A) (y-A) (z-A) := by
  apply ForkNested.down hR hn T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem ForkNested.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:ForkNested R n q D x y z) (hm:Min1 (R 1) A) (ax:A<x):
    ForkNested R n q D (x-A) (y-A) (z-A) := by
  apply ForkNested.down hR hn T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

theorem fork_inside_base (B:Base R n L) {s:O} (sL:s<L)
    (T:ForkNested R n q D x y z)
    (lx:L≤x) (zz:z≤L*ω+L+s):
    ∃ x' y' z',z'<L∧ForkNested R n q D x' y' z' := by
  have C:=T.toContinued B.hR B.hn
  have xy:=C.bounds.1
  have yz:=C.bounds.2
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
        have h:R 1 (A+a) H:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between C.2.2 xH.le no
        exact a0.ne' ((Base.finite_block_next_type B k fit le_rfl B.n1).mp h).1
      have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.le.trans yz.le)),←AH])
      refine ⟨x-A,y-A,z-A,zL,ForkNested.down B.hR B.hn T Ax ?_⟩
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
        have zy:z≤cap:=by
          by_contra! high
          exact no_second_top_target B high (by change R 2 A z;rw [←xA];exact T.2.2)
        obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
        have bp:0<b:=by simpa [xA,eb] using xy
        have bl:b<L:=(add_lt_add_iff_left _).1 (eb ▸ yz.trans_le zy)
        exact B.no_short b bp bl (by change R 2 A (A+b);rw [←eb,←xA];exact T.1.1)
      · have zcap:z<cap:=by
          by_contra! no
          exact Base.after_root_cap_type B a0 fit le_rfl B.n1
            (eq.symm ▸ ((rowsN_laws1 B.hR B.n1).between C.2.2 xcap.le no))
        have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.le.trans yz.le))])
        refine ⟨x-A,y-A,z-A,zL,ForkNested.down B.hR B.hn T Ax ?_⟩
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
  · have zlim:z-cap≤s:=(add_le_add_iff_left cap).1 (by rw [Ordinal.add_sub_cancel_of_le (cx.trans (xy.le.trans yz.le))];exact zz)
    refine ⟨x-cap,y-cap,z-cap,zlim.trans_lt sL,ForkNested.down B.hR B.hn T cx ?_⟩
    intro a b ca xa ab bz j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-cap≤b-cap:=(add_le_add_iff_left cap).1 (by rwa [ea,eb])
    have bl:b-cap≤L:=(add_le_add_iff_left cap).1 (by rw [eb];exact bz.trans (zz.trans ((add_le_add_iff_left cap).2 sL.le)))
    have Q:=postcap_shift B le bl j1 jn
    change R j (cap+(a-cap)) (cap+(b-cap)) ↔ R j (a-cap) (b-cap) at Q
    simpa only [ea,eb] using Q


#print axioms ForkNested.down
#print axioms fork_inside_base
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
