import LogicUnity.CrossRepo.DotWalls3EpsilonRoofManyAnchor
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p m:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}

theorem manyGlue_inside_base (B:Base R n L) {s:O} (sL:s<L) (mp:0<m)
    (T:ManyGlued R n q p D E m x z t) (lx:L≤x) (tt:t≤L*ω+L+s):
    ∃ x' z' t',t'<L∧ManyGlued R n q p D E m x' z' t' := by
  obtain ⟨xz,zt⟩:=T.bounds
  have xt: x<t:=xz.trans_le zt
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
        exact no_root_two_global B m (by change A<z;rw [eq];exact xz) (by change R 2 A z;rw [eq];exact T.1.two)
      have tJ:t<J:=by
        by_contra! no
        have h:R 1 (A+a) J:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xJ.le no
        exact a0.ne' ((Base.finite_block_next_type B m fit le_rfl B.n1).mp h).1
      have AJ:J=A+L:=mul_succ_right L (m+1)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←AJ])
      refine ⟨x-A,z-A,t-A,tL,ManyGlued.down B.hR B.hn T Ax ?_⟩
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
        have only:∀ y,x<y→R 2 x y→∃ k:ℕ,0<k∧y=x+L*(k:O):=by
          intro y xy rel
          have yl:A<y:=eq ▸ xy
          obtain ⟨b,eb⟩:=exists_add_of_le yl.le
          have bp:0<b:=by simpa [eb] using yl
          have bb:b=L:=by
            rcases lt_trichotomy b L with low|e|high
            · exact False.elim (B.no_short b bp low (by change R 2 A (A+b);rw [←eb,eq];exact rel))
            · exact e
            · exact False.elim (no_second_top_target B ((add_lt_add_iff_left _).2 high) (by change R 2 A (A+b);rw [←eb,eq];exact rel))
          exact ⟨1,by decide,by rw [eb,bb,eq];simp⟩
        have low:=T.1.final_lower B.pos only
        have zy:z≤cap:=by
          by_contra! high
          exact no_second_top_target B high (by change R 2 A z;rw [eq];exact T.1.two)
        have lt:cap<x+L*((m+1:ℕ):O):=by
          rw [←eq]
          have h:(1:O)<((m+1:ℕ):O):=by exact_mod_cast (show 1<m+1 by omega)
          exact (add_lt_add_iff_left _).2 (by simpa using (mul_lt_mul_iff_right₀ B.pos).2 h)
        exact lt.not_ge (low.trans zy)
      have tc:t<cap:=by
        by_contra! no
        exact Base.after_root_cap_type B ap fit le_rfl B.n1
          (eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xcap.le no)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le)])
      refine ⟨x-A,z-A,t-A,tL,ManyGlued.down B.hR B.hn T Ax ?_⟩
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
    refine ⟨x-cap,z-cap,t-cap,tlim.trans_lt sL,ManyGlued.down B.hR B.hn T cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-cap≤b-cap:=(add_le_add_iff_left cap).1 (by rwa [ea,eb])
    have Q:=global_postcap_shift B le j1 jn
    change R j (cap+(a-cap)) (cap+(b-cap)) ↔ R j (a-cap) (b-cap) at Q
    simpa only [ea,eb] using Q


theorem manyGlue_base_all (B:Base R n L) {s:O} (sL:s<L) (mp:0<m)
    (T:ManyGlued R n q p D E m x z t) (tt:t≤L*ω+L+s):
    ∃ x' z' t',t'<L∧ManyGlued R n q p D E m x' z' t' := by
  rcases lt_or_ge t L with low|high
  · exact ⟨x,z,t,low,T⟩
  · have lx:L≤x:=by
      by_contra! low
      exact B.m x low ((rowsN_laws1 B.hR B.n1).between T.2.2 low.le high)
    exact manyGlue_inside_base B sL mp T lx tt

#print axioms manyGlue_base_all
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
