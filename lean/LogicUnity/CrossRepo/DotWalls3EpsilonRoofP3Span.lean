import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostDemandShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}

/-- The common signed-descent interface for all finite
positive demands containing a P3 at the first coordinate.
Every coordinate, including the terminal demand, must stay
between the source and final point. -/
structure P3Span (R:Rows) (n:ℕ) (G:O→O→Prop):Prop where
  span:∀ {x t},G x t→x<t∧R 1 x t
  p3:∀ {x t},G x t→HasP3 R x
  down:∀ {x t A},G x t→A≤x→
    (∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A)))→G (x-A) (t-A)
variable {G:O→O→Prop}
theorem PostGlued.as_span (hR:presents (·≤n) false R) (hn:2≤n) (m:ℕ):
    P3Span R n (fun x t=>∃ z,PostGlued R n q p D E m x z t):=by
  refine ⟨?_,?_,?_⟩
  · rintro x t ⟨z,T⟩;exact ⟨T.bounds.1.trans_le T.bounds.2,T.2.2⟩
  · rintro x t ⟨z,T⟩;exact T.1.p3
  · rintro x t A ⟨z,T⟩ ax shift
    exact ⟨z-A,T.down hR hn ax shift⟩

theorem P3Span.base_inside (S:P3Span R n G) (B:Base R n L) {s:O} (sL:s<L)
    (T:G x t) (lx:L≤x) (tt:t≤L*ω+L+s):
    ∃ x' t',t'<L∧G x' t' := by
  obtain ⟨xt,row⟩:=S.span T
  obtain ⟨y,z,xy,yz,two,one⟩:=S.p3 T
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
        exact no_root_two_global B m (by change A<y;rw [eq];exact xy) (by change R 2 A y;rw [eq];exact two)
      have tJ:t<J:=by
        by_contra! no
        have h:R 1 (A+a) J:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between row xJ.le no
        exact a0.ne' ((Base.finite_block_next_type B m fit le_rfl B.n1).mp h).1
      have AJ:J=A+L:=mul_succ_right L (m+1)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le),←AJ])
      refine ⟨x-A,t-A,tL,S.down T Ax ?_⟩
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
        have yc:y=cap:=by
          rcases lt_trichotomy y cap with low|e|high
          · obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
            have bp:0<b:=by simpa [←eq,eb] using xy
            have bl:b<L:=(add_lt_add_iff_left _).1 (eb ▸ low)
            exact False.elim (B.no_short b bp bl (by change R 2 A (A+b);rw [←eb,eq];exact two))
          · exact e
          · exact False.elim (no_second_top_target B high (by change R 2 A y;rw [eq];exact two))
        have cy:y=L*ω+L:=yc
        exact cap_no_successor B ((rowsN_laws1 B.hR B.n1).between (cy ▸ one) le_self_add (Order.add_one_le_of_lt (cy ▸ yz)))
      have tc:t<cap:=by
        by_contra! no
        exact Base.after_root_cap_type B ap fit le_rfl B.n1
          (eq.symm ▸ (rowsN_laws1 B.hR B.n1).between row xcap.le no)
      have tL:t-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans xt.le)])
      refine ⟨x-A,t-A,tL,S.down T Ax ?_⟩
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
    refine ⟨x-cap,t-cap,tlim.trans_lt sL,S.down T cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-cap≤b-cap:=(add_le_add_iff_left cap).1 (by rwa [ea,eb])
    have Q:=global_postcap_shift B le j1 jn
    change R j (cap+(a-cap)) (cap+(b-cap)) ↔ R j (a-cap) (b-cap) at Q
    simpa only [ea,eb] using Q


theorem P3Span.base_all (S:P3Span R n G) (B:Base R n L) {s:O} (sL:s<L)
    (T:G x t) (tt:t≤L*ω+L+s):
    ∃ x' t',t'<L∧G x' t' := by
  rcases lt_or_ge t L with low|high
  · exact ⟨x,t,low,T⟩
  · have lx:L≤x:=by
      by_contra! low
      exact B.m x low ((rowsN_laws1 B.hR B.n1).between (S.span T).2 low.le high)
    exact S.base_inside B sL T lx tt

theorem P3Span.anchor_inside (S:P3Span R n G) (B:Base R n L) (F:FullAnchor R n L H A l)
    (lp:0<l) {s:O} (sL:s<L)
    (T:G x t) (ax:A≤x) (tt:t≤A+L*(l:O)+s):
    ∃ x' t',t'<L∧G x' t' := by
  obtain ⟨xt,row⟩:=S.span T
  let C:=A+L*(l:O)
  rcases ax.lt_or_eq with high|eq
  swap
  · subst x;exact False.elim (F.no_p3 B (S.p3 T))
  rcases lt_or_ge x C with xc|cx
  · obtain ⟨a,ea⟩:=exists_add_of_le high.le
    have al:a < L*(l:O):=(add_lt_add_iff_left _).1 (ea ▸ xc)
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.pos (d:=0) (by simpa using al)
    have ul:u.1 < l:=by
      rcases uf.1.lt_or_eq with low|eq
      · exact low
      · exact False.elim (not_lt_zero (uf.2.2 eq))
    let Z:=A+L*(u.1:O)
    let Y:=A+L*((u.1+1:ℕ):O)
    have ex:x=Z+u.2:=by rw [ea,←ue,MultiFrame.off,←add_assoc]
    have zx:Z≤x:=ex ▸ le_self_add
    have uL:u.2 < L:=uf.2.1 ul
    have xy:x < Y:=by rw [ex];change Z+u.2 < A+L*((u.1+1:ℕ):O);rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 uL
    have ap:0 < u.2:=by
      rcases eq_zero_or_pos u.2 with e|p
      swap;exact p
      have up:0 < u.1:=by
        by_contra! no
        have z0:u.1=0:=by omega
        exact high.ne (by simp [ex,Z,e,z0])
      have stop:=F.closed.stop u.1 up uf.1
      have rel:R 1 Z (Z+1):=(rowsN_laws1 B.hR B.n1).between (by simpa [ex,e] using row)
        le_self_add (by rw [show Z=x from by simpa [e] using ex.symm];exact Order.add_one_le_of_lt xt)
      exact False.elim (stop rel)
    have ty:t < Y:=by
      by_contra! no
      have rel:R 1 x Y:=(rowsN_laws1 B.hR B.n1).between row xy.le no
      have h:=F.closed.shift u.1 ul u.2 L uL.le le_rfl (Or.inr ap) 1 le_rfl B.n1
      have ey:Y=Z+L:=by dsimp [Y,Z];rw [mul_succ_right,←add_assoc]
      exact B.m _ uL (h.1 (by change R 1 (Z+u.2) (Z+L);rw [←ex,←ey];exact rel))
    have tl:t-Z < L:=(add_lt_add_iff_left Z).1 (by
      rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le)]
      change t < A+L*(u.1:O)+L
      rwa [add_assoc,←mul_succ_right])
    refine ⟨x-Z,t-Z,tl,S.down T zx ?_⟩
    intro a b za xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le za
    have eb:=Ordinal.add_sub_cancel_of_le (za.trans ab)
    have aa:0 < a-Z:=(add_lt_add_iff_left Z).1 (by rw [add_zero,ea];exact (ex ▸ lt_add_of_pos_right Z ap).trans_le xa)
    have le:a-Z≤b-Z:=(add_le_add_iff_left Z).1 (by rwa [ea,eb])
    have bl:b-Z≤L:=(add_le_add_iff_left Z).1 (by rw [eb];change b≤A+L*(u.1:O)+L;rw [add_assoc,←mul_succ_right];exact bt.trans ty.le)
    have sh:=F.closed.shift u.1 ul (a-Z) (b-Z) le bl (Or.inr aa) j j1 jn
    change R j (Z+(a-Z)) (Z+(b-Z))↔_ at sh
    simpa only [ea,eb] using sh
  · have tl:t-C < L:=((add_le_add_iff_left C).1 (by rw [Ordinal.add_sub_cancel_of_le (cx.trans xt.le)];exact tt)).trans_lt sL
    refine ⟨x-C,t-C,tl,S.down T cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-C≤b-C:=(add_le_add_iff_left C).1 (by rwa [ea,eb])
    have sh:=F.tail (a-C) (b-C) le (Or.inl lp) j j1 jn
    change R j (C+(a-C)) (C+(b-C))↔_ at sh
    simpa only [ea,eb] using sh


#print axioms P3Span.base_all
#print axioms P3Span.anchor_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
