import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3SpanPeriod
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {L H A x y z t s v:O} {G:O→O→Prop}
theorem FullPost.span_inside_after_root (S:P3Span R n G) (F:FullPost R n L H A m)
    (sL:s<L) (T:G x t) (high:A<x) (tt:t≤A+postWidth L m+s):
    ∃ x' t',t'<L∧G x' t':=by
  let B:=F.geometry.peak
  obtain ⟨xt,row⟩:=S.span T
  rcases lt_trichotomy x (A+L*ω) with low|eq|high'
  · obtain ⟨a,ea⟩:=exists_add_of_le high.le
    have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
    obtain ⟨m,hm⟩:=lt_mul_nat al
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
    have ul:u.1 < m:=by
      rcases uf.1.lt_or_eq with low|eq
      · exact low
      · exact False.elim (not_lt_zero (uf.2.2 eq))
    let Z:=A+L*(u.1:O)
    let Y:=A+L*((u.1+1:ℕ):O)
    have ex:x=Z+u.2:=by rw [ea,←ue,MultiFrame.off,←add_assoc]
    have zx:Z≤x:=ex ▸ le_self_add
    have uL:u.2 < L:=uf.2.1 ul
    have xy':x < Y:=by rw [ex];change Z+u.2 < A+L*((u.1+1:ℕ):O);rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 uL
    have ap:0 < u.2:=by
      rcases eq_zero_or_pos u.2 with e|p
      swap;exact p
      have up:0 < u.1:=by
        by_contra! no
        have z0:u.1=0:=by omega
        exact high.ne (by simp [ex,Z,e,z0])
      have eZ:x=A+L*(u.1:O):=by simpa [e,Z] using ex
      exact False.elim (B.cap_dead up (eZ ▸ xt) (eZ ▸ row))
    have ty:t < Y:=by
      by_contra! no
      exact (B.builder (u.1+1)).closed_inner_no_reach (B.frames (u.1+1)) high xy'
        ((rowsN_laws1 B.base.hR B.base.n1).between row xy'.le no)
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
    have sh:=(B.frames (u.1+1)).shift u.1 (by omega) (a-Z) (b-Z) le bl (Or.inr aa) j j1 jn
    change R j (Z+(a-Z)) (Z+(b-Z))↔_ at sh
    simpa only [ea,eb] using sh
  · subst x
    obtain ⟨y,z,xy,yz,two,one⟩:=S.p3 T
    have cy:A+L*ω+1≤y:=Order.add_one_le_of_lt xy
    have strict:A+L*ω+1 < y:=by
      refine lt_of_le_of_ne cy fun eq=>?_
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn le_rfl B.base.hn xy two
      rw [←eq] at lim
      exact Order.not_isSuccLimit_succ (A+L*ω) (by simpa [Order.succ_eq_add_one] using lim)
    exact False.elim (B.M_sharp strict (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn two))
  have cx:A+postWidth L 0≤x:=by simpa [postWidth,←add_assoc] using Order.add_one_le_of_lt high'
  let C:=A+postWidth L m
  rcases lt_or_ge x C with xc|highC
  · obtain ⟨a,ea⟩:=exists_add_of_le cx
    have al:a<L*(m:O):=(add_lt_add_iff_left _).1 (by rw [←ea];simpa [C,postWidth,add_assoc] using xc)
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using al)
    have ul:u.1<m:=by
      rcases uf.1.lt_or_eq with low|eq
      · exact low
      · exact False.elim (not_lt_zero (uf.2.2 eq))
    let Z:=A+postWidth L u.1
    let Y:=Z+L
    have ex:x=Z+u.2:=by rw [ea,←ue,MultiFrame.off];simp only [Z,postWidth,Nat.cast_zero,mul_zero,zero_add,add_zero,add_assoc]
    have zx:Z≤x:=ex ▸ le_self_add
    have uL:u.2<L:=uf.2.1 ul
    have xy':x<Y:=by rw [ex];exact (add_lt_add_iff_left _).2 uL
    have ap:0<u.2:=by
      rcases eq_zero_or_pos u.2 with e|p
      swap;exact p
      have eZ:x=A+postWidth L u.1:=by simpa [Z,e] using ex
      exact False.elim ((F.geometry.stems u.1 uf.1).outside _ (eZ ▸ high) le_rfl _ (eZ ▸ xt) (eZ ▸ row))
    have ty:t<Y:=by
      by_contra! no
      have rel:R 1 (Z+u.2) (Z+L):=ex ▸ ((rowsN_laws1 B.base.hR B.base.n1).between row xy'.le no)
      exact B.base.m _ uL ((F.geometry.shifts u.1 ul u.2 L uL.le le_rfl 1 le_rfl B.base.n1).1 rel)
    have tl:t-Z<L:=(add_lt_add_iff_left Z).1 (by rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le)];exact ty)
    refine ⟨x-Z,t-Z,tl,S.down T zx ?_⟩
    intro a b za xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le za
    have eb:=Ordinal.add_sub_cancel_of_le (za.trans ab)
    have le:a-Z≤b-Z:=(add_le_add_iff_left Z).1 (by rwa [ea,eb])
    have bl:b-Z≤L:=(add_le_add_iff_left Z).1 (by rw [eb];exact bt.trans ty.le)
    have sh:=F.geometry.shifts u.1 ul (a-Z) (b-Z) le bl j j1 jn
    change R j (Z+(a-Z)) (Z+(b-Z))↔_ at sh
    simpa only [ea,eb] using sh
  · have tl:t-C<L:=((add_le_add_iff_left C).1 (by rw [Ordinal.add_sub_cancel_of_le (highC.trans xt.le)];exact tt)).trans_lt sL
    refine ⟨x-C,t-C,tl,S.down T highC ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-C≤b-C:=(add_le_add_iff_left C).1 (by rwa [ea,eb])
    have sh:R j (C+(a-C)) (C+(b-C))↔R j (a-C) (b-C):=F.full.shift _ _ le j j1 jn
    simpa only [ea,eb] using sh

#print axioms FullPost.span_inside_after_root
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
