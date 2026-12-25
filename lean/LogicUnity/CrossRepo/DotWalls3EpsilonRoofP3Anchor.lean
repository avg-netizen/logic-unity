import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Base
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}

theorem FullAnchor.p3_inside (B:Base R n L) (F:FullAnchor R n L H A l)
    (lp:0<l) {s:O} (sL:s<L)
    (T:P3Glued R n q p D E x y z t) (ax:A≤x) (tt:t≤A+L*(l:O)+s):
    ∃ x' y' z' t',t'<L∧P3Glued R n q p D E x' y' z' t' := by
  have xt:=(T.bounds.1.trans T.bounds.2.1).trans_le T.bounds.2.2
  let C:=A+L*(l:O)
  rcases ax.lt_or_eq with high|eq
  swap
  · subst x;exact False.elim (F.no_p3 B T.p3)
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
      have rel:R 1 Z (Z+1):=(rowsN_laws1 B.hR B.n1).between (by simpa [ex,e] using T.2.2)
        le_self_add (by rw [show Z=x from by simpa [e] using ex.symm];exact Order.add_one_le_of_lt xt)
      exact False.elim (stop rel)
    have ty:t < Y:=by
      by_contra! no
      have rel:R 1 x Y:=(rowsN_laws1 B.hR B.n1).between T.2.2 xy.le no
      have h:=F.closed.shift u.1 ul u.2 L uL.le le_rfl (Or.inr ap) 1 le_rfl B.n1
      have ey:Y=Z+L:=by dsimp [Y,Z];rw [mul_succ_right,←add_assoc]
      exact B.m _ uL (h.1 (by change R 1 (Z+u.2) (Z+L);rw [←ex,←ey];exact rel))
    have tl:t-Z < L:=(add_lt_add_iff_left Z).1 (by
      rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le)]
      change t < A+L*(u.1:O)+L
      rwa [add_assoc,←mul_succ_right])
    refine ⟨x-Z,y-Z,z-Z,t-Z,tl,T.down B.hR B.hn zx ?_⟩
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
    refine ⟨x-C,y-C,z-C,t-C,tl,T.down B.hR B.hn cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-C≤b-C:=(add_le_add_iff_left C).1 (by rwa [ea,eb])
    have sh:=F.tail (a-C) (b-C) le (Or.inl lp) j j1 jn
    change R j (C+(a-C)) (C+(b-C))↔_ at sh
    simpa only [ea,eb] using sh

#print axioms FullAnchor.p3_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
