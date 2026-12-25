import LogicUnity.CrossRepo.DotWalls3EpsilonRoofManyShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x z t A L H:O}

theorem FullAnchor.many_inside (B:Base R n L) (F:FullAnchor R n L H A l)
    (lp:0 < l) (count:l≤m+1) {s v:O} (sL:s < L)
    (block:l < m+1∨s < v) (min:IsPosMinOf R n p E v)
    (T:ManyGlued R n q p D E m x z t) (ax:A≤x) (tt:t≤A+L*(l:O)+s):
    ∃ x' z' t',t'< L∧ManyGlued R n q p D E m x' z' t' := by
  have xt:=T.bounds.1.trans_le T.bounds.2
  let C:=A+L*(l:O)
  rcases ax.lt_or_eq with high|eq
  swap
  · subst x
    rcases count.lt_or_eq with low|eq
    · exact False.elim (F.no_more (ForkAt.mono (by omega) T.1.fork))
    · have sv:s < v:=block.resolve_left (by omega)
      have only:∀ y,A < y→R 2 A y→∃ k:ℕ,0 < k∧k≤l∧y=A+L*(k:O):=by
        intro y ay rel
        obtain ⟨a,ea⟩:=exists_add_of_le ay.le
        have ap:0 < a:=by simpa [ea] using ay
        obtain ⟨k,kp,kl,ae⟩:=F.only a ap (ea ▸ rel)
        exact ⟨k,kp,kl,by rw [ea,ae]⟩
      have low:C≤z:=by
        change A+L*(l:O)≤z
        rw [eq]
        exact T.1.final_lower B.pos (fun y ay rel=>by obtain ⟨k,kp,_,e⟩:=only y ay rel;exact ⟨k,kp,e⟩)
      obtain ⟨k,kp,kl,ez⟩:=only z T.bounds.1 T.1.two
      have high:z≤C:=ez ▸ (add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast kl) L)
      have zc:z=C:=le_antisymm high low
      obtain ⟨u,us,uz,ut⟩:=T.2.1
      have lu:∀ i,C≤u i:=fun i=>by rw [←zc,←uz];exact us.1.monotone (Fin.zero_le _)
      have uu:∀ i,u i≤t:=fun i=>ut ▸ us.1.monotone (Fin.le_last _)
      have eu:∀ i,C+(u i-C)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (lu i)
      have lim:∀ i,u i-C≤s:=fun i=>(add_le_add_iff_left C).1 (by rw [eu];exact (uu i).trans tt)
      have sat:SatPos R n p E (fun i=>u i-C):=by
        refine ⟨fun i j ij=>(add_lt_add_iff_left C).1 (by simp only [eu];exact us.1 ij),?_⟩
        intro i j r h
        have rel:=us.2 i j r h
        have le:u i-C≤u j-C:=(add_le_add_iff_left C).1 (by simp only [eu];exact rowsN_le B.hR (by omega) rel)
        have sh:=F.tail _ _ le (Or.inl lp) (r.val+1) (by omega) (by omega)
        change R (r.val+1) (C+(u i-C)) (C+(u j-C))↔_ at sh
        exact sh.1 (by simpa only [eu] using rel)
      exact False.elim (sv.not_ge ((min.2 _ sat).trans (lim (Fin.last p))))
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
    refine ⟨x-Z,z-Z,t-Z,tl,T.down B.hR B.hn zx ?_⟩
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
    refine ⟨x-C,z-C,t-C,tl,T.down B.hR B.hn cx ?_⟩
    intro a b ca xa ab bt j j1 jn
    have ea:=Ordinal.add_sub_cancel_of_le ca
    have eb:=Ordinal.add_sub_cancel_of_le (ca.trans ab)
    have le:a-C≤b-C:=(add_le_add_iff_left C).1 (by rwa [ea,eb])
    have sh:=F.tail (a-C) (b-C) le (Or.inl lp) j j1 jn
    change R j (C+(a-C)) (C+(b-C))↔_ at sh
    simpa only [ea,eb] using sh

#print axioms FullAnchor.many_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
