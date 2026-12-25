import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostSpanInside
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {L H A x z t s v:O}
namespace FullPost
theorem post_inside (F:FullPost R n L H A l)
    (count:l≤m) (sL:s < L) (block:l < m∨s < v) (min:IsPosMinOf R n p E v)
    (T:PostGlued R n q p D E m x z t) (ax:A≤x) (tt:t≤A+postWidth L l+s):
    ∃ x' z' t',t'< L∧PostGlued R n q p D E m x' z' t':=by
  let B:=F.geometry.peak
  let C:=A+postWidth L l
  rcases ax.lt_or_eq with high|eq
  · obtain ⟨x',t',tl,⟨z',U⟩⟩:=F.span_inside_after_root (PostGlued.as_span B.base.hR B.base.hn m) sL
      (show ∃ z,PostGlued R n q p D E m x z t from ⟨z,T⟩) high tt
    exact ⟨x',z',t',tl,U⟩
  · subst x
    rcases count.lt_or_eq with low|eq
    · exact False.elim (F.no_more (T.1.postAt.mono (by omega)))
    · subst m
      have sv:s < v:=block.resolve_left (by omega)
      have only:∀ y,A+postWidth L 0 < y→R 2 A y→∃ k:ℕ,0 < k∧y=A+postWidth L k:=by
        intro y ay rel
        have cap:y≤C:=by
          by_contra! no
          obtain ⟨a,ea⟩:=exists_add_of_le (le_self_add.trans ay.le)
          exact F.full.noafter a ((add_lt_add_iff_left _).1 (ea ▸ no)) (ea ▸ rel)
        obtain ⟨k,kp,_,e⟩:=F.geometry.after_targets ay cap rel
        exact ⟨k,kp,e⟩
      have low:C≤z:=T.1.final_lower B.base.pos (fun y c xy yc two one=>(F.p3_fixed xy yc two one).2) only
      have high:z≤C:=by
        rcases Nat.eq_zero_or_pos l with e|lp
        · subst l
          obtain ⟨y,⟨two,u,us,xu,uy⟩,yz,one⟩:=T.1
          have xy:=xu.trans_le ((us.1.monotone (Fin.zero_le _)).trans uy.le)
          exact (F.p3_fixed xy yz two one).2.le
        · by_contra! no
          obtain ⟨a,ea⟩:=exists_add_of_le T.bounds.1.le
          exact F.full.noafter a ((add_lt_add_iff_left _).1 (ea ▸ no)) (ea ▸ T.1.two lp)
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
        have le:u i-C≤u j-C:=(add_le_add_iff_left C).1 (by simp only [eu];exact rowsN_le B.base.hR (by omega) rel)
        have sh:R (r.val+1) (C+(u i-C)) (C+(u j-C))↔R (r.val+1) (u i-C) (u j-C):=F.full.shift _ _ le _ (by omega) (by omega)
        exact sh.1 (by simpa only [eu] using rel)
      exact False.elim (sv.not_ge ((min.2 _ sat).trans (lim (Fin.last p))))
end FullPost

theorem LimitPeriods.post_inside (B:LimitPeriods R n L H) (mp:0 < m) (sL:s < L) (min:IsPosMinOf R n p E v)
    (T:PostGlued R n q p D E m x z t) (tt:t≤limitCap L+s):
    ∃ x' z' t',t'< L∧PostGlued R n q p D E m x' z' t':=by
  let S:=PostGlued.as_span (q:=q) (p:=p) (D:=D) (E:=E) B.base.hR B.base.hn m
  rcases lt_or_ge x (limitRoot L) with low|high
  · obtain ⟨r,hr⟩:=B.cofinal low
    have tr:t < finitePeriod L r:=by
      by_contra! no
      exact finite_period_no_p3 (fun j _=>B.all j) hr
        ((rowsN_laws1 B.base.hR B.base.n1).between T.2.2 hr.le no) T.1.p3
    obtain ⟨x',t',tl,⟨z',U⟩⟩:=S.finite_period_inside r (fun j _=>B.all j) B.base.pos
      (show ∃ z,PostGlued R n q p D E m x z t from ⟨z,T⟩) (by simpa using tr.le)
    exact ⟨x',z',t',tl,U⟩
  · exact B.full_post.post_inside (by omega) sL (Or.inl mp)
      min T high (by simpa [postWidth,limitCap,limitTarget,←add_assoc] using tt)

#print axioms FullPost.post_inside
#print axioms LimitPeriods.post_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
