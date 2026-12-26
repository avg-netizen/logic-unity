-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiBuilder; 60 of 77 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiFrame
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAnchor

/-! # DotWalls3EpsilonRoofMultiBuilder

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiBuilder:
`LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiBuilder`, `pos`, `Qbound`, `zeroFrame`,
`closed_inner_no_reach`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3IsoCoreDownwardCofinal

open RnCarlsonRecurrence (NoRow2Across)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

variable {R:Rows} {n r:ℕ} {L H Q:O}

/-- The exact hypotheses used by the fork extension, isolated
from the ordinal construction of the cofinal templates.
Each template has k already-completed targets and a full
open tail, receives no crossing second-row edges, and
its full signed strip fits below Q. -/
structure MultiBuilder (R:Rows) (n:ℕ) (L H Q:O) (r:ℕ):Prop where
  base:Base R n L
  one:R 1 L H
  greatest:∀ z,R 1 L z→z≤H
  LQ:L≤Q
  QH:Q≤H
  profile:CrossProfile R n Q H
  incoming:∀ x < Q,∀ y,Q≤y→¬R 2 x y
  templates:∀ m:ℕ,m≤r→∀ b < Q,∃ A,b < A∧CrossProfile R n A H∧
    MultiFrame R n L A m Q∧∀ a < L*(m:O)+Q,A+a < Q

namespace MultiBuilder

theorem pos (B:MultiBuilder R n L H Q r):0 < Q:=B.base.pos.trans_le B.LQ

theorem Qreach (B:MultiBuilder R n L H Q r):R 1 L Q:=
  (rowsN_laws1 B.base.hR B.base.n1).between B.one B.LQ B.QH

theorem Qbound (B:MultiBuilder R n L H Q r) {t:O} (h:R 1 Q t):t≤H:=
  B.greatest t (rowsN_trans B.base.hR le_rfl B.base.n1 B.Qreach h)

theorem no3 (B:MultiBuilder R n L H Q r) {j:ℕ} (j3:3≤j) (jn:j≤n) {t:O} (qt:Q < t):¬R j Q t:=by
  intro T
  obtain ⟨x,_,xq,rel⟩:=R3FirstLaws.third_source_rowTwo_cofinal B.base.hR B.base.n1 B.base.hn (j3.trans jn) qt
    (rowsN_mono B.base.hR (by decide) j3 jn T) 0 B.pos
  exact B.incoming x xq Q le_rfl rel

theorem zeroFrame (B:MultiBuilder R n L H Q r):MultiFrame R n L Q 0 0:=by
  refine ⟨?_,?_,?_,fun b bp j j3 jn=>B.no3 j3 jn (lt_add_of_pos_right _ bp),?_,?_,?_⟩
  · intro b h;simp at h
  · intro m mp mm;omega
  · intro b bp h;simp at h
  · intro k kp km;omega
  · intro k hk;omega
  · intro a b ab b0;exact False.elim (not_lt_zero b0)

theorem closed_inner_no_reach (B:MultiBuilder R n L H Q r) {m:ℕ}
    (F:MultiFrame R n L Q m 0) {x:O} (qx:Q < x) (xc:x < Q+L*(m:O)):
    ¬ R 1 x (Q+L*(m:O)) := by
  intro T
  obtain ⟨a,eq⟩:=exists_add_of_le qx.le
  have al:a < L*(m:O):=(add_lt_add_iff_left _).1 (eq ▸ xc)
  obtain ⟨u,uf,ua⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using al)
  have km:u.1 < m:=by
    rcases uf.1.lt_or_eq with h|h
    · exact h
    · exact False.elim (not_lt_zero (uf.2.2 h))
  have ul:u.2 < L:=uf.2.1 km
  have e:x=Q+L*(u.1:O)+u.2:=by rw [eq,←ua];exact (add_assoc _ _ _).symm
  have nx:x < Q+L*((u.1+1:ℕ):O):=by
    rw [e,mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 ul
  have mid:Q+L*((u.1+1:ℕ):O)≤Q+L*(m:O):=(add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast (show u.1+1≤m by omega)) L)
  have rr:R 1 x (Q+L*((u.1+1:ℕ):O)):=(rowsN_laws1 B.base.hR B.base.n1).between T nx.le mid
  rcases eq_zero_or_pos u.2 with az|ap
  · have kp:0 < u.1:=Nat.pos_of_ne_zero (fun k0=>qx.ne (by simp [e,az,k0]))
    have h:R 1 (Q+L*(u.1:O)) (Q+L*(u.1:O)+1):=by
      apply (rowsN_laws1 B.base.hR B.base.n1).between
        (show R 1 (Q+L*(u.1:O)) (Q+L*((u.1+1:ℕ):O)) from by simpa [e,az] using rr) le_self_add
      rw [mul_succ_right,←add_assoc]
      exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 B.base.pos)
    exact F.stop _ kp uf.1 h
  · have h:=F.shift u.1 km u.2 L ul.le le_rfl (Or.inr ap) 1 le_rfl B.base.n1
    exact B.base.m _ ul (h.1 (by simpa only [←e,mul_succ_right,←add_assoc] using rr))

end MultiBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
