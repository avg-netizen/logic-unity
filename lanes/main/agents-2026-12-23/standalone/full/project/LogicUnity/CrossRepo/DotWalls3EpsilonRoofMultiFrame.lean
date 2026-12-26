-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiFrame; 142 of 171 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase

/-! # DotWalls3EpsilonRoofMultiFrame

16 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiFrame:
`LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiFrame`, `Code`, `fits`, `point`, `off`, `Earlier`,
`FirstRoot`, `Edge`, `point_eq`, `off_lt_iff`, `code_of_offset`, `frame_edge`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

/-- Uniform rooted frame with m completed row-two targets,
followed by an open tail of arbitrary ordinal length d.
The m=0 case is the first block template itself. -/
structure MultiFrame (R:Rows) (n:ℕ) (L A:O) (m:ℕ) (d:O):Prop where
  reach:∀ b < L*(m:O)+d,R 1 A (A+b)
  targets:∀ k:ℕ,0 < k→k≤m→R 2 A (A+L*(k:O))
  only:∀ b,0 < b→b < L*(m:O)+d→R 2 A (A+b)→∃ k:ℕ,0 < k∧k≤m∧b=L*(k:O)
  no3:∀ b,0 < b→∀ j,3≤j→j≤n→¬R j A (A+b)
  stop:∀ k:ℕ,0 < k→k≤m→¬R 1 (A+L*(k:O)) (A+L*(k:O)+1)
  shift:∀ k:ℕ, k < m→∀ a b,a≤b→b≤L→(0 < k∨0 < a)→∀ j,1≤j→j≤n→
    (R j (A+L*(k:O)+a) (A+L*(k:O)+b)↔R j a b)
  tail:∀ a b,a≤b→b < d→(0 < m∨0 < a)→∀ j,1≤j→j≤n→
    (R j (A+L*(m:O)+a) (A+L*(m:O)+b)↔R j a b)

namespace MultiFrame

variable {R:Rows} {n m:ℕ} {L A d:O}

abbrev Code := ℕ×O

def fits (L:O) (m:ℕ) (d:O) (u:Code):Prop :=
  u.1≤m∧ (u.1 < m→u.2 < L)∧(u.1=m→u.2 < d)

noncomputable def point (A L:O) (u:Code):O:=A+L*(u.1:O)+u.2

noncomputable def off (L:O) (u:Code):O:=L*(u.1:O)+u.2

def Earlier (u v:Code):Prop:=u.1 < v.1∨(u.1=v.1∧u.2 < v.2)

def FirstRoot (u:Code):Prop:=u.1=0∧u.2=0

noncomputable def Edge (R:Rows) (j:ℕ) (u v:Code):Prop:=
  open Classical in
  if FirstRoot u then j=1∨(j=2∧0 < v.1∧v.2=0)
  else if u.1=v.1 then R j u.2 v.2 else False

theorem off_upper {u:Code} (hu:fits L m d u):off L u < L*(m:O)+d:=by
  rcases hu.1.lt_or_eq with lt|eq
  · have h:off L u < L*((u.1+1:ℕ):O):=by
      rw [mul_succ_right];exact (add_lt_add_iff_left _).2 (hu.2.1 lt)
    exact h.trans_le ((mul_le_mul_right (by exact_mod_cast (show u.1+1≤m by omega)) L).trans le_self_add)
  · change L*(u.1:O)+u.2 < _
    rw [eq];exact (add_lt_add_iff_left _).2 (hu.2.2 eq)

theorem point_eq (A L:O) (u:Code):point A L u=A+off L u:=by simp [point,off,add_assoc]

theorem off_lt_iff {u v:Code} (hL:0 < L) (hu:fits L m d u) (hv:fits L m d v):
    off L u < off L v ↔ Earlier u v:=by
  rcases lt_trichotomy u.1 v.1 with lt|eq|gt
  · have x:off L u < L*((u.1+1:ℕ):O):=by
      rw [mul_succ_right];exact (add_lt_add_iff_left _).2 (hu.2.1 (lt.trans_le hv.1))
    exact iff_of_true (x.trans_le ((mul_le_mul_right (by exact_mod_cast (show u.1+1≤v.1 by omega)) L).trans le_self_add)) (Or.inl lt)
  · change L*(u.1:O)+u.2 < L*(v.1:O)+v.2 ↔ _
    rw [eq,add_lt_add_iff_left]
    simp [Earlier,eq]
  · have x:off L v < L*((v.1+1:ℕ):O):=by
      rw [mul_succ_right];exact (add_lt_add_iff_left _).2 (hv.2.1 (gt.trans_le hu.1))
    exact iff_of_false (x.trans_le ((mul_le_mul_right (by exact_mod_cast (show v.1+1≤u.1 by omega)) L).trans le_self_add)).not_gt
      (by simp [Earlier,gt.le,gt.ne'])

theorem code_of_offset (hL:0 < L) {a:O} (ha:a < L*(m:O)+d):
    ∃ u:Code,fits L m d u∧off L u=a:=by
  rcases lt_or_ge a (L*(m:O)) with low|high
  · have lq:a/L < (m:O):=(Ordinal.lt_mul_iff_div_lt hL.ne').1 low
    obtain ⟨k,eq⟩:=Ordinal.lt_omega0.1 (lq.trans (Ordinal.natCast_lt_omega0 m))
    have km:k < m:=by exact_mod_cast (eq ▸ lq)
    have mod:=Ordinal.mod_lt a hL.ne'
    refine ⟨(k,a%L),⟨km.le,fun _=>mod,fun e=>False.elim (km.ne e)⟩,?_⟩
    change L*(k:O)+a%L=a
    rw [←eq]
    exact Ordinal.div_add_mod _ _
  · obtain ⟨b,rfl⟩:=exists_add_of_le high
    exact ⟨(m,b),⟨le_rfl,fun h=>False.elim (lt_irrefl _ h),fun _=>(add_lt_add_iff_left _).1 ha⟩,rfl⟩

theorem first_off {u:Code} (h:FirstRoot u):off L u=0:=by simp [off,h.1,h.2]

theorem boundary_off (hL:0 < L) {u:Code} (hu:fits L m d u):
    (∃ k:ℕ,0 < k∧k≤m∧off L u=L*(k:O)) ↔ 0 < u.1∧u.2=0 := by
  constructor
  · rintro ⟨k,kp,km,e⟩
    have uk:u.1≤k:=by
      by_contra! no
      have r:L*(k:O)<L*(u.1:O):=(mul_lt_mul_iff_right₀ hL).2 (by exact_mod_cast no)
      have le:L*(u.1:O)≤L*(k:O):=by rw [←e];exact le_self_add
      exact r.not_ge le
    have ku:k≤u.1:=by
      by_contra! no
      have o:off L u < L*((u.1+1:ℕ):O):=by
        rw [mul_succ_right];exact (add_lt_add_iff_left _).2 (hu.2.1 (no.trans_le km))
      exact ((o.trans_le (mul_le_mul_right (by exact_mod_cast (show u.1+1≤k by omega)) L))).ne e
    have eq:u.1=k:=le_antisymm uk ku
    have z:u.2=0:=add_left_cancel (show L*(u.1:O)+u.2=L*(u.1:O)+0 by rw [←eq] at e;simp only [add_zero];exact e)
    exact ⟨eq.symm ▸ kp,z⟩
  · rintro ⟨p,z⟩
    exact ⟨u.1,p,hu.1,by simp [off,z]⟩

theorem root_edge (hR:presents (·≤n) false R) (hn:2≤n) (hL:0 < L)
    (B:MultiFrame R n L A m d) {v:Code} (hv:fits L m d v) (v0:0 < off L v)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j A (point A L v)↔j=1∨(j=2∧0 < v.1∧v.2=0) := by
  rw [point_eq]
  rcases j1.eq_or_lt with rfl|jr
  · exact iff_of_true (B.reach _ (off_upper hv)) (Or.inl rfl)
  rcases (show 2≤j by omega).eq_or_lt with rfl|j3
  · simp only [Nat.reduceEqDiff,false_or,true_and]
    constructor
    · exact fun T=>(boundary_off hL hv).mp (B.only _ v0 (off_upper hv) T)
    · intro h
      obtain ⟨k,kp,km,e⟩:=(boundary_off hL hv).mpr h
      rw [e];exact B.targets k kp km
  · exact iff_of_false (B.no3 _ v0 j (by omega) jn) (by simp [show j≠1 by omega,show j≠2 by omega])

theorem frame_edge (hR:presents (·≤n) false R) (hn:2≤n) (hL:0 < L) (min:Min1 (R 1) L)
    (B:MultiFrame R n L A m d) {u v:Code} (hu:fits L m d u) (hv:fits L m d v) (uv:Earlier u v)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L u) (point A L v) ↔ Edge R j u v := by
  classical
  by_cases first:FirstRoot u
  · have v0:0 < off L v:=(first_off first) ▸ ((off_lt_iff hL hu hv).mpr uv)
    have pu:point A L u=A:=by rw [point_eq,first_off first,add_zero]
    rw [pu,Edge,if_pos first]
    exact root_edge hR hn hL B hv v0 j1 jn
  unfold Edge
  rw [if_neg first]
  rcases uv with kl|⟨eq,ab⟩
  · rw [if_neg kl.ne]
    have kM:u.1 < m:=kl.trans_le hv.1
    have aL:u.2 < L:=hu.2.1 kM
    have umid:point A L u < A+L*((u.1+1:ℕ):O):=by
      rw [mul_succ_right,←add_assoc];exact (add_lt_add_iff_left _).2 aL
    have midv:A+L*((u.1+1:ℕ):O)≤point A L v:=
      ((add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast (show u.1+1≤v.1 by omega)) L)).trans le_self_add
    have no:¬R j (point A L u) (point A L v):=by
      intro T
      have r: R 1 (point A L u) (A+L*((u.1+1:ℕ):O)):=(rowsN_laws1 hR (by omega)).between
          (rowsN_mono hR le_rfl j1 jn T) umid.le midv
      rcases eq_zero_or_pos u.2 with az|ap
      · have kp:0 < u.1:=Nat.pos_of_ne_zero (fun k0=>first ⟨k0,az⟩)
        have s: R 1 (A+L*(u.1:O)) (A+L*(u.1:O)+1):=
          (rowsN_laws1 hR (by omega)).between (by simpa [point,az] using r) le_self_add
            (by rw [mul_add_one,←add_assoc];exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 hL))
        exact B.stop _ kp hu.1 s
      · have h:=B.shift u.1 kM u.2 L aL.le le_rfl (Or.inr ap) 1 le_rfl (by omega)
        have rr:R 1 (A+L*(u.1:O)+u.2) (A+L*(u.1:O)+L):=
          by simpa only [point,mul_succ_right,←add_assoc] using r
        exact min _ aL (h.1 rr)
    exact iff_of_false no id
  · rw [if_pos eq]
    have ku:0 < u.1∨0 < u.2:=by
      rcases Nat.eq_zero_or_pos u.1 with z|p
      · exact .inr (pos_of_ne_zero fun zz=>first ⟨z,zz⟩)
      · exact .inl p
    rcases hu.1.lt_or_eq with lt|e
    · have bl:v.2≤L:=(hv.2.1 (eq ▸ lt)).le
      change R j (A+L*(u.1:O)+u.2) (A+L*(v.1:O)+v.2) ↔ _
      rw [←eq]
      exact B.shift _ lt _ _ ab.le bl ku j j1 jn
    · have vd:v.2 < d:=hv.2.2 (eq.symm.trans e)
      change R j (A+L*(u.1:O)+u.2) (A+L*(v.1:O)+v.2) ↔ _
      rw [e,←eq,e]
      exact B.tail _ _ ab.le vd (e ▸ ku) j j1 jn

end MultiFrame

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
