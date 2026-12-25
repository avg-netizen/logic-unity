import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTwoBand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω

namespace LongBase
theorem anchor1_lt (B:LongBase R n L H) (m:ℕ) {b:O} (bl:b < L+Q):
    P*(m:O)+L*ω+b < Q := by
  let A:=P*(m:O)+L*ω
  have e:A+L=P*((m+1:ℕ):O):=by
    rw [show P*((m+1:ℕ):O)=P*(m:O)+P from mul_succ_right P m];exact add_assoc _ _ _
  change A+b < Q
  rcases lt_or_ge b L with low|high
  · exact ((add_lt_add_iff_left _).2 low).trans_le (by rw [e];exact (B.period_lt (m+1)).le)
  · obtain ⟨c,rfl⟩:=exists_add_of_le high
    rw [←add_assoc,e]
    exact B.periodic_add_lt (m+1) ((add_lt_add_iff_left L).1 bl)

theorem Q_after_reach (B:LongBase R n L H):∀ d≤L,R 1 Q (Q+L+d) := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro dL
    have QB:=B.Q_twoBand dL (fun b bd=>ih b bd (bd.le.trans dL))
    apply (rows1_iff_isoReflects B.base.hR B.base.n1 (le_self_add.trans le_self_add)).mpr
    intro X Y xQ yQ
    have allX:∃ m:ℕ,∀ x∈X,x < P*(m:O):=by
      induction X using Finset.induction_on with
      | empty=>exact ⟨0,by simp⟩
      | @insert a X _ ih=>
        obtain ⟨m,hm⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
        obtain ⟨k,hk⟩:=lt_mul_nat (xQ a (Finset.mem_insert_self _ _))
        refine ⟨max m k,fun t ht=>?_⟩
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hk.trans_le (mul_le_mul_right (by exact_mod_cast le_max_right m k) P)
        · exact (hm t ht).trans_le (mul_le_mul_right (by exact_mod_cast le_max_left m k) P)
    obtain ⟨m,hm⟩:=allX
    let A:=P*(m:O)+L*ω
    have AB:=B.anchor1_twoBand m
    have LQ:L < Q:=B.base.L_lt_top.trans_le (le_self_add.trans (Ordinal.le_mul_left P omega0_pos))
    have AQ:A < Q:=by simpa [A] using B.anchor1_lt m (show (0:O) < L+Q from B.base.pos.trans_le le_self_add)
    let f (x:O):=if x < Q then x else A+(x-Q)
    have fx:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
    have fy:∀ y∈Y,f y=A+(y-Q):=fun y hy=>if_neg (yQ y hy).1.not_gt
    have eq:∀ y∈Y,Q+(y-Q)=y:=fun y hy=>Ordinal.add_sub_cancel_of_le (yQ y hy).1
    have off:∀ y∈Y,y-Q < L+d:=fun y hy=>(add_lt_add_iff_left Q).1 (by rw [eq y hy,←add_assoc];exact (yQ y hy).2)
    have off':∀ y∈Y,y-Q < L+Q:=fun y hy=>(off y hy).trans_le ((add_le_add_iff_left _).2 (dL.trans LQ.le))
    have fQ:∀ y∈Y,f y < Q:=by
      intro y hy;rw [fy _ hy];exact B.anchor1_lt m (off' y hy)
    have yH:∀ y∈Y,y≤H:=fun y hy=> B.greatest y
      (rowsN_trans B.base.hR le_rfl B.base.n1
        ((rowsN_laws1 B.base.hR B.base.n1).between B.one LQ.le B.long)
        (by rw [←eq y hy];exact QB.reach _ (off y hy)))
    refine ⟨f,iso_of_pairs B.base.hR ?_,fx,fQ⟩
    intro x hx y hy xy
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hy with hy|hy
      · rw [fx _ hx,fx _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
      · rw [fx _ hx,fy _ hy]
        have xa:x < A:=((hm _ hx).trans_le le_self_add)
        refine ⟨xa.trans_le le_self_add,fun j j1 jn=>?_⟩
        exact CrossProfile.all B.base.hR B.base.hn (H':=H) (B.anchor1_profile m) B.Q_profile
          xa (xQ x hx) le_self_add (yQ y hy).1 ((by rw [←fy _ hy];exact (fQ y hy).le.trans B.long):A+(y-Q)≤H) (yH y hy) j1 jn
    · rcases Finset.mem_union.mp hy with hy|hy
      · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
      · rw [fy _ hx,fy _ hy]
        have ab:x-Q < y-Q:=(add_lt_add_iff_left Q).1 (by rwa [eq x hx,eq y hy])
        refine ⟨(add_lt_add_iff_left _).2 ab,fun j j1 jn=>?_⟩
        have comp:=TwoBand.compare B.base.hR B.base.hn B.base.m AB QB ab (off' y hy) (off y hy) j1 jn
        simpa only [eq x hx,eq y hy] using comp

#print axioms LongBase.Q_after_reach
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
