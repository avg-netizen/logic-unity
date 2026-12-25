import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionTarget
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H Q W A A':O}
namespace SectionBuilder
theorem next_stop (B:SectionBuilder R n L H Q W):
    ¬R 1 (Q+W+L) (Q+W+L+1):=by
  classical
  let P:=Q+W
  let C:=P+L
  have pc:P < C:=lt_add_of_pos_right _ B.base.pos
  have qc:Q < C:=le_self_add.trans_lt pc
  intro T
  obtain ⟨f,iso,fix,small⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1 le_self_add).mp T {Q,P} {C}
    (fun x hx=>by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact qc
      rw [Finset.mem_singleton.mp hx];exact pc)
    (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact ⟨le_rfl,lt_add_one _⟩)
  have fQ:=fix Q (Finset.mem_insert_self _ _)
  have fP:=fix P (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have small':=small _ (Finset.mem_singleton_self _)
  have e:=iso.1 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) pc
  rw [fP] at e
  have rel:R 2 Q (f C):=by
    have q:=(iso.2 _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) 2 (by decide) B.base.hn).mpr B.next_target
    simpa only [fQ] using q
  obtain ⟨a,eq⟩:=exists_add_of_le e.le
  have ap:0 < a:=by simpa [eq] using e
  have al:a < L:=(add_lt_add_iff_left _).mp (eq ▸ small')
  exact B.no_short a ap al (eq ▸ rel)

theorem next_section (B:SectionBuilder R n L H Q W):Section R n Q (W+L) H:=by
  refine ⟨B.stem.Apos,B.stem.Wpos.trans_le le_self_add,B.stem.profile,B.stem.reach,
    by simpa only [←add_assoc] using B.extend_reach L le_rfl,B.stem.no3,?_⟩
  intro x qx xc y cy rel
  have cc:Q+W+L=Q+(W+L):=add_assoc _ _ _
  have cy':Q+W+L < y:=cc.symm ▸ cy
  rcases le_or_gt x (Q+W) with low|high
  · exact B.stem.outside x qx low y (le_self_add.trans_lt cy') rel
  · rcases xc.lt_or_eq with lt|eq
    · obtain ⟨a,ea⟩:=exists_add_of_le high.le
      have ap:0 < a:=by simpa [ea] using high
      have al:a < L:=(add_lt_add_iff_left (Q+W)).1 (by rw [ea.symm,cc];exact lt)
      have reach:R 1 (Q+W+a) (Q+W+L):=ea ▸ ((rowsN_laws1 B.base.hR B.base.n1).between rel (cc.symm ▸ lt.le) cy'.le)
      exact B.base.m a al ((B.tail_shift al.le le_rfl le_rfl B.base.n1).1 reach)
    · have reach:R 1 (Q+W+L) (Q+W+L+1):=by
        apply (rowsN_laws1 B.base.hR B.base.n1).between (show R 1 (Q+W+L) y from (eq.trans cc.symm) ▸ rel) le_self_add
        exact Order.add_one_le_of_lt cy'
      exact B.next_stop reach

#print axioms next_section
end SectionBuilder

/-- Comparing any two advanced sections uses only the
previous signed prefix, the common short open tail, and
the fact that the new cap is a proper row-two target. -/
theorem sectionEq_advance (base:Base R n L)
    {F:OpenSection R n A W H L} {G:OpenSection R n A' W H L}
    (eq:SectionEq R n A A' W)
    (SF:Section R n A (W+L) H) (SG:Section R n A' (W+L) H)
    (two:R 2 A (A+W+L)) (two':R 2 A' (A'+W+L))
    (sh:∀ a b,a≤b→b≤L→∀ j,1≤j→j≤n→(R j (A+W+a) (A+W+b)↔R j a b))
    (sh':∀ a b,a≤b→b≤L→∀ j,1≤j→j≤n→(R j (A'+W+a) (A'+W+b)↔R j a b)):
    SectionEq R n A A' (W+L):=by
  intro a b ab bW j j1 jn
  rcases ab.lt_or_eq with lt|rfl
  swap
  · exact iff_of_true (rowsN_refl base.hR jn _) (rowsN_refl base.hR jn _)
  rcases bW.lt_or_eq with bl|rfl
  · classical
    let U:Finset O:={0,a-W,b-W}
    have gc:∀ t∈U,id t < L:=by
      intro t ht
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact base.pos
      · rcases lt_or_ge a W with low|high
        · change a-W < L;rw [Ordinal.sub_eq_zero_iff_le.mpr low.le];exact base.pos
        · change a-W < L
          exact (add_lt_add_iff_left _).1 (by rw [Ordinal.add_sub_cancel_of_le high];exact lt.trans bl)
      · rcases lt_or_ge b W with low|high
        · change b-W < L;rw [Ordinal.sub_eq_zero_iff_le.mpr low.le];exact base.pos
        · change b-W < L
          exact (add_lt_add_iff_left _).1 (by rw [Ordinal.add_sub_cancel_of_le high];exact bl)
    have gi:IsIsoOnN R n U id:=⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _ _=>Iff.rfl⟩
    have pair:=OpenSection.compare base.hR base.hn F G eq gi (Finset.mem_insert_self _ _) rfl gc lt bl
      (fun _=>Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (fun _=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have idmap (a:O):mapTail W id a=a:=mapTail_fix (g:=id) (fun _ _=>rfl)
    exact ((by simpa only [idmap] using pair.2 j j1 jn :
      R j (A'+a) (A'+b)↔R j (A+a) (A+b))).symm
  rcases eq_zero_or_pos a with rfl|ap
  · simp only [add_zero,←add_assoc]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (rowsN_mono base.hR le_rfl (by decide) base.hn two) (rowsN_mono base.hR le_rfl (by decide) base.hn two')
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true two two'
    · exact iff_of_false (by rw [add_assoc];exact SF.no3 _ (F.stem.Wpos.trans_le le_self_add) _ (by omega) jn)
        (by rw [add_assoc];exact SG.no3 _ (G.stem.Wpos.trans_le le_self_add) _ (by omega) jn)
  rcases le_or_gt a W with al|high
  · exact iff_of_false (fun T=>F.stem.outside _ (lt_add_of_pos_right _ ap) ((add_le_add_iff_left _).2 al)
      _ (by rw [←add_assoc];exact lt_add_of_pos_right _ base.pos) (rowsN_mono base.hR le_rfl j1 jn T))
      (fun T=>G.stem.outside _ (lt_add_of_pos_right _ ap) ((add_le_add_iff_left _).2 al)
      _ (by rw [←add_assoc];exact lt_add_of_pos_right _ base.pos) (rowsN_mono base.hR le_rfl j1 jn T))
  obtain ⟨c,rfl⟩:=exists_add_of_le high.le
  have cl:c≤L:=(add_le_add_iff_left _).1 ab
  rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
  exact (sh _ _ cl le_rfl j j1 jn).trans (sh' _ _ cl le_rfl j j1 jn).symm

#print axioms sectionEq_advance
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
