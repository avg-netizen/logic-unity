-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiInduction; 62 of 82 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiTarget

/-! # DotWalls3EpsilonRoofMultiInduction

3 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiBuilder:
`frame_all`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal

open scoped Ordinal

variable {R:Rows} {n r m:ℕ} {L H Q:O}

namespace MultiBuilder

theorem next_stop (B:MultiBuilder R n L H Q r) (mr:m≤r) (Fr:MultiFrame R n L Q m 0):
    ¬R 1 (Q+L*(m:O)+L) (Q+L*(m:O)+L+1):=by
  classical
  let P:=Q+L*(m:O)
  let C:=P+L
  have pc:P<C:=lt_add_of_pos_right _ B.base.pos
  have qc:Q<C:=le_self_add.trans_lt pc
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
      _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) 2 (by decide) B.base.hn).mpr (B.next_target mr Fr)
    simpa only [fQ] using q
  obtain ⟨a,eq⟩:=exists_add_of_le e.le
  have ap:0<a:=by simpa [eq] using e
  have al:a<L:=(add_lt_add_iff_left _).mp (eq ▸ small')
  exact B.no_short_after_frame Fr a ap al (eq ▸ rel)

theorem next_frame (B:MultiBuilder R n L H Q r) (mr:m≤r) (F:MultiFrame R n L Q m 0):
    MultiFrame R n L Q (m+1) 0:=by
  have G:=B.open_frame F (d:=L) le_rfl (fun b bl=>B.extend_reach mr F b bl.le)
  have next:=B.next_target mr F
  have stop:=B.next_stop mr F
  have e:L*((m+1:ℕ):O)+0=L*(m:O)+L:=by rw [mul_succ_right,add_zero]
  refine ⟨?_,?_,?_,F.no3,?_,?_,?_⟩
  · intro b h;rw [e] at h;exact G.reach b h
  · intro k kp km
    rcases lt_or_ge m k with high|low
    · have z:k=m+1:=by omega
      rw [z,mul_succ_right,←add_assoc];exact next
    · exact F.targets k kp low
  · intro b bp bl T
    rw [e] at bl
    obtain ⟨k,kp,km,eq⟩:=G.only b bp bl T
    exact ⟨k,kp,by omega,eq⟩
  · intro k kp km
    rcases lt_or_ge m k with high|low
    · have z:k=m+1:=by omega
      rw [z,mul_succ_right,←add_assoc];exact stop
    · exact F.stop k kp low
  · intro k km a b ab bL guard j j1 jn
    rcases lt_or_ge k m with low|high
    · exact F.shift k low a b ab bL guard j j1 jn
    · have z:k=m:=by omega
      subst k
      exact B.tail_shift F ab bL guard j1 jn
  · intro a b ab b0;exact False.elim (not_lt_zero b0)

theorem frame_all (B:MultiBuilder R n L H Q r):∀ k≤r+1,MultiFrame R n L Q k 0:=by
  intro k
  induction k with
  | zero => intro _;exact B.zeroFrame
  | succ k ih => intro hk;exact B.next_frame (show k≤r by omega) (ih (by omega))

end MultiBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
