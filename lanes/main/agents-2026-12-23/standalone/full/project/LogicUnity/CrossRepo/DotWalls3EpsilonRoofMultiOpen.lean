-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiOpen; 98 of 112 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiCompress
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiShort
import LogicUnity.CrossRepo.Walls3LocalizedIsoReflection

/-! # DotWalls3EpsilonRoofMultiOpen

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiBuilder:
`open_frame`, `extend_reach`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal

open scoped Ordinal

variable {R:Rows} {n r m:ℕ} {L H Q:O}

namespace MultiBuilder

theorem open_frame (B:MultiBuilder R n L H Q r) (F:MultiFrame R n L Q m 0)
    {d:O} (dL:d≤L) (reach:∀ b < d,R 1 Q (Q+L*(m:O)+b)):
    MultiFrame R n L Q m d:=by
  refine ⟨?_,F.targets,?_,F.no3,F.stop,F.shift,
    fun a b ab bd guard j j1 jn=>B.tail_shift F ab (bd.le.trans dL) guard j1 jn⟩
  · intro b bd
    rcases lt_or_ge b (L*(m:O)) with low|high
    · exact F.reach b (by simpa using low)
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      rw [←add_assoc]
      exact reach a ((add_lt_add_iff_left _).1 bd)
  · intro b bp bd T
    rcases lt_or_ge b (L*(m:O)) with low|high
    · exact F.only b bp (by simpa using low) T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      have al:a < d:=(add_lt_add_iff_left _).1 bd
      rcases eq_zero_or_pos a with rfl|ap
      · have mp:0 < m:=by
          by_contra! no
          have z:m=0:=by omega
          simpa [z] using bp
        exact ⟨m,mp,le_rfl,by simp⟩
      · exact False.elim (B.no_short_after_frame F a ap (al.trans_le dL) (by rwa [add_assoc]))

theorem extend_reach (B:MultiBuilder R n L H Q r) (mr:m≤r) (F:MultiFrame R n L Q m 0):
    ∀ d≤L,R 1 Q (Q+L*(m:O)+d) := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro dL
    let endQ:=Q+L*(m:O)+d
    let cap:=Q+L*(m:O)
    have Sframe:=B.open_frame F dL (fun a ad=>ih a ad (ad.le.trans dL))
    apply (rows1_iff_isoReflects B.base.hR B.base.n1 (le_self_add.trans le_self_add)).mpr
    intro X Y xQ yQ
    have allX:∃ b < Q,∀ x∈X,x≤b:=by
      induction X using Finset.induction_on with
      | empty=>exact ⟨0,B.pos,by simp⟩
      | @insert a X _ ih=>
        obtain ⟨b,bq,bx⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
        refine ⟨max a b,max_lt (xQ a (Finset.mem_insert_self _ _)) bq,fun t ht=>?_⟩
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact le_max_left _ _
        · exact (bx t ht).trans (le_max_right _ _)
    obtain ⟨b,bQ,bx⟩:=allX
    obtain ⟨A,bA,prof,Aframe,fit⟩:=B.templates m mr b bQ
    have AQ:A < Q:=by simpa using fit 0 (B.pos.trans_le le_add_self)
    let U:=insert 0 (Y.image fun y=>y-cap)
    have eq:∀ y∈Y,Q+(y-Q)=y:=fun y hy=>Ordinal.add_sub_cancel_of_le (yQ y hy).1
    have off:∀ y∈Y,y-Q < L*(m:O)+d:=fun y hy=>(add_lt_add_iff_left Q).1 (by rw [eq _ hy,←add_assoc];exact (yQ y hy).2)
    have uQ:∀ a∈U,id a < Q:=by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact B.pos
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ha
      rcases lt_or_ge y cap with low|high
      · change y-cap < Q
        rw [Ordinal.sub_eq_zero_iff_le.mpr low.le];exact B.pos
      · have ey:=Ordinal.add_sub_cancel_of_le high
        change y-cap < Q
        exact ((add_lt_add_iff_left cap).1 (by rw [ey];exact (yQ y hy).2)).trans_le (dL.trans B.LQ)
    have gid:IsIsoOnN R n U id:=⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _ _=>Iff.rfl⟩
    let f:=carry Q A (MultiFrame.compressOff L m id)
    have fx:∀ x∈X,f x=x:=fun x hx=>carry_low (xQ x hx)
    have fy:∀ y∈Y,f y=A+(y-Q):=by
      intro y hy
      change carry Q A (MultiFrame.compressOff L m id) y=A+(y-Q)
      conv_lhs=>rw [←eq y hy,carry_high,MultiFrame.compressOff_fix (g:=id) (fun t eq=>rfl)]
    have fQ:∀ y∈Y,f y < Q:=fun y hy=>by
      rw [fy y hy];exact fit _ ((off y hy).trans_le ((add_le_add_iff_left _).2 (dL.trans B.LQ)))
    have yh:∀ x∈X∪Y,x≤H:=by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (xQ _ h).le.trans B.QH
      · exact B.Qbound (by rw [←eq x h];exact Sframe.reach _ (off x h))
    have fh:∀ x∈X∪Y,f x≤H:=by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · rw [fx _ h];exact (xQ _ h).le.trans B.QH
      · exact (fQ _ h).le.trans B.QH
    have tailU:∀ x∈X∪Y,cap≤x→x-cap∈U:=by
      intro x hx high
      rcases Finset.mem_union.mp hx with h|h
      · exact False.elim ((xQ _ h).not_ge (le_self_add.trans high))
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
    have endLt:∀ x∈X∪Y,x < endQ:=by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (xQ _ h).trans_le (le_self_add.trans le_self_add)
      · exact (yQ _ h).2
    refine ⟨f,iso_of_pairs B.base.hR ?_,fx,fQ⟩
    intro x hx y hy xy
    apply MultiFrame.carry_multi_pair B.base.hR B.base.hn B.base.pos B.base.m B.profile prof
      Sframe Aframe (Finset.mem_insert_self _ _) rfl uQ gid xy ?_ (tailU x hx) (tailU y hy) (endLt y hy) (yh _ hy) (fh _ hy)
    intro low
    rcases Finset.mem_union.mp hx with h|h
    · exact (bx _ h).trans_lt bA
    · exact False.elim (low.not_ge (yQ _ h).1)

end MultiBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
