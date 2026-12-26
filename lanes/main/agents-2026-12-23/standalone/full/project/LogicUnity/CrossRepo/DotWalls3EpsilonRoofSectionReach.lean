-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionReach; 75 of 88 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionBuilder
import LogicUnity.CrossRepo.Walls3LocalizedIsoReflection

/-! # DotWalls3EpsilonRoofSectionReach

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.SectionBuilder:
`extend_reach`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal

open scoped Ordinal

variable {R:Rows} {n:ℕ} {L H Q W:O}

namespace SectionBuilder

theorem extend_reach (B:SectionBuilder R n L H Q W):
    ∀ d≤L,R 1 Q (Q+W+d) := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro dL
    let endQ:=Q+W+d
    let cap:=Q+W
    have Sframe:=B.open_section dL (fun a ad=>ih a ad (ad.le.trans dL))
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
    obtain ⟨A,bA,Aframe,same,fit⟩:=B.templates b bQ
    have AframeOpen:=Aframe.open_section B.base.hR B.base.hn (d:=Q) (fun a ha=>(fit a ha).le.trans B.QH)
    have AQ:A < Q:=by simpa using fit 0 (B.pos.trans_le le_add_self)
    let U:=insert 0 (Y.image fun y=>y-cap)
    have eq:∀ y∈Y,Q+(y-Q)=y:=fun y hy=>Ordinal.add_sub_cancel_of_le (yQ y hy).1
    have off:∀ y∈Y,y-Q < W+d:=fun y hy=>(add_lt_add_iff_left Q).1 (by rw [eq _ hy,←add_assoc];exact (yQ y hy).2)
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
    let f:=carry Q A (mapTail W id)
    have fx:∀ x∈X,f x=x:=fun x hx=>carry_low (xQ x hx)
    have fy:∀ y∈Y,f y=A+(y-Q):=by
      intro y hy
      change carry Q A (mapTail W id) y=A+(y-Q)
      conv_lhs=>rw [←eq y hy,carry_high,mapTail_fix (g:=id) (fun t eq=>rfl)]
    have fQ:∀ y∈Y,f y < Q:=fun y hy=>by
      rw [fy y hy];exact fit _ ((off y hy).trans_le ((add_le_add_iff_left _).2 (dL.trans B.LQ)))
    have yh:∀ x∈X∪Y,x≤H:=by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (xQ _ h).le.trans B.QH
      · exact B.Qbound (by rw [←eq x h];exact Sframe.reaches _ (off x h))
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
    apply OpenSection.carry_pair B.base.hR B.base.hn Sframe AframeOpen same gid (Finset.mem_insert_self _ _) rfl uQ xy ?_ (tailU x hx) (tailU y hy) (endLt y hy) (yh _ hy) (fh _ hy)
    intro low
    rcases Finset.mem_union.mp hx with h|h
    · exact (bx _ h).trans_lt bA
    · exact False.elim (low.not_ge (yQ _ h).1)

end SectionBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
