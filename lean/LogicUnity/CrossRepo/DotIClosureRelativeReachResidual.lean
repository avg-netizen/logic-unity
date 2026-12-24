import LogicUnity.CrossRepo.DotIClosureRelativeReachNaturalSplit

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {p q r d z b c a t : Ω} {W xs zs : List Ω} {l k : ℕ}
variable {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- Whole natural-component step residual at a noncore failure:
the component end is inside S and high-side preserving; every
defect is either core-headed or terminal-only inside the unique
noncore component. This applies to the original full denied
finite support, not a chosen row or special split. -/
theorem actual_component_alternative (v:SignedLimit b S U) (N:¬PosCoreI b) (bs:b<S)
    (J:DeniedStep reg a b F) :
    ∃ r c p W q l,RelativeRoot r ∧ Reach r b ∧ c=reachBound reg r ∧ b<c ∧ c<S ∧
      SplitRow F b c (W++[q]) l ∧ W.head?=some p ∧ p<c ∧ c≤q ∧
      (∀ᶠ f in U.toFilter,Changed c (W++[q]) l id f) ∧
      (PosCoreI p ∨ (¬PosCoreI p ∧ r≤p ∧ (∀ z∈W,z<c) ∧
        ∀ᶠ f in U.toFilter,¬(Fact (W++[q]) l ↔ Fact (W++[f q]) l))) := by
  obtain ⟨r,R,Rb,bc,cs⟩:=component_internal reg v N bs
  let c:=reachBound reg r
  obtain ⟨xs,l,T,chg⟩:=uniform_at_high_boundary reg v J bc cs
    (fun z cz=>boundary_all_high reg v R.1 Rb.1 cz)
  have ne:xs≠[]:=by intro e;have n:=T.len;simp [e] at n
  let q:=xs.getLast ne
  let W:=xs.dropLast
  have eq:W++[q]=xs:=List.dropLast_append_getLast ne
  have Wne:W≠[]:=by
    intro e
    have n:=T.len
    rw [←eq,e] at n
    simp at n
  let p:=W.head Wne
  have hd:W.head?=some p:=List.head?_eq_some_head Wne
  have T':SplitRow F b c (W++[q]) l:=eq.symm ▸ T
  have C:∀ᶠ f in U.toFilter,Changed c (W++[q]) l id f:=by rwa [eq]
  have hfull:(W++[q]).head?=some p:=by
    obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hd
    rw [e];simp
  obtain ⟨z,zmem,_,zc⟩:=T'.low
  have pc:p<c:=by
    have h:=List.head?_eq_some_iff.mp hfull
    obtain ⟨L,LH⟩:=h
    have pair:=T'.strict
    rw [LH] at pair zmem
    rcases List.mem_cons.mp zmem with e|e
    · exact e ▸ zc
    · exact ((List.pairwise_cons.mp pair).1 _ e).trans zc
  obtain ⟨z,zmem,cz⟩:=T'.upper
  have cq:c≤q:=by
    rcases List.mem_append.mp zmem with e|e
    · exact cz.trans ((List.pairwise_append.mp T'.strict).2.2 z e q (by simp)).le
    · exact cz.trans_eq (List.mem_singleton.mp e)
  refine ⟨r,c,p,W,q,l,R,Rb,rfl,bc,cs,T',hd,pc,cq,C,?_⟩
  by_cases P:PosCoreI p
  · exact .inl P
  exact .inr ⟨P,component_terminal_only reg v R Rb.1 bc P pc hd T'.len cq C⟩

/-- In the terminal branch, any later positive core already
between the component end and S disallows an external source
roof. Only internal terminal roofs (or the final band with no
such core) can fail. -/
theorem terminal_component_external_excluded (v:SignedLimit b S U)
    (N:¬PosCoreI p) (pc:p<c) (cd:c≤d) (D:PosCoreI d) (ds:d<S)
    (hd:W.head?=some p) (len:l+2≤(W++[q]).length)
    (external:S≤q)
    (C:∀ᶠ f in U.toFilter,¬(Fact (W++[q]) l ↔ Fact (W++[f q]) l)) : False := by
  obtain ⟨f,J,H⟩:=(C.and (v.external reg ds external)).exists
  exact J (terminal_unrestricted N (pc.trans_le cd) D hd len
    (ds.le.trans external) H.le)

/-- The actual source support may in addition be taken below K,
the least signed core. This is stronger than merely countable.
A genuine signed K-copy fixes the entire stage prefix. -/
theorem denied_below_signed_core (bs:b<S) (J:DeniedStep reg a b F) :
    ∃ G,DeniedStep reg a b G ∧ (∀ z∈G,z<leastCoreI reg) := by
  classical
  let K:=leastCoreI reg
  have bK:b<K:=bs.trans_le (stageOneI_le_leastCoreI reg)
  have cK:stepUp reg b≤K:=le_of_not_gt ((cov_step reg b).2 bK)
  obtain ⟨f,C,B⟩:=(leastCoreI_spec reg).2.2.1 F
  have fb:f b=b:=C.2.1 _ J.1 bK
  let G:=F.image f
  refine ⟨G,⟨fb ▸ Finset.mem_image_of_mem _ J.1,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    rcases lt_or_ge x K with xK|Kx
    · exact (J.2.1 _ hx).trans_eq (C.2.1 _ hx xK).symm
    · exact (J.2.1 _ J.1).trans
        (fb.symm.le.trans (C.1 _ J.1 _ hx (bK.trans_le Kx)).le)
  · intro g Q L
    have sub (x) (hx:x∈F):f x∈G:=Finset.mem_image_of_mem _ hx
    exact J.2.2 _ ((copy_param C cK).comp sub Q) (fun _ hx=>L _ (sub _ hx))
  · intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact B _ hx

#print axioms actual_component_alternative
#print axioms terminal_component_external_excluded
#print axioms denied_below_signed_core
end LogicUnity.CrossRepo.DotIClosureRelativeReach
