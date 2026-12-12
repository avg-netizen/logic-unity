import LogicUnity.CrossRepo.TowerEval

/-! The canonical code of a lifted ordinal uses the images of its original atoms. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private theorem reify_lift {H : EpsilonAtom → O} (he : ∀ i,(ω:O)^H i=H i)
    (t : EpsTerm EpsilonAtom) (tv : t.Valid H) :
    ∃ u : EpsTerm EpsilonAtom, u.Valid Subtype.val ∧ u.val Subtype.val=t.val H ∧
      u.support=t.support.image (fun i => ⟨H i,he i⟩) ∧
      (u.IsAtom → t.IsAtom) ∧ (u=.zero → t=.zero) := by
  induction t with
  | zero => exact ⟨.zero,trivial,rfl,by simp [EpsTerm.support],id,id⟩
  | eps i => exact ⟨.eps ⟨H i,he i⟩,trivial,rfl,by simp [EpsTerm.support],id,by simp⟩
  | node e n r eh rh =>
    obtain ⟨u,uv,ue,us,ua,_⟩ := eh tv.1
    obtain ⟨v,vv,vr,vs,_,vz⟩ := rh tv.2.1
    refine ⟨.node u n v,⟨uv,vv,tv.2.2.1,?_,?_⟩,?_,?_,id,by simp⟩
    · rw [ue,vr]
      exact tv.2.2.2.1
    · rintro ⟨a,n1,z⟩
      exact tv.2.2.2.2 ⟨ua a,n1,vz z⟩
    · rw [EpsTerm.val,EpsTerm.val,ue,vr]
    · simp only [EpsTerm.support,Finset.image_union,us,vs]

theorem liftEps_support {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) (l : O) (i : EpsilonAtom)
    (hi : i ∈ (EpsTerm.code (liftEps H l)).support) :
    ∃ j ∈ (EpsTerm.code l).support, H j=i.val := by
  have mono : StrictMono (Subtype.val : EpsilonAtom → O) := fun _ _ h => h
  have eps (j : EpsilonAtom) : (ω:O)^j.val=j.val := j.property
  have tv := EpsTerm.transfer_valid mono hm eps he _ (EpsTerm.code_valid l)
  obtain ⟨u,uv,ue,us,_,_⟩ := reify_lift he (EpsTerm.code l) tv
  have eq : EpsTerm.code (liftEps H l)=u :=
    (EpsTerm.compare_valid mono eps _ _ (EpsTerm.code_valid _) uv).2.mp
      ((EpsTerm.val_code _).trans ue.symm)
  rw [eq,us] at hi
  obtain ⟨j,hj,ji⟩ := Finset.mem_image.mp hi
  exact ⟨j,hj,congrArg Subtype.val ji⟩

end LogicUnity.CrossRepo
