import LogicUnity.Lanes.AstraC3.BinaryRange
import LogicUnity.Lanes.AstraC3.Rank
namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

abbrev blockImage (M : Block) := LinearMap.range M.mulVecLin
def injectsOn (M : Block) (U : Submodule ℝ V4) := ∀ v ∈ U, M *ᵥ v = 0 → v = 0
def invOn (M : Block) (U : Submodule ℝ V4) := acts M U ∧ injectsOn M U
def allInv (F T A B C : Block) (U : Submodule ℝ V4) :=
  invOn F U ∧ invOn T U ∧ invOn A U ∧ invOn B U ∧ invOn C U

theorem allInv_of_three {F T A B C : Block} {U : Submodule ℝ V4} (eq : RadixRelations F T A B C)
    (f : invOn F U) (t : invOn T U) (a : invOn A U) (b : acts B U) (c : acts C U) :
    allInv F T A B C U := by
  have ib : injectsOn B U := by
    intro v hv hz
    have h : A *ᵥ T *ᵥ v = 0 := by rw [mulVec_mulVec,← eq.f1,← mulVec_mulVec,hz,Matrix.mulVec_zero]
    exact t.2 _ hv (a.2 _ (t.1 _ hv) h)
  exact ⟨f,t,a,⟨b,ib⟩,c,fun v hv hz => f.2 _ hv (ib _ (f.1 _ hv) (by
    rw [mulVec_mulVec,← eq.f2,← mulVec_mulVec,hz,Matrix.mulVec_zero]))⟩

theorem regular_injects {M : Block} (hd : M.det ≠ 0) (U : Submodule ℝ V4) : injectsOn M U :=
  fun _ _ hz => Matrix.eq_zero_of_mulVec_eq_zero hd hz

private theorem sur {M : Block} (h : M.det ≠ 0) : Function.Surjective M.mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

theorem onto_intertwiner {L B C F : Block} (rel : L*B = C*F) (hf : F.det ≠ 0) :
    ∀ v ∈ blockImage C, ∃ w ∈ blockImage B, L *ᵥ w = v := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := sur hf v
  exact ⟨B *ᵥ w,⟨w,rfl⟩, by rw [mulVec_mulVec,rel,← mulVec_mulVec,hw];rfl⟩

theorem into_intertwiner {L B C F : Block} (rel : L*B = C*F) :
    ∀ v ∈ blockImage B, L *ᵥ v ∈ blockImage C := by
  rintro _ ⟨w,rfl⟩
  exact ⟨F *ᵥ w, by change C *ᵥ F *ᵥ w = L *ᵥ B *ᵥ w;rw [mulVec_mulVec,← rel,← mulVec_mulVec]⟩

theorem inv_of_onto {M : Block} {U : Submodule ℝ V4} (act : acts M U)
    (onto : ∀ v ∈ U, ∃ w ∈ U, M *ᵥ w = v) : invOn M U := by
  have s : Function.Surjective (M.mulVecLin.restrict act) := by
    intro y
    obtain ⟨v,hv,e⟩ := onto _ y.property
    exact ⟨⟨v,hv⟩,Subtype.ext e⟩
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=M.mulVecLin.restrict act) rfl).mpr s
  exact ⟨act,fun v hv hz => congrArg Subtype.val (i (show M.mulVecLin.restrict act ⟨v,hv⟩ =
    M.mulVecLin.restrict act 0 by rw [map_zero];exact Subtype.ext hz))⟩

theorem eq_img {M N : Block} (inc : blockImage M ≤ blockImage N) (rk : N.rank ≤ M.rank) :
    blockImage M = blockImage N := Submodule.eq_of_le_of_finrank_le inc rk

/-- If the three trits have rank three and binary zero is regular, both binary
digits are automorphisms on the common three-dimensional image of the trits. -/
theorem equal_trit_images {F T A B C : Block} (rel : RadixRelations F T A B C)
    (hf : F.det ≠ 0) (ra : A.rank = 3) (rb : B.rank = 3) (rc : C.rank = 3) :
    blockImage B = blockImage A ∧ blockImage C = blockImage A ∧ invOn T (blockImage A) := by
  obtain ⟨_,_,b,c⟩ := ternary_image_step rel hf (U:=⊤) (fun _ _ => trivial) (fun _ _ => trivial)
  have ba : blockImage B = blockImage A := eq_img (by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,_,e⟩ := b w Submodule.mem_top;exact ⟨v,e⟩) (by rw [ra,rb])
  have ca : blockImage C = blockImage A := eq_img (by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,_,e⟩ := c w Submodule.mem_top;exact ⟨v,e⟩) (by rw [ra,rc])
  have into := into_intertwiner rel.t1
  have onto := onto_intertwiner rel.t1 hf
  rw [ba,ca] at into onto
  exact ⟨ba,ca,inv_of_onto into onto⟩

/-- If F and A are regular and T,B,C have common rank three, their common image
is a regular invariant space for all five digits. -/
theorem aligned_trit_image {F T A B C : Block} (rel : RadixRelations F T A B C)
    (hf : F.det ≠ 0) (ha : A.det ≠ 0) (rt : T.rank = 3) (rb : B.rank = 3) (rc : C.rank = 3) :
    allInv F T A B C (blockImage B) := by
  have tb : blockImage T = blockImage B := eq_img (by
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := sur ha v
    exact ⟨T *ᵥ w,by change B *ᵥ T *ᵥ w = T *ᵥ v;rw [mulVec_mulVec,← rel.t0,← mulVec_mulVec,hw]⟩) (by rw [rt,rb])
  have cb : blockImage C = blockImage B := eq_img (by
    intro v hv
    obtain ⟨w,_,e⟩ := onto_intertwiner rel.t1 hf _ hv
    rw [← tb];exact ⟨w,e⟩) (by rw [rc,rb])
  have f := into_intertwiner rel.f2
  have t := into_intertwiner rel.t1
  have onto := onto_intertwiner rel.t1 hf
  have a := into_intertwiner rel.f1.symm
  rw [cb] at f t onto
  rw [tb] at a
  apply allInv_of_three rel ⟨f,regular_injects hf _⟩ (inv_of_onto t onto) ⟨?_,regular_injects ha _⟩
    (fun v _ => ⟨v,rfl⟩) (fun v _ => cb ▸ (show C *ᵥ v ∈ blockImage C from ⟨v,rfl⟩))
  intro v hv
  rw [← tb] at hv
  obtain ⟨w,hw⟩ := hv
  have e : A *ᵥ v = F *ᵥ B *ᵥ w := by rw [← hw];change A *ᵥ T *ᵥ w = _;rw [mulVec_mulVec,← rel.f1,← mulVec_mulVec]
  rw [e];exact f _ ⟨w,rfl⟩

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.equal_trit_images
#print axioms LogicUnity.Lanes.AstraC3.aligned_trit_image
