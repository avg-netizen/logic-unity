
import LogicUnity.CrossRepo.DotIClosureSignedSpliceEvExact
import LogicUnity.CrossRepo.DotIClosureShiftNativeReflect

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c q : Ω} {W : List Ω} {l : ℕ}
variable {F G : Finset Ω} {σ h : Ω→Ω}

/-- Genuine finite pullback of a native test. Global strictness and
global lower exactness are not assumed: the signed copy only has to
be exact on one finite support containing row labels, test points,
and possible preimages of the finitely many outputs. -/
theorem pull_test_finite (C : Copy c G σ)
    (lo : ∀ z∈G,z<q) (top : ∀ z∈G,σ z<σ q)
    (sub : F⊆G) (row : ∀ z∈W,z∈G)
    (T : Test (BelowR Fact (σ q)) (W.map σ) l (F.image σ) h)
    (range : ∀ z∈F,h (σ z)∈G.image σ) :
    ∃ k,Test (BelowR Fact q) W l F k := by
  classical
  let k (z : Ω) := if E : ∃ x∈G,σ x=h (σ z) then E.choose else z
  have E (z) (hz : z∈F) : ∃ x∈G,σ x=h (σ z) := Finset.mem_image.mp (range _ hz)
  have onG (z) (hz : z∈F) : k z∈G := by
    simp only [k,dif_pos (E _ hz)]
    exact (E _ hz).choose_spec.1
  have eq (z) (hz : z∈F) : σ (k z)=h (σ z) := by
    simp only [k,dif_pos (E _ hz)]
    exact (E _ hz).choose_spec.2
  have onF (z) (hz : z∈F) : σ z∈F.image σ := Finset.mem_image_of_mem _ hz
  have reflect (x y) (hx : x∈G) (hy : y∈G) (xy : σ x<σ y) : x<y := by
    by_contra! L
    rcases L.eq_or_lt with e|e
    · exact xy.ne (congrArg σ e.symm)
    exact xy.asymm (C.1 _ hy _ hx e)
  refine ⟨k,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    apply reflect _ _ (onG _ hx) (onG _ hy)
    rw [eq _ hx,eq _ hy]
    exact T.1 _ (onF _ hx) _ (onF _ hy) (C.1 _ (sub hx) _ (sub hy) xy)
  · intro x hx P
    apply copy_injective C (onG _ hx) (sub hx)
    rw [eq _ hx]
    apply T.2.1 _ (onF _ hx)
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz
    exact C.1 _ (sub hx) _ (row _ hy) (P _ hy)
  · intro i x y X Y hy
    have xm : x∈G := row _ (List.mem_of_getElem? X)
    apply copy_injective C (onG _ hy) xm
    rw [eq _ hy]
    exact T.2.2.1 i (σ x) (σ y) (by simp [List.getElem?_map,X])
      (by simp [List.getElem?_map,Y]) (onF _ hy)
  · intro zs n old supp
    have onS (z) (hz : z∈zs) : z∈G := sub (supp _ hz)
    have source : BelowR Fact (σ q) (zs.map σ) n :=
      ⟨(C.2.2 _ _ onS).mp old.1,fun z hz=>by
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
        exact top _ (onS _ hx)⟩
    have V := T.2.2.2 _ _ source (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact onF _ (supp _ hx))
    have m : (zs.map k).map σ=(zs.map σ).map h := by
      simp only [List.map_map]
      exact List.map_congr_left fun z hz=>eq _ (supp _ hz)
    have subK (z) (hz : z∈zs.map k) : z∈G := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact onG _ (supp _ hx)
    exact ⟨(C.2.2 _ _ subK).mpr (m.symm ▸ V.1),fun z hz=>lo _ (subK _ (List.mem_of_getLast? hz))⟩

#print axioms pull_test_finite
end LogicUnity.CrossRepo.DotIClosureSignedSplice
