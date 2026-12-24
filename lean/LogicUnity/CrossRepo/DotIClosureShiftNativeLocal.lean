
import LogicUnity.CrossRepo.DotIClosureShiftNativePull

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c u v : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

/-- A genuine native local contraction repairs all escaped outputs at
once. Its support is the whole finite image of the reflected test.
No signed preservation and no inverse on the missing interval. -/
theorem refl_pull_local (s : IntervalShift a t b f)
    (P : LowerPositive f c) (L : Local a c (f c))
    (Z : ∀ z∈xs,z<c)
    (pins : ∀ i u v, xs[i]?=some u → xs[i+l]?=some v → u<a)
    (params : ∀ y, (∀ z∈xs,y<z) → y<a)
    (R : Refl (BelowR Fact (f c)) (xs.map f) (f c) l) :
    Refl (BelowR Fact c) xs c l := by
  classical
  intro F LF
  have Z' : ∀ z∈xs.map f,z<f c := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact s.strict (Z _ hx)
  have LF' : ∀ z∈F.image f,z<f c := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact s.strict (LF _ hx)
  obtain ⟨h,bd,mono,fix,pin,keep⟩:=bounded_refl Z' R LF'
  let G := (F.image f).image h
  have GZ : ∀ z∈G,z<f c := by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
    exact bd _ hy
  obtain ⟨g,Q,QZ⟩:=L G GZ
  have onF (y : Ω) (hy : y∈F) : f y∈F.image f := Finset.mem_image_of_mem _ hy
  have onG (y : Ω) (hy : y∈F) : h (f y)∈G := Finset.mem_image_of_mem _ (onF _ hy)
  refine ⟨g∘h∘f,?_,?_,?_,?_⟩
  · intro y hy z hz yz
    exact Q.1 _ (onG _ hy) _ (onG _ hz) (mono _ (onF _ hy) _ (onF _ hz) (s.strict yz))
  · intro y hy Y
    have ya := params _ Y
    have e : h (f y)=y := (fix _ (onF _ hy) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact s.strict (Y _ hx))).trans (s.fixed _ (.inl ya))
    change g (h (f y))=y
    rw [e]
    exact Q.2.1 _ (e ▸ onG _ hy) ya
  · intro i x y X Y hy
    have xa := pins _ _ _ X Y
    have e : h (f y)=x := (pin i (f x) (f y) (by simp [List.getElem?_map,X])
      (by simp [List.getElem?_map,Y]) (onF _ hy)).trans (s.fixed _ (.inl xa))
    change g (h (f y))=x
    rw [e]
    exact Q.2.1 _ (e ▸ onG _ hy) xa
  · intro zs n old supp
    have M := keep (zs.map f) n (P _ _ (fun z hz=>LF _ (supp _ hz)) old.1) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact onF _ (supp _ hx))
    have M' := Q.2.2 ((zs.map f).map h) n (by
      intro z hz
      rw [List.map_map] at hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact onG _ (supp _ hx)) M
    refine ⟨by simpa only [List.map_map,Function.comp_assoc] using M',?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
    exact QZ _ (onG _ (supp _ hy))

theorem Anchored.pin_lt (A : Anchored a xs l) (len : xs.length≤2*l) :
    ∀ i x y, xs[i]?=some x → xs[i+l]?=some y → x<a := by
  intro i x y X Y
  have ix : i<xs.length := List.getElem?_eq_some_iff.mp X |>.choose
  have iy : i+l<xs.length := List.getElem?_eq_some_iff.mp Y |>.choose
  have eq : xs[i]'ix=x := (List.getElem?_eq_some_iff.mp X).choose_spec
  apply A.left
  have j : i<(xs.take l).length := by simp;omega
  rw [←eq]
  have e : (xs.take l)[i]'j=xs[i]'ix := List.getElem_take ..
  exact e ▸ List.getElem_mem j

theorem Anchored.param_lt (A : Anchored a xs l) :
    ∀ y, (∀ z∈xs,y<z) → y<a := by
  intro y K
  obtain ⟨z,hz,za⟩:=A.oldRight
  exact (K _ (List.mem_of_mem_drop hz)).trans za


#print axioms refl_pull_local
#print axioms Anchored.pin_lt
#print axioms Anchored.param_lt
end LogicUnity.CrossRepo.DotIClosureShiftNative
