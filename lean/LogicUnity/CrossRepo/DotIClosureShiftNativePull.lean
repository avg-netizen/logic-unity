
import LogicUnity.CrossRepo.DotIClosureShiftNativeTail

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c u v : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

/-- Forward preservation alone below the roof, not signed exactness. -/
def LowerPositive (f : Ω→Ω) (c : Ω) : Prop :=
  ∀ zs n, (∀ z∈zs,z<c) → Fact zs n → Fact (zs.map f) n

/-- Pull a genuine reflection back at a fixed roof. Unlike literal
conjugation, this needs no range condition on the output: use the
image reply after precomposing the finite input with f. The sole
geometric requirement is that f fixes the target pins and the
parameters that the original reflection must fix. -/
theorem refl_pull_fixed (sf : StrictMono f) (fc : f c=c)
    (P : LowerPositive f c)
    (Z : ∀ z∈xs,z<c)
    (pins : ∀ i u v, xs[i]?=some u → xs[i+l]?=some v → f u=u)
    (params : ∀ y, (∀ z∈xs,y<z) → f y=y)
    (R : Refl (BelowR Fact (f c)) (xs.map f) (f c) l) :
    Refl (BelowR Fact c) xs c l := by
  classical
  intro F LF
  have Z' : ∀ z∈xs.map f,z<f c := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact sf (Z _ hx)
  have LF' : ∀ z∈F.image f,z<f c := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact sf (LF _ hx)
  obtain ⟨h,bd,mono,fix,pin,keep⟩:=bounded_refl Z' R LF'
  have onF (y : Ω) (hy : y∈F) : f y∈F.image f := Finset.mem_image_of_mem _ hy
  refine ⟨h∘f,?_,?_,?_,?_⟩
  · intro y hy z hz yz
    exact mono _ (onF _ hy) _ (onF _ hz) (sf yz)
  · intro y hy L
    change h (f y)=y
    refine (fix _ (onF _ hy) ?_).trans (params _ L)
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact sf (L _ hx)
  · intro i x y X Y hy
    change h (f y)=x
    exact (pin i (f x) (f y) (by simp [List.getElem?_map,X])
      (by simp [List.getElem?_map,Y]) (onF _ hy)).trans (pins _ _ _ X Y)
  · intro zs n old supp
    have M := keep (zs.map f) n (P _ _ (fun z hz=>LF _ (supp _ hz)) old.1) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact onF _ (supp _ hx))
    refine ⟨by simpa only [List.map_map] using M,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
    exact (bd _ (onF _ (supp _ hy))).trans_eq fc

/-- Suitable rows for this pullback: all left labels and at least one
right label are fixed. A second right label lies in the moving tail. -/
structure Anchored (a : Ω) (xs : List Ω) (l : ℕ) : Prop where
  left : ∀ z∈xs.take l,z<a
  oldRight : ∃ z∈xs.drop l,z<a
  newRight : ∃ z∈xs.drop l,a≤z

theorem Anchored.pins (s : IntervalShift a t b f) (A : Anchored a xs l)
    (len : xs.length≤2*l) :
    ∀ i x y, xs[i]?=some x → xs[i+l]?=some y → f x=x := by
  intro i x y X Y
  have ix : i<xs.length := List.getElem?_eq_some_iff.mp X |>.choose
  have iy : i+l<xs.length := List.getElem?_eq_some_iff.mp Y |>.choose
  have eq : xs[i]'ix=x := (List.getElem?_eq_some_iff.mp X).choose_spec
  refine s.fixed _ (.inl (A.left _ ?_))
  have j : i<(xs.take l).length := by simp;omega
  rw [←eq]
  have e : (xs.take l)[i]'j=xs[i]'ix := List.getElem_take ..
  exact e ▸ List.getElem_mem j

theorem Anchored.params (s : IntervalShift a t b f) (A : Anchored a xs l) :
    ∀ y, (∀ z∈xs,y<z) → f y=y := by
  intro y K
  obtain ⟨z,hz,za⟩:=A.oldRight
  exact s.fixed _ (.inl ((K _ (List.mem_of_mem_drop hz)).trans za))

#print axioms refl_pull_fixed
#print axioms Anchored.pins
#print axioms Anchored.params
end LogicUnity.CrossRepo.DotIClosureShiftNative
