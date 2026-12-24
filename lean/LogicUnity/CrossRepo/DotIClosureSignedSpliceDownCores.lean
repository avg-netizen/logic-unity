
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownFan
import LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q a : Ω} {U : Ultrafilter (Ω→Ω)}
variable {xs : List Ω} {l k : ℕ}

/-- A signed cover into a reached stage already gives a positive
core at the starting parameter. This is a full global cover,
not just a finite stage estimate. -/
theorem posCore_of_reach_cover (R : Reach b S) (C : Covers b S) :
    PosCoreI b := by
  intro F
  obtain ⟨f,J,B⟩:=C F
  have Q (z) (hz : z∈F.image f) : z<S := by
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
    exact B _ hy
  obtain ⟨g,K,D⟩:=R.2 (F.image f) Q
  have sub (z) (hz : z∈F) : f z∈F.image f := Finset.mem_image_of_mem _ hz
  exact ⟨g∘f,posCopy_comp le_rfl (posCopy_of_copy J) sub K,fun _ j=>D _ (sub _ j)⟩

/-- Pin-predecessors of a positive core are not simply active:
they are positive cores in the same ambient order. -/
theorem pin_positive_predecessor {r : Ω} (C : PosCoreI b) (P : Pin r b) :
    PosCoreI r := by
  obtain ⟨z,T⟩:=P
  exact posCoreI_of_fact_triple_to_posCoreI C (triple_shape T).1 T

/-- Actual downward pinned images form positive cores whenever the
source parameter is a positive core. -/
theorem down_core_images (v : SignedLimit b S U) (C : PosCoreI b)
    (K : ∀ᶠ f in U.toFilter,Pin (f b) b) :
    ∀ᶠ f in U.toFilter, PosCoreI (f b) ∧ Pin (f b) b :=
  K.mono fun _ P=>⟨pin_positive_predecessor C P,P⟩

/-- Apply to the actual offending mixed row, in the full geometry
where DownPin proved pinned images. A positive core b and
cofinally many strictly earlier positive cores are forced. -/
theorem down_mixed_cores (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (ab : a<b)
    (cover : Covers b S)
    (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (hd : xs.head?=some b) (len : l+2≤xs.length)
    (external : q∈xs.dropLast) (qS : S≤q)
    (pos : 0<k) (idx : k*l+2≤xs.length)
    (high : c≤xs[k*l]'(by omega))
    (C : ∀ᶠ f in U.toFilter,Changed c xs l id f) :
    PosCoreI b ∧ ∀ t<b,∃ r,t<r ∧ r<b ∧ PosCoreI r ∧ Pin r b := by
  obtain ⟨R,K⟩:=down_mixed_pinning reg u v ab down hd len external qS pos idx high C
  have B := posCore_of_reach_cover reg R cover
  refine ⟨B,?_⟩
  intro t tb
  obtain ⟨f,⟨Q,P⟩,fix,mono⟩:=((down_core_images reg v B K).and
    ((v.fix_before reg tb).and (v.preserve_lt reg tb))).exists
  exact ⟨f b,fix.symm.trans_lt mono,P.lt,Q,P⟩

#print axioms posCore_of_reach_cover
#print axioms pin_positive_predecessor
#print axioms down_core_images
#print axioms down_mixed_cores
end LogicUnity.CrossRepo.DotIClosureSignedSplice
