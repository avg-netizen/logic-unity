import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases
import LogicUnity.CrossRepo.ImageCoreCrossingPeakPin

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d v Y Z : Ω} {F G : Finset Ω} {f g : Ω → Ω}

/-- A pin-pivot challenge with no response of the required exact value. -/
def Failed (a b c : Ω) (F : Finset Ω) : Prop :=
  b ∈ F ∧ (∀ x ∈ F,x < c) ∧
  ¬ ∃ f, PosCopy a F f ∧ f b=a ∧ ∀ x ∈ F,f x<c

theorem failed_iff {a b c : Ω} (ab : a<b) (bc : b<c) :
    ¬Fact [a,b,c] 1 ↔ ∃ F,Failed a b c F := by
  rw [triple_iff ab bc]
  unfold Failed
  push Not
  rfl

theorem Failed.widen (h : Failed a b c F) (s : F ⊆ G) (bd : ∀ x ∈ G,x<c) :
    Failed a b c G := by
  refine ⟨s h.1,bd,?_⟩
  rintro ⟨f,k,e,t⟩
  exact h.2.2 ⟨f,posCopy_mono_subset k s,e,fun _ i=>t _ (s i)⟩

/-- Composition propagates the *same* obstruction to every first-copy response. -/
theorem Failed.image (h : Failed a Y Z F) (av : a≤v)
    (p : PosCopy v F f) (pin : f Y=v) (bd : ∀ x ∈ F,f x<Z) :
    Failed a v Z (F.image f) := by
  classical
  have sub (x) (m : x ∈ F) : f x ∈ F.image f := Finset.mem_image_of_mem _ m
  refine ⟨pin ▸ sub _ h.1,?_,?_⟩
  · intro x m
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp m
    exact bd _ j
  rintro ⟨g,q,e,t⟩
  apply h.2.2
  exact ⟨g ∘ f,posCopy_comp av p sub q,by simp [pin,e],fun _ j => t _ (sub _ j)⟩

/-- Any failed finite challenge at a pinned pivot must involve a
genuine new interior point, not only the original endpoints. -/
theorem Failed.interior (h : Failed a b c F) (p : Pin a b) :
    ∃ x ∈ F,b<x ∧ x<c := by
  by_contra! n
  have low : ∀ x ∈ F,x≤b := fun x m => le_of_not_gt fun e=>(n x m e).not_gt (h.2.1 _ m)
  obtain ⟨f,k,e,t⟩ := p.test low
  exact h.2.2 ⟨f,k,e, fun _ i => (t _ i).trans_lt (p.lt.trans (h.2.1 _ h.1))⟩

/-- All earlier roots can be challenged with one finite support. -/
theorem simultaneous_failed (U : Finset Ω) (hv : v<Y) (yz : Y<Z)
    (low : ∀ a ∈ U,a<v) (miss : ∀ a ∈ U,¬Fact [a,Y,Z] 1) :
    ∃ F : Finset Ω,Y∈F ∧ (∀ x∈F,x<Z) ∧ ∀ a∈U,Failed a Y Z F := by
  classical
  choose A h using (fun a : {a // a∈U} =>
    (failed_iff ((low a a.property).trans hv) yz).mp (miss a a.property))
  let F := insert Y (U.attach.biUnion A)
  have bd : ∀ x∈F,x<Z := by
    intro x j
    rcases Finset.mem_insert.mp j with e|e
    · exact e.symm ▸ yz
    obtain ⟨a,_,i⟩ := Finset.mem_biUnion.mp e
    exact (h a).2.1 _ i
  refine ⟨F,Finset.mem_insert_self _ _,bd,?_⟩
  intro a m
  let k : {a // a∈U} := ⟨a,m⟩
  apply (h k).widen _ bd
  intro x j
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k,Finset.mem_attach _ _,j⟩)

/-- Every first response preserves simultaneous failure and contains
a new *post-pivot* point for each earlier pinned root. -/
theorem linked_challenge (U : Finset Ω) (edge : Fact [v,Y,Z] 1)
    (pin : ∀ a∈U,Pin a v) (miss : ∀ a∈U,¬Fact [a,Y,Z] 1) :
    ∃ F : Finset Ω,Y∈F ∧ (∀ x∈F,x<Z) ∧
      (∃ f,PosCopy v F f ∧ f Y=v ∧ ∀ x∈F,f x<Z) ∧
      ∀ f,PosCopy v F f → f Y=v → (∀ x∈F,f x<Z) →
        ∀ a∈U,Failed a v Z (F.image f) ∧ ∃ x∈F,Y<x ∧ v<f x ∧ f x<Z := by
  classical
  have ⟨vy,yz⟩ := triple_shape edge
  obtain ⟨F,m,bd,h⟩ := simultaneous_failed U vy yz (fun _ i=>(pin _ i).lt) miss
  refine ⟨F,m,bd,(triple_iff vy yz).mp edge F m bd,?_⟩
  intro f p e q a i
  have fail := (h a i).image (pin a i).lt.le p e q
  refine ⟨fail,?_⟩
  obtain ⟨w,k,l,hz⟩ := fail.interior (pin a i)
  obtain ⟨x,j,rfl⟩ := Finset.mem_image.mp k
  have gt : Y<x := by
    by_contra! z
    rcases z.lt_or_eq with s|s
    · exact l.not_gt ((p.1 x j Y m s).trans_eq e)
    · exact l.ne (s ▸ e).symm
  exact ⟨x,j,gt,l,hz⟩

#print axioms failed_iff
#print axioms Failed.image
#print axioms Failed.interior
#print axioms simultaneous_failed
#print axioms linked_challenge
end LogicUnity.CrossRepo.DotIClosureLinked
