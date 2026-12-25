import LogicUnity.CrossRepo.DotIClosurePositiveRepairComponent
import LogicUnity.CrossRepo.ImageCoreCrossingSignedBounds

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
/-- A finite support fixes x in all positive copies respecting the
parameters below a. The images have no upper bound. -/
def PosRigidOver (a x : Ω) :=
  ∃ F : Finset Ω, x ∈ F ∧ ∀ f, PosCopy a F f → f x = x

theorem poscopy_injective (k : PosCopy a F f) (i : x ∈ F) (j : y ∈ F) (e : f x = f y) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  exacts [((k.1 _ i _ j l).ne e).elim,l,((k.1 _ j _ i l).ne e.symm).elim]

theorem pos_rigid_of_bounded (s : PosCovers a b) (i : x ∈ F)
    (w : ∀ f, PosCopy a F f → (∀ y ∈ F, f y < b) → f x = x) : PosRigidOver a x := by
  refine ⟨F,i,?_⟩
  intro f k
  obtain ⟨g,t,m⟩ := s (F ∪ F.image f)
  have u : F ⊆ F ∪ F.image f := Finset.subset_union_left
  have j (y) (o : y ∈ F) : f y ∈ F ∪ F.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ o)
  have e := w g (posCopy_mono_subset t u) (fun _ h => m _ (u h))
  have h := w _ (posCopy_comp le_rfl k j t) (fun _ o => m _ (j _ o))
  exact poscopy_injective t (j _ i) (u i) (h.trans e.symm)

theorem pos_rigid_of_finite (s : PosCovers a b) (i : x ∈ F)
    (w : ∀ f, PosCopy a F f → (∀ y ∈ F, f y < b) → f x ∈ G) : PosRigidOver a x := by
  classical
  let U := G.filter fun y => ∃ f, PosCopy a F f ∧ (∀ z ∈ F, f z < b) ∧ f x = y
  have each (y : U) : ∃ f, PosCopy a F f ∧ f x = y.1 := by
    obtain ⟨f,t,_,e⟩ := (Finset.mem_filter.mp y.prop).2
    exact ⟨f,t,e⟩
  choose g h e using each
  let H := F ∪ U ∪ U.attach.biUnion (fun y => F.image (g y))
  have u : F ⊆ H := Finset.subset_union_left.trans Finset.subset_union_left
  have l : U ⊆ H := Finset.subset_union_right.trans Finset.subset_union_left
  apply pos_rigid_of_bounded s (u i)
  intro f k m
  have maps (y) (j : y ∈ U) : f y ∈ U := by
    let q : U := ⟨y,j⟩
    have t (z) (o : z ∈ F) : g q z ∈ H := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q,Finset.mem_attach ..,Finset.mem_image_of_mem _ o⟩)
    have r := posCopy_comp le_rfl (h q) t k
    have v (z) (o : z ∈ F) : (f ∘ g q) z < b := m _ (t _ o)
    have a : (f ∘ g q) x = f y := congrArg f (e q)
    exact Finset.mem_filter.mpr ⟨a ▸ w _ r v,_,r,v,a⟩
  have mx : f x ∈ U := by
    have t := posCopy_mono_subset k u
    have z (y) (j : y ∈ F) := m _ (u j)
    exact Finset.mem_filter.mpr ⟨w _ t z,_,t,z,rfl⟩
  have r := ImageCoreAllStrideCovBlockAndSpectrumPinning.strictMono_eq_id_of_finset_mapsTo
    (fun _ j _ j' => k.1 _ (l j) _ (l j')) maps
  exact poscopy_injective k (l mx) (u i) (r _ mx)

theorem pos_flexible_avoid (s : PosCovers a b) (v : ¬PosRigidOver a x) (F G : Finset Ω) :
    ∃ f, PosCopy a F f ∧ (∀ y ∈ F, f y < b) ∧ f x ∉ G := by
  by_contra! k
  exact v (pos_rigid_of_finite (G:=G) s (Finset.mem_insert_self x F)
    fun _ m h => k _ (posCopy_mono_subset m (Finset.subset_insert ..))
      (fun _ i => h _ (Finset.mem_insert_of_mem i)))

#print axioms pos_rigid_of_bounded
#print axioms pos_rigid_of_finite
#print axioms pos_flexible_avoid
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
