import LogicUnity.CrossRepo.ImageCoreCrossingLossSpectrum
import LogicUnity.CrossRepo.ImageCoreAllStrideCovBlockAndSpectrumPinning

/-!
# Finite choices for a coordinate force it to be fixed in every signed copy
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- A finite support fixes x in all signed copies respecting the
parameters below a. The images have no upper bound. -/
def RigidOver (a x : Ω) :=
  ∃ F : Finset Ω, x ∈ F ∧ ∀ f, Copy a F f → f x = x

theorem copy_injective (k : Copy a F f) (i : x ∈ F) (j : y ∈ F) (e : f x = f y) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  exacts [((k.1 _ i _ j l).ne e).elim,l,((k.1 _ j _ i l).ne e.symm).elim]

theorem rigid_of_bounded (s : Covers a b) (i : x ∈ F)
    (w : ∀ f, Copy a F f → (∀ y ∈ F, f y < b) → f x = x) : RigidOver a x := by
  refine ⟨F,i,?_⟩
  intro f k
  obtain ⟨g,t,m⟩ := s (F ∪ F.image f)
  have u : F ⊆ F ∪ F.image f := Finset.subset_union_left
  have j (y) (o : y ∈ F) : f y ∈ F ∪ F.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ o)
  have e := w g (copy_mono_subset t u) (fun _ h => m _ (u h))
  have h := w _ (k.comp j t) (fun _ o => m _ (j _ o))
  exact copy_injective t (j _ i) (u i) (h.trans e.symm)

theorem rigid_of_finite (s : Covers a b) (i : x ∈ F)
    (w : ∀ f, Copy a F f → (∀ y ∈ F, f y < b) → f x ∈ G) : RigidOver a x := by
  classical
  let U := G.filter fun y => ∃ f, Copy a F f ∧ (∀ z ∈ F, f z < b) ∧ f x = y
  have each (y : U) : ∃ f, Copy a F f ∧ f x = y.1 := by
    obtain ⟨f,t,_,e⟩ := (Finset.mem_filter.mp y.prop).2
    exact ⟨f,t,e⟩
  choose g h e using each
  let H := F ∪ U ∪ U.attach.biUnion (fun y => F.image (g y))
  have u : F ⊆ H := Finset.subset_union_left.trans Finset.subset_union_left
  have l : U ⊆ H := Finset.subset_union_right.trans Finset.subset_union_left
  apply rigid_of_bounded s (u i)
  intro f k m
  have maps (y) (j : y ∈ U) : f y ∈ U := by
    let q : U := ⟨y,j⟩
    have t (z) (o : z ∈ F) : g q z ∈ H := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q,Finset.mem_attach ..,Finset.mem_image_of_mem _ o⟩)
    have r := (h q).comp t k
    have v (z) (o : z ∈ F) : (f ∘ g q) z < b := m _ (t _ o)
    have a : (f ∘ g q) x = f y := congrArg f (e q)
    exact Finset.mem_filter.mpr ⟨a ▸ w _ r v,_,r,v,a⟩
  have mx : f x ∈ U := by
    have t := copy_mono_subset k u
    have z (y) (j : y ∈ F) := m _ (u j)
    exact Finset.mem_filter.mpr ⟨w _ t z,_,t,z,rfl⟩
  have r := ImageCoreAllStrideCovBlockAndSpectrumPinning.strictMono_eq_id_of_finset_mapsTo
    (fun _ j _ j' => k.1 _ (l j) _ (l j')) maps
  exact copy_injective k (l mx) (u i) (r _ mx)

theorem flexible_avoid (s : Covers a b) (v : ¬RigidOver a x) (F G : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ y ∈ F, f y < b) ∧ f x ∉ G := by
  by_contra! k
  exact v (rigid_of_finite (G:=G) s (Finset.mem_insert_self x F)
    fun _ m h => k _ (copy_mono_subset m (Finset.subset_insert ..))
      (fun _ i => h _ (Finset.mem_insert_of_mem i)))

#print axioms copy_injective
#print axioms rigid_of_bounded
#print axioms rigid_of_finite
#print axioms flexible_avoid

end LogicUnity.CrossRepo.ImageCoreCofinalLift
