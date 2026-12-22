import LogicUnity.CrossRepo.ImageCoreCrossingZetaEnum

/-!
# A finite rule for increasing forced depth and iterating it below a pin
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
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

variable {φ : Ordinal.{u} → Ordinal.{u}} {δ : Ordinal.{u}}

/-- In every positive image, extend any finite witness carried by
the first point below the second. The step is measured in φ indices. -/
structure Raises (φ : Ordinal.{u} → Ordinal.{u}) (δ : Ordinal.{u})
    (a b : Ω) (F : Finset Ω) : Prop where
  lt : a < b
  left : a ∈ F
  right : b ∈ F
  step : ∀ f, PosCopy O F f → ∀ α H, FullForces reg (φ α) (f a) H →
    (∀ y ∈ H, y < f b) → FullDepth reg (φ (α + δ)) (f a)

theorem Raises.image (v : Raises reg φ δ a b F) (k : PosCopy O F f) :
    Raises reg φ δ (f a) (f b) (F.image f) :=
  ⟨k.1 _ v.left _ v.right v.lt,Finset.mem_image_of_mem _ v.left,Finset.mem_image_of_mem _ v.right,
    fun g j => v.step (g ∘ f) (posCopy_comp le_rfl k (fun _ i => Finset.mem_image_of_mem f i) j)⟩

theorem FullForces.image (v : FullForces reg α a H) (k : PosCopy O H f) :
    FullForces reg α (f a) (H.image f) :=
  ⟨Finset.mem_image_of_mem _ v.1,fun g j =>
    v.2 (g ∘ f) (posCopy_comp le_rfl k (fun _ i => Finset.mem_image_of_mem f i) j)⟩

theorem Raises.force (v : Raises reg φ δ a b F) (k : FullForces reg (φ α) a H)
    (l : ∀ y ∈ H, y < b) : FullForces reg (φ (α+δ)) a (F ∪ H) := by
  refine ⟨Finset.mem_union_left _ v.left,fun f j => ?_⟩
  apply v.step _ (posCopy_mono_subset j Finset.subset_union_left) _
    _ (k.image reg (posCopy_mono_subset j Finset.subset_union_right))
  intro y i
  obtain ⟨y,o,rfl⟩ := Finset.mem_image.mp i
  exact j.1 _ (Finset.mem_union_right _ o) _ (Finset.mem_union_left _ v.right) (l _ o)

theorem Raises.repeat_below (v : Raises reg φ δ a b F) (k : FullForces reg (φ α) a H)
    (l : ∀ y ∈ H, y < b) (m : ∀ y ∈ F, y < c) (r : Reach b c) (n : ℕ) :
    ∃ G, FullForces reg (φ (α + δ * (n : Ordinal.{u}))) a G ∧ ∀ y ∈ G, y < b := by
  induction n with
  | zero => exact ⟨H,by simpa using k,l⟩
  | succ n ih =>
    obtain ⟨G,w,j⟩ := ih
    obtain ⟨f,t,u⟩ := r.2 (F ∪ G)
      (fun _ i => (Finset.mem_union.mp i).elim (m _) (fun e => (j _ e).trans_le r.1))
    have e := t.2.1 _ (Finset.mem_union_left _ v.left) v.lt
    have s := (v.force reg w j).image reg (posCopy_bot reg t)
    rw [e,add_assoc,← mul_add_one,← Nat.cast_succ] at s
    refine ⟨_,s,?_⟩
    intro y i
    obtain ⟨z,o,rfl⟩ := Finset.mem_image.mp i
    exact u _ o

theorem Raises.omega (v : Raises reg φ δ a b F) (k : FullForces reg (φ α) a H)
    (l : ∀ y ∈ H, y < b) (m : ∀ y ∈ F, y < c) (r : Reach b c)
    (q : Order.IsNormal φ) (d₀ : 0 < δ) : FullDepth reg (φ (α + δ * ω)) a := by
  have j : Order.IsNormal (fun β => φ (α + δ * β)) :=
    q.comp ((Ordinal.isNormal_add_right α).comp (Ordinal.isNormal_mul_right d₀))
  refine FullDepth.closed reg (φ:=fun β => φ (α + δ * β)) j Ordinal.isSuccLimit_omega0 ?_
  intro β e
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp e
  obtain ⟨G,w,_⟩ := v.repeat_below reg k l m r n
  exact w.2 id (posCopy_of_copy (copy_id _ _))

theorem raises_of_active (h : Fact [a,b,x] 1) (w : Fact [x,y,z] 1) :
    Raises reg zetaEnum 1 a b {a,b,x,y,z} := by
  refine ⟨(triple_shape h).1,by simp,by simp,?_⟩
  intro f k α H g l
  rw [zetaEnum_add_one]
  exact g.step reg (wide_of_active_roof reg (c:=f x) (d:=f y)
    (k.2.2 [a,b,x] 1 (by simp) h) ⟨f z,k.2.2 [x,y,z] 1 (by simp) w⟩) l

#print axioms Raises.image
#print axioms FullForces.image
#print axioms Raises.force
#print axioms Raises.repeat_below
#print axioms Raises.omega
#print axioms raises_of_active

end LogicUnity.CrossRepo.ImageCoreCofinalLift
