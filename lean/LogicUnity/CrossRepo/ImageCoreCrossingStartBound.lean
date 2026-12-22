import LogicUnity.CrossRepo.ImageCoreCrossingRoomMotion

/-!
# The least upper bound of possible signed starts is open on the left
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

/-- On one finite support the coordinate a is always sent strictly
below b. All images must be below the first signed stage. -/
def BoundsStart (a b : Ω) : Prop :=
  ∃ H : Finset Ω, a ∈ H ∧
    ∀ f, Copy O H f → (∀ x ∈ H, f x < S) → f a < b

structure StartBound (a b : Ω) : Prop where
  bound : BoundsStart reg a b
  least : ∀ t, BoundsStart reg a t → b ≤ t

theorem bounds_stage (a : Ω) : BoundsStart reg a S :=
  ⟨{a},Finset.mem_singleton_self _,fun _ _ h => h _ (Finset.mem_singleton_self _)⟩

theorem start_bound (a : Ω) : ∃ b, StartBound reg a b := by
  let U := {b | BoundsStart reg a b}
  have n : U.Nonempty := ⟨_,bounds_stage reg a⟩
  exact ⟨_,wellFounded_lt.min_mem U n,fun _ e => wellFounded_lt.min_le (s:=U) e⟩

theorem BoundsStart.before (v : BoundsStart reg a b) (u : Forces reg c a) : c < b := by
  obtain ⟨F,j,v⟩ := v
  obtain ⟨G,_,w⟩ := u
  obtain ⟨f,k,i⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 (F ∪ G)
  exact (w _ (copy_mono_subset k Finset.subset_union_right)
    (fun _ l => i _ (Finset.mem_union_right _ l))).trans_lt
    (v _ (copy_mono_subset k Finset.subset_union_left) (fun _ l => i _ (Finset.mem_union_left _ l)))

theorem BoundsStart.downward (v : BoundsStart reg a b) (l : x ≤ a) : BoundsStart reg x b := by
  rcases l.eq_or_lt with rfl|k
  · exact v
  obtain ⟨H,i,m⟩ := v
  have s := Finset.subset_insert x H
  have j := Finset.mem_insert_self x H
  exact ⟨insert x H,j,fun _ u w => (u.1 _ j _ (s i) k).trans
    (m _ (copy_mono_subset u s) (fun _ l => w _ (s l)))⟩

namespace StartBound
variable (v₀ : StartBound reg a b)
include v₀

theorem le_stage : b ≤ S := v₀.least _ (bounds_stage reg _)

theorem above (h : Guarded reg a a) : a < b := by
  obtain ⟨H,i,j⟩ := h
  exact v₀.bound.before reg ⟨H,i,fun f t _ => j f t⟩

theorem move (k : x < b) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ z ∈ F, f z < S) ∧ x ≤ f a := by
  let H := insert a F
  have m := Finset.subset_insert a F
  have h : ¬∀ f, Copy O H f → (∀ z ∈ H, f z < S) → f a < x :=
    fun w => k.not_ge (v₀.least _ ⟨H,Finset.mem_insert_self _ _,w⟩)
  push Not at h
  obtain ⟨f,j,s,l⟩ := h
  exact ⟨f,copy_mono_subset j m,fun _ i => s _ (m i),l⟩

/-- Copy the witness once before applying it again. This traps
every old coordinate strictly below b on a finite support of its own. -/
theorem below (k : x < b) : BoundsStart reg x b := by
  obtain ⟨F,i,j⟩ := v₀.bound
  obtain ⟨f,t,_,l⟩ := v₀.move reg k F
  refine BoundsStart.downward reg (a:=f a) ⟨F.image f,Finset.mem_image_of_mem _ i,?_⟩ l
  intro g w q
  exact j _ (t.comp (fun _ h => Finset.mem_image_of_mem _ h) w)
    (fun _ h => q _ (Finset.mem_image_of_mem _ h))

theorem not_forced (k : x < b) : ¬ Forces reg b x :=
  fun u => ((v₀.below reg k).before reg u).false

end StartBound

#print axioms bounds_stage
#print axioms start_bound
#print axioms BoundsStart.before
#print axioms BoundsStart.downward
#print axioms StartBound.le_stage
#print axioms StartBound.above
#print axioms StartBound.move
#print axioms StartBound.below
#print axioms StartBound.not_forced

end LogicUnity.CrossRepo.ImageCoreCofinalLift
