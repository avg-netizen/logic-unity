import LogicUnity.CrossRepo.ImageCoreCrossingRoomMotion

/-!
# A sufficient positive core test using open intervals at a cut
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

include reg in
/-- A pin whose open interval carries G already provides a positive
copy compatible with any parameters below the cut. -/
theorem Cut.room_copy (c : Cut a) (v : PinRoom G a)
    (lo : ∀ x ∈ F, x < a) (hi : ∀ x ∈ G, a ≤ x) :
    ∃ g, PosCopy a (F ∪ G) g ∧ ∀ x ∈ F ∪ G, g x < a := by
  obtain ⟨q,w,f,t,m,j⟩ := v
  have k : PosCopy a G f := ⟨m,fun _ i l => (l.not_ge (hi _ i)).elim,j⟩
  have test (y) (i : y ∈ G) : Tests F y (f y) := by
    intro xs l z
    have h := c.descend reg le_rfl (hi _ i) (fun _ s => lo _ (z.1 _ s)) z.2
    exact ⟨z.1,lift_fact (w.reach.trim (t _ i).1 (t _ i).2.le) h⟩
  let g (x) := if x < a then x else f x
  have y : PosCopy a (F ∪ G) g :=
    c.paste lo hi (fun _ i _ s => (lo _ i).trans_le (t _ s).1) k test
  have small (x) (i : x ∈ (F ∪ G).image g) : x < q := by
    obtain ⟨z,b,rfl⟩ := Finset.mem_image.mp i
    unfold g
    split
    · exact lt_trans (by assumption) w.lt
    rename_i h
    exact (t _ ((Finset.mem_union.mp b).resolve_left (fun r => h (lo _ r)))).2
  obtain ⟨h,s,e⟩ := w.reach.2 _ small
  have sub (x) (i : x ∈ F ∪ G) := Finset.mem_image_of_mem g i
  exact ⟨_,posCopy_comp le_rfl y sub s,fun _ i => e _ (sub _ i)⟩

include reg in
theorem Cut.core_of_rooms (c : Cut a)
    (v : ∀ G : Finset Ω, (∀ x ∈ G, a ≤ x) → PinRoom G a) : PosCoreI a := by
  intro A
  let F := A.filter (· < a)
  let G := A.filter (a ≤ ·)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have sub : A ⊆ F ∪ G := fun x i => by simp [F,G,i,lt_or_ge x a]
  obtain ⟨_,j,k⟩ := c.room_copy reg (v G hi) lo hi
  exact ⟨_,posCopy_mono_subset j sub,fun _ i => k _ (sub i)⟩

include reg in
theorem Cut.core_of_ages (c : Cut a) (t : Active a)
    (v : ∀ y, a < y → Cut y → UpperAge a y) : PosCoreI a :=
  c.core_of_rooms reg ((upper_rooms_iff reg c t).mpr v)

/-- Every active cut below the first positive core has a later cut
which omits some whole finite upper diagram, even allowing the first
coordinate to move. -/
theorem Cut.missing_age (c : Cut a) (t : Active a) (ad : a < D) :
    ∃ y, a < y ∧ Cut y ∧ ¬UpperAge a y := by
  by_contra! n
  exact ad.not_ge (leastPosCoreI_le reg (c.core_of_ages reg t n))

#print axioms Cut.room_copy
#print axioms Cut.core_of_rooms
#print axioms Cut.core_of_ages
#print axioms Cut.missing_age

end LogicUnity.CrossRepo.ImageCoreCofinalLift
