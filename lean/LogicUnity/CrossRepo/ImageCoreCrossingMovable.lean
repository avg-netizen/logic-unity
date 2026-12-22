import LogicUnity.CrossRepo.ImageCoreCrossingFloorPeak
import LogicUnity.CrossRepo.ImageCoreCrossingReplyChange

/-!
# The first cofinally movable coordinate with a fixed initial segment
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

/-- The support may include arbitrary earlier and later coordinates. -/
def Movable (a x : Ω) : Prop :=
  ∀ t < S, ∀ F, ∃ f, Copy a F f ∧ (∀ z ∈ F, f z < S) ∧ t < f x

structure FirstMovable (a b : Ω) : Prop where
  move : Movable reg a b
  first : ∀ x, Movable reg a x → b ≤ x

theorem copy_lower_parameter (v : Copy a F f) (k : r ≤ a) : Copy r F f :=
  ⟨v.1,fun _ i l => v.2.1 _ i (l.trans_le k),v.2.2⟩

theorem Movable.later (v : Movable reg a x) (h : x ≤ y) : Movable reg a y := by
  intro t l F
  rcases h.eq_or_lt with e|e
  · rw [← e];exact v t l F
  obtain ⟨f,j,k,m⟩ := v t l (insert x (insert y F))
  have s : F ⊆ insert x (insert y F) := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  exact ⟨_,copy_mono_subset j s,fun _ i => k _ (s i),
    m.trans (j.1 _ (by simp) _ (by simp) e)⟩

theorem movable_stage (v : Covers a S) : Movable reg a S := by
  intro t l F
  obtain ⟨d,e,u⟩ := guarded_below reg l
  obtain ⟨G,i,j⟩ := u
  obtain ⟨f,k,h⟩ := v (insert S (F ∪ G))
  have m : G ⊆ insert S (F ∪ G) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have s : F ⊆ insert S (F ∪ G) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have w := j f (copy_lower_parameter (copy_mono_subset k m) (botI_le reg _))
  exact ⟨_,copy_mono_subset k s,fun _ p => h _ (s p),
    w.trans_lt (k.1 _ (m i) _ (Finset.mem_insert_self ..) e)⟩

theorem first_movable (v : Covers a S) : ∃ b, FirstMovable reg a b := by
  let U := {x | Movable reg a x}
  have e : U.Nonempty := ⟨_,movable_stage reg v⟩
  exact ⟨_,wellFounded_lt.min_mem U e,fun _ h => wellFounded_lt.min_le (s:=U) h⟩

theorem FirstMovable.le_stage (w : FirstMovable reg a b) (v : Covers a S) : b ≤ S :=
  w.first _ (movable_stage reg v)

theorem FirstMovable.above (w : FirstMovable reg a b) (k : a ≤ S) : a ≤ b := by
  by_contra! h
  obtain ⟨f,j,_,m⟩ := w.move _ (h.trans_le k) {b}
  exact m.ne' (j.2.1 _ (by simp) h)

/-- Although movability is tested only inside S, an earlier coordinate
has a witness keeping it strictly below b even in unrestricted copies. -/
theorem FirstMovable.hold (w : FirstMovable reg a b) (k : x < b) :
    ∃ H : Finset Ω, x ∈ H ∧ ∀ f, Copy a H f → f x < b := by
  have h : ¬Movable reg a x := fun u => k.not_ge (w.first _ u)
  unfold Movable at h
  push Not at h
  obtain ⟨t,l,F,m⟩ := h
  have i := Finset.subset_insert x F
  refine ⟨_,Finset.mem_insert_self x F,fun f j => lt_of_not_ge fun e => ?_⟩
  obtain ⟨g,r,s,u⟩ := w.move.later reg e t l ((insert x F).image f)
  have sub (z) (iz : z ∈ F) := Finset.mem_image_of_mem f (i iz)
  exact u.not_ge (m _ ((copy_mono_subset j i).comp sub r) (fun _ t => s _ (sub _ t)))

#print axioms copy_lower_parameter
#print axioms Movable.later
#print axioms movable_stage
#print axioms first_movable
#print axioms FirstMovable.le_stage
#print axioms FirstMovable.above
#print axioms FirstMovable.hold

end LogicUnity.CrossRepo.ImageCoreCofinalLift
