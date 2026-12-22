import LogicUnity.CrossRepo.ImageCoreCrossingHighRoom

/-!
# Positive room at a point can be required by a finite positive test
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

/-- A finite diagram forces an entire positive copy of G on the
left of its first point as soon as that point moves to the right.
There is also a copy on the right, up to a pin of the new point. -/
theorem PinRoom.guard (u : PinRoom G a) :
    ∃ H : Finset Ω, a ∈ H ∧ (∀ x ∈ H, a ≤ x) ∧
      ∀ f, PosCopy O H f → ∃ q ∈ H, Pin (f a) (f q) ∧ Fits G (f a) (f q) ∧
        ∀ b < f a, Fits G b (f a) := by
  obtain ⟨q,t,g,w,m,r⟩ := u
  let A := RoomSet a q G g
  let H := insert (stepUp reg q) A
  have z := room_pinned t w
  have sub := Finset.subset_insert (stepUp reg q) A
  have step := cov_step reg q
  have hi (x) (i : x ∈ H) : a ≤ x := (Finset.mem_insert.mp i).elim
    (fun e => (t.lt.trans step.1).le.trans e.ge) (fun j => (z.range.2 _ j).1)
  refine ⟨H,sub z.start,hi,?_⟩
  intro f h
  have aq := sub z.range.1
  have p : Pin (f a) (f q) := ⟨f (stepUp reg q),
    h.2.2 [a,q,stepUp reg q] 1 (by simp [H,A,RoomSet]) (t.at_succ step)⟩
  have s (x) (i : x ∈ G) : g x ∈ H :=
    sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)))
  have k : Fits G (f a) (f q) := by
    refine ⟨f ∘ g,fun _ i => ⟨?_,h.1 _ (s _ i) _ aq (w _ i).2⟩,
      fun _ i _ j l => h.1 _ (s _ i) _ (s _ j) (m _ i _ j l),?_⟩
    · exact (w _ i).1.lt_or_eq.elim (fun l => (h.1 _ (sub z.start) _ (s _ i) l).le)
        (fun e => (congrArg f e).le)
    intro xs n i v
    rw [← List.map_map]
    apply h.2.2 _ _ _ (r _ _ i v)
    intro y j
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp j
    exact s _ (i _ b)
  exact ⟨q,aq,p,k,fun _ l => k.lower p l⟩

/-- At a last cut the test can be made for any finite upper diagram.
The right copy and its pin can be required strictly below the signed stage. -/
theorem LastCut.flank (v : LastCut a S)
    (hi : ∀ x ∈ G, a ≤ x) (up : ∀ x ∈ H, a ≤ x) :
    ∃ f, Copy O (insert a H) f ∧ (∀ x ∈ insert a H, a ≤ f x ∧ f x < S) ∧
      ∃ y < S, Pin (f a) y ∧ Fits G (f a) y ∧ ∀ b < f a, Fits G b (f a) := by
  obtain ⟨B,i,k,j⟩ := (v.rooms reg hi).guard reg
  have ih : ∀ x ∈ insert a H, a ≤ x :=
    fun _ l => (Finset.mem_insert.mp l).elim Eq.ge (up _)
  obtain ⟨f,t,w⟩ := (v.guard reg).upper reg (G:=insert a H ∪ B)
    (fun _ l => (Finset.mem_union.mp l).elim (ih _) (k _))
  obtain ⟨q,m,p,r⟩ := j f (posCopy_of_copy (copy_mono_subset t Finset.subset_union_right))
  exact ⟨f,copy_mono_subset t Finset.subset_union_left,
    fun _ l => w _ (Finset.mem_union_left _ l),f q,(w _ (Finset.mem_union_right _ m)).2,p,r⟩

#print axioms PinRoom.guard
#print axioms LastCut.flank

end LogicUnity.CrossRepo.ImageCoreCofinalLift
