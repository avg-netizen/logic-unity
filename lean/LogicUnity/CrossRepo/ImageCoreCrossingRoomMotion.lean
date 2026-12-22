import LogicUnity.CrossRepo.ImageCoreCrossingRoomGuard

/-!
# A signed failure moves the first coordinate past any missing positive diagram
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

theorem StepBarrier.flank (h : StepBarrier reg a S F)
    (v : LastCut a S) (hi : ∀ x ∈ G, a ≤ x) (up : ∀ x ∈ H, a ≤ x) :
    ∃ f, Copy O (insert a H) f ∧ (∀ x ∈ insert a H, a < f x ∧ f x < S) ∧
      (¬Pin a (f a) ∨ Stretched a F f) ∧
      ∃ y < S, Pin (f a) y ∧ Fits G (f a) y ∧ ∀ b < f a, Fits G b (f a) := by
  have k : ∀ x ∈ H ∪ F, a ≤ x := fun _ i => (Finset.mem_union.mp i).elim (up _) (h.high _)
  obtain ⟨f,t,w,j⟩ := v.flank reg hi k
  have s : F ⊆ insert a (H ∪ F) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have m : insert a H ⊆ insert a (H ∪ F) := Finset.insert_subset_insert a Finset.subset_union_left
  obtain ⟨l,r⟩ := h.obstacle f (copy_mono_subset t s) (fun _ i => w _ (s i))
  refine ⟨f,copy_mono_subset t m,fun x i => ⟨?_,(w _ (m i)).2⟩,r,j⟩
  have e : a ≤ x := (Finset.mem_insert.mp i).elim Eq.ge (up _)
  exact e.eq_or_lt.elim (fun q => q ▸ l)
    (fun q => l.trans (t.1 _ (s h.start) _ (m i) q))

/-- The high part is copied with all signs. The arbitrary lower
diagram G only needs to fit positively. -/
theorem LastCut.two_sides (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (hi : ∀ x ∈ G, a ≤ x) (up : ∀ x ∈ H, a ≤ x) :
    ∃ f, Copy O (insert a H) f ∧ (∀ x ∈ insert a H, a < f x ∧ f x < S) ∧
      Fits G a (f a) ∧ ∃ y < S, Pin (f a) y ∧ Fits G (f a) y := by
  obtain ⟨_,u⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  obtain ⟨f,j,k,_,y,l,p,r,b⟩ := u.flank reg v hi up
  exact ⟨f,j,k,b _ (k _ (Finset.mem_insert_self ..)).1,y,l,p,r⟩

/-- All signs on supports at and above a can be moved to any tail
that still omits some positive upper diagram below its start. -/
theorem LastCut.move_past (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : ¬UpperAge a b) (up : ∀ x ∈ H, a ≤ x) :
    ∃ f, Copy O H f ∧ ∀ x ∈ H, b < f x ∧ f x < S := by
  unfold UpperAge at u
  push Not at u
  obtain ⟨G,t,i⟩ := u
  obtain ⟨f,k,w,h,_⟩ := v.two_sides reg n t up
  have l : b < f a := lt_of_not_ge fun q => i (h.mono le_rfl q)
  have s := Finset.subset_insert a H
  refine ⟨f,copy_mono_subset k s,fun x j => ⟨?_,(w _ (s j)).2⟩⟩
  exact (up _ j).eq_or_lt.elim (fun e => l.trans_eq (congrArg f e))
    (fun e => l.trans (k.1 _ (Finset.mem_insert_self ..) _ (s j) e))

/-- A single failure to move a signed support, at any one bound,
yields either the extra fixed parameter or the entire positive age there. -/
theorem LastCut.bounded_start (v : LastCut a S) (up : ∀ x ∈ H, a ≤ x)
    (h : NoSignedCopyIn reg b S H) :
    Covers (stepUp reg a) S ∨ UpperAge a b := by
  by_contra! j
  obtain ⟨f,t,w⟩ := v.move_past reg j.1 j.2 up
  exact h f t w

#print axioms StepBarrier.flank
#print axioms LastCut.two_sides
#print axioms LastCut.move_past
#print axioms LastCut.bounded_start

end LogicUnity.CrossRepo.ImageCoreCofinalLift
