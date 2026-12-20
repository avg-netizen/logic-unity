import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitObstruction

/-!
# Stopped components in a positive limit

Equality of the stopped roots of two images defines a convex
equivalence relation. Every class has an actual first label.
Every earlier label maps strictly below the corresponding
stopped root.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

def SameComponent (U : Ultrafilter (Ω → Ω)) (x y : Ω) :=
  ∀ᶠ f in U.toFilter, R (f x) = R (f y)

def Initial (U : Ultrafilter (Ω → Ω)) (p : Ω) :=
  ∀ x, x < p → ¬ SameComponent reg U x p

theorem component_refl : SameComponent reg U x x := Eventually.of_forall (fun _ => rfl)

variable {reg} in
theorem SameComponent.symm (u : SameComponent reg U x y) : SameComponent reg U y x :=
  u.mono fun _ k => k.symm

variable {reg} in
theorem SameComponent.trans (u : SameComponent reg U x y) (v : SameComponent reg U y z) :
    SameComponent reg U x z := (u.and v).mono fun _ k => k.1.trans k.2

theorem initial_exists (U : Ultrafilter (Ω → Ω)) (x : Ω) :
    ∃ p ≤ x, Initial reg U p ∧ SameComponent reg U p x := by
  let A := {p | SameComponent reg U p x}
  have t : x ∈ A := component_refl reg
  have h : SameComponent reg U (wellFounded_lt.min A ⟨_,t⟩) x :=
    wellFounded_lt.min_mem A ⟨_,t⟩
  exact ⟨_,wellFounded_lt.min_le t,fun _ i j =>
    wellFounded_lt.not_lt_min A (j.trans h) i,h⟩

theorem Coherent.mono (h : Coherent d U) (v : x ≤ y) :
    ∀ᶠ f in U.toFilter, f x ≤ f y := by
  rcases v.lt_or_eq with a|rfl
  · exact (h {x,y}).mono fun _ j => (j.1.1 x (by simp) y (by simp) a).le
  exact Eventually.of_forall fun _ => le_rfl

theorem root_mono (v : x ≤ y) : R x ≤ R y :=
  stopped_root_after reg (stopped_reachRoot reg x) ((reachRoot_le reg x).trans v)

theorem SameComponent.convex (v : SameComponent reg U x z) (h : Coherent d U)
    (a : x ≤ y) (b : y ≤ z) : SameComponent reg U x y := by
  refine (v.and ((h.mono a).and (h.mono b))).mono ?_
  rintro f ⟨k,m,n⟩
  exact le_antisymm (root_mono reg m) ((root_mono reg n).trans_eq k.symm)

theorem Initial.below (s : Initial reg U p) (h : Coherent d U) (xp : x < p)
    (u : SameComponent reg U p y) : ∀ᶠ f in U.toFilter, f x < R (f y) := by
  have n : ∀ᶠ f in U.toFilter, ¬R (f x) = R (f p) :=
    Ultrafilter.eventually_not.mpr (s _ xp)
  refine (n.and (u.and (h.mono xp.le))).mono ?_
  rintro f ⟨a,b,c⟩
  rw [← b]
  exact lt_of_not_ge fun q => a (le_antisymm (root_mono reg c)
    (stopped_root_after reg (stopped_reachRoot reg _) q))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.initial_exists
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SameComponent.convex
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.below

