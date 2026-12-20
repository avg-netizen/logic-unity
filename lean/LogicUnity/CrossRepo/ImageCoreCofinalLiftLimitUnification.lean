import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitStage

/-!
# One component below the positive stage suffices for all positive diagrams

A finite positive placement in the stage fixing D can be
followed by a placement into the stopped component containing
the image of D. Compactness gives one coherent limit keeping all
high labels in that same component.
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
local notation "T" => stepUp reg D
local notation "P" => posNext T

def Joined (U : Ultrafilter (Ω → Ω)) := ∀ x, D ≤ x → SameComponent reg U D x

def JoinedOn (F : Finset Ω) (f : Ω → Ω) :=
  (PosCopy D F f ∧ ∀ x ∈ F, f x < D) ∧ ∀ x ∈ F, D ≤ x → R (f D) = R (f x)

theorem Coherent.join_on (h : Coherent D U)
    (one : ∀ x, D ≤ x → x < P → SameComponent reg U D x) (F : Finset Ω) :
    ∃ g, JoinedOn reg F g := by
  let H := insert D F
  have i : D ∈ H := Finset.mem_insert_self ..
  have s : F ⊆ H := Finset.subset_insert ..
  obtain ⟨f,k,m⟩ := (posNext_spec reg (after_D_countable reg)).2.1 H
  have e := k.2.1 D i (cov_step reg D).1
  have t : ∀ᶠ g in U.toFilter, ∀ x ∈ F, D ≤ x → R (g D) = R (g (f x)) := by
    refine (eventually_all_finset F).mpr ?_
    intro x j
    by_cases l : D ≤ x
    · have o : D ≤ f x := e.ge.trans (l.lt_or_eq.elim
        (fun w => (k.1 _ i _ (s j) w).le) (fun w => (congrArg f w).le))
      exact (one _ o (m _ (s j))).mono fun _ r _ => r
    exact Eventually.of_forall fun _ w => (l w).elim
  obtain ⟨g,⟨a,b⟩,u⟩ := ((h (H.image f)).and t).exists
  have sub (x) (j : x ∈ F) := Finset.mem_image_of_mem f (s j)
  exact ⟨g ∘ f,⟨posCopy_comp (cov_step reg D).1.le (posCopy_mono_subset k s) sub a,
    fun _ j => b _ (sub _ j)⟩,fun _ j w => by
      simp only [Function.comp_apply,e];exact u _ j w⟩

theorem joined_iff : (∃ U, Coherent D U ∧ Joined reg U) ↔
    ∃ U, Coherent D U ∧ ∀ x, D ≤ x → x < P → SameComponent reg U D x := by
  refine ⟨fun ⟨U,h,t⟩ => ⟨U,h,fun _ i _ => t _ i⟩,?_⟩
  rintro ⟨U,h,t⟩
  obtain ⟨V,k⟩ := simultaneous (JoinedOn reg) (fun s v =>
    ⟨⟨posCopy_mono_subset v.1.1 s,fun _ i => v.1.2 _ (s i)⟩,
      fun _ i => v.2 _ (s i)⟩) (h.join_on reg t)
  exact ⟨_,fun F => (k F).mono fun _ i => i.1,
    fun x i => (k {x}).mono fun _ j => j.2 x (Finset.mem_singleton_self _) i⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.join_on
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.joined_iff

