import LogicUnity.CrossRepo.ImageCoreCofinalLiftGuardedPlacements

/-!
# A fixed finite test for the root part of any high loss

The same guard works in every tail and with arbitrarily many
additional low tests. In the last case every ancestor admits a
terminal test from this finite guard that the source rejects.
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


variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

def GuardedFailure (d : Ω) (G H : Finset Ω) (f : Ω → Ω) :=
  Adds (G.erase d) f ∨ Wider reg d G f ∨
    ∀ x, x = f d ∨ Pin x (f d) → NewTest d x G H

theorem loss_adds (t : HighLoss D F G) (k : PosCopy D G f)
    (sep : ∀ z ∈ F, ∀ y ∈ G, z < f y)
    (low : ∀ y ∈ G, f y < D) (pass : ∀ y ∈ G, Tests F D (f y)) : Adds G f := by
  let g (x : Ω) := if x < D then x else f x
  have st := (least_blocks reg).stopped reg
  have right (y) (i : y ∈ G) : g y = f y := if_neg (t.2.1 _ i).not_gt
  have k' : PosCopy D (F ∪ G) g := by
    refine pos_paste st t.1 t.2.1 sep k ?_
    intro y i
    rw [low_type st t.1 ⟨t.2.1 _ i,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
      (t.2.1 _ i) le_rfl]
    exact pass _ i
  have s (y) (i : y ∈ F ∪ G) : g y < D := by
    rcases Finset.mem_union.mp i with j|j
    · simpa only [g,if_pos (t.1 _ j)] using t.1 _ j
    rw [right _ j]
    exact low _ j
  obtain ⟨xs,l,m,n,a,b,r⟩ := t.2.2 g k' s
  exact ⟨xs,l,m,n,a,b,by rwa [← List.map_congr_left (f:=g) (g:=f) (fun _ i => right _ (m _ i))]⟩

theorem guarded_failure (s : PinGuard D G H) (k : GuardedImage D G H f) (t : Adds G f) :
    GuardedFailure reg D G H f := by
  by_cases a : Adds (G.erase D) f
  · exact .inl a
  by_cases b : Wider reg D G f
  · exact .inr (.inl b)
  exact .inr (.inr fun _ i => ((guarded_extra reg s k t i).resolve_left a).resolve_left b)

theorem loss_guards (t : HighLoss D F G) :
    ∃ H, PinGuard D G H ∧
      (∀ b < D, ∀ L : Finset Ω, (∀ z ∈ L, z < D) →
        ∃ f, GuardedImage D G H f ∧ ∀ y ∈ H, Inside L b D (f y)) ∧
      ∀ f, GuardedImage D G H f → (∀ z ∈ F, ∀ y ∈ G, z < f y) →
        (∀ y ∈ G, f y < D) → (∀ y ∈ G, Tests F D (f y)) → GuardedFailure reg D G H f := by
  obtain ⟨H,s,m⟩ := guarded_images reg t.2.1
  exact ⟨H,s,m,fun _ k j v u =>
    guarded_failure reg s k (loss_adds reg t (posCopy_mono_subset k.1 s.sub) j v u)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_adds
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.guarded_failure
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_guards

