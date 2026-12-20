import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstBoundary

/-!
# Positive tests on an entire reached component

It suffices to prevent the first point of each stopped component
from moving down. All remaining points may be moved freely
within the component, and the test may use any reached point.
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


def RootFloor (b z r : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a ≤ r ∨ Reach r a) ∧ r ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → r ≤ f r

theorem Floor.root (s : Floor b z r) : RootFloor b z r := by
  obtain ⟨A,v,i,t⟩ := s
  exact ⟨A,fun _ j => .inl (v _ j),i,t⟩

theorem RootFloor.test (s : RootFloor b z r) (t : Stopped p) (rp : r < p) :
    ∃ A : Finset Ω, (∀ a ∈ A, a < p) ∧ r ∈ A ∧
      ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → r ≤ f r := by
  obtain ⟨A,v,i,m⟩ := s
  refine ⟨A,fun _ j => ?_,i,m⟩
  exact (v _ j).elim (fun h => h.trans_lt rp)
    (fun h => lt_of_not_ge (fun k => t _ rp (h.trim rp.le k)))

variable (reg : Reg Ω)
local notation "R" => reachRoot reg

theorem root_support (sx : Stopped x) (sp : Stopped p)
    (lim : ∀ y ∈ F, y < p) (s : ∀ t, x ≤ t → t < p → Stopped t → RootFloor b z t) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ a ∈ G, a < p) ∧
      ∀ f, PosCopy b G f → (∀ a ∈ G, f a < z) → ∀ y ∈ F, x ≤ y → R y ≤ f y := by
  let L := F.filter (x ≤ ·)
  have test (y) (i : y ∈ L) : ∃ A : Finset Ω, (∀ a ∈ A, a < p) ∧ R y ∈ A ∧
      ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → R y ≤ f (R y) := by
    obtain ⟨j,h⟩ := Finset.mem_filter.mp i
    have rp := (reachRoot_le reg y).trans_lt (lim _ j)
    exact (s _ (stopped_root_after reg sx h) rp (stopped_reachRoot reg _)).test sp rp
  choose! A h using test
  let G := F ∪ L.biUnion A
  have sf : F ⊆ G := Finset.subset_union_left
  have sa (y) (i : y ∈ L) : A y ⊆ G :=
    fun t j => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,i,j⟩)
  refine ⟨G,sf,?_,?_⟩
  · intro a i
    rcases Finset.mem_union.mp i with j|j
    · exact lim _ j
    obtain ⟨y,u,m⟩ := Finset.mem_biUnion.mp j
    exact (h y u).1 _ m
  intro f k u y j l
  have i : y ∈ L := Finset.mem_filter.mpr ⟨j,l⟩
  have q := (h y i).2.2 f (posCopy_mono_subset k (sa y i)) (fun _ m => u _ (sa y i m))
  have t : R y ∈ G := sa y i (h y i).2.1
  exact q.trans ((reachRoot_le reg y).lt_or_eq.elim
    (fun l => (k.1 _ t _ (sf j) l).le) (fun e => (congrArg f e).le))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootFloor.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.root_support

