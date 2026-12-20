import LogicUnity.CrossRepo.ImageCoreCofinalLiftSignedSupport

/-!
# Keeping the root tests at an exact component endpoint

Choose the earliest possible final pinned label, then take the
first pin ancestor of its head. This retains every finite true
pin test, realizes the prescribed diagram above the new root and
keeps the exact component ceiling.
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


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

structure AtEnd (reg : Reg Ω) (x q : Ω) : Prop where
  first : First x
  pin : Pin x q
  exactEnd : ExactEnd reg (reachRoot reg x) q

theorem AtEnd.extent (s : AtEnd reg x q) (r : Reach a x) (ay : Reach a y) :
    y ≤ stepUp reg q :=
  s.exactEnd.upper _ (((reach_reachRoot reg x).trim
    (reachRoot_le_of_reach reg r) r.1).trans ay)

theorem AtEnd.all (s : AtEnd reg x q) (r : Reach a x) (ay : Reach a y)
    (u : x ≤ y) : Reach x y :=
  (s.exactEnd.pivot_end s.pin _).mpr ⟨u,s.extent reg r ay⟩

theorem AtEnd.bound (s : AtEnd reg x q) (a : Ω) (v : a < x) (h : Pin a y) :
    y < x := by
  by_contra! e
  exact s.first a (h.ancestor v (s.all reg (h.reach.trim v.le e) h.reach e))

theorem FirstPlacement.ancestor (v : FirstPlacement d b p G F f) :
    ∃ x, b ≤ x ∧ Tests F d x ∧ AtEnd reg x (f p) ∧ RootImage d x G f ∧ Passes d x G := by
  obtain ⟨x,u,j⟩ := first_ancestor (f d)
  have w : Reach x (f d) := by
    rcases j with l|l
    · rw [l];exact ⟨le_rfl,.of_le le_rfl⟩
    exact l.reach
  have bx := stopped_root_after reg v.stop v.place.above
  have m : b ≤ x := bx.trans (reachRoot_le_of_reach reg w)
  have e : RootImage d x G f := by
    refine ⟨u,w.1,v.place.rooted.1,?_⟩
    intro y i h
    have k := v.place.rooted.2 _ i h
    exact j.elim (fun l => l.symm ▸ k) (fun l => l.trans k)
  have root : R x = R (f d) :=
    reachRoot_eq_of_stopped_reach reg (stopped_reachRoot reg _)
      ((reach_reachRoot reg (f d)).trim (reachRoot_le_of_reach reg w) w.1)
  refine ⟨x,m,(reach_tests reg v.stop m v.low w).mpr v.place.test,
    ⟨u,e.rooted p v.pinned.range.1 v.pinned.pin,by rw [root];exact v.endpoint reg⟩,e,?_⟩
  exact fun _ k _ t h => e.test v.pinned.start t h.1 h.2 k

theorem at_end_below (k : PinnedTop D G p)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ x f, Inside F b D x ∧ AtEnd reg x (f p) ∧ RootImage D x G f ∧
      Passes D x G ∧ ∀ y ∈ G, Inside F b D (f y) := by
  obtain ⟨t,f,l,v,j⟩ := first_placement reg k low bd
  obtain ⟨x,a,s,e,w,u⟩ := v.ancestor reg
  have bx := l.trans_le a
  refine ⟨x,f,⟨bx,e.pin.lt.trans j,s⟩,e,w,u,?_⟩
  intro y i
  obtain ⟨r,h⟩ := k.last v.place.rooted _ i
  have m := e.pin.reach.trim (w.below.trans r) h
  exact ⟨bx.trans_le m.1,h.trans_lt j,(reach_tests reg v.stop a v.low m).mp s⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstPlacement.ancestor
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.at_end_below

