import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootCompression

/-!
# The first positive placement ends at the component boundary

For a finite diagram whose last point is pinned by its first,
the earliest possible terminal image determines a stopped
component. Its reach ends at exactly the successor of that
image. The same holds for every head pinning the image,
including the chosen image of the first point.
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


structure Placement (d b : Ω) (G F : Finset Ω) (f : Ω → Ω) : Prop where
  rooted : Rooted d G f
  above : b ≤ f d
  test : Tests F d (f d)

variable (reg : Reg Ω)

structure ExactEnd (r q : Ω) : Prop where
  stop : Stopped r
  below : r ≤ q
  cover : Reach r (stepUp reg q)
  upper : ∀ y, Reach r y → y ≤ stepUp reg q

structure FirstPlacement (d b p : Ω) (G F : Finset Ω) (f : Ω → Ω) : Prop where
  pinned : PinnedTop d G p
  stop : Stopped b
  prev : ∃ z, z ⋖ b
  low : ∀ z ∈ F, z < b
  place : Placement d b G F f
  least : ∀ g, Placement d b G F g → f p ≤ g p

namespace FirstPlacement
variable (v : FirstPlacement d b p G F f)
include v

theorem bound (t : Reach r (f d)) (s : Reach r y) : y ≤ stepUp reg (f p) := by
  by_contra! l
  have br : b ≤ r := le_of_not_gt fun m => v.stop _ m (t.trim m.le v.place.above)
  obtain ⟨a,j⟩ := v.prev
  have low (z) (i : z ∈ insert a F) : z < r :=
    ((Finset.mem_insert.mp i).elim (fun e => e.trans_lt j.1) (v.low _)).trans_le br
  obtain ⟨g,k,m,h,i⟩ := v.place.rooted.lower reg v.pinned t.1 s l low
  have bg : b ≤ g d := le_of_not_gt fun e => j.2 (h _ (Finset.mem_insert_self _ _)) e
  have test := (reach_tests reg v.stop br v.low t).mpr v.place.test
  have a' : Placement d b G F g := ⟨k,bg,fun _ _ j =>
    i.subset (Finset.subset_insert _ _) _ _ (test _ _ j)⟩
  exact (m _ v.pinned.range.1).not_ge (t.1.trans
    ((v.pinned.last v.place.rooted _ v.pinned.start).2.trans (v.least _ a')))

theorem endpoint : ExactEnd reg (reachRoot reg (f d)) (f p) :=
  ⟨stopped_reachRoot reg _,(reachRoot_le reg _).trans
    (v.pinned.last v.place.rooted _ v.pinned.start).2,(reach_reachRoot reg _).trans (v.pinned.cover reg v.place.rooted),
    fun _ => v.bound reg (reach_reachRoot reg _)⟩

end FirstPlacement

namespace ExactEnd
variable {reg : Reg Ω}
variable (v : ExactEnd reg r q)
include v

theorem to_pivot : Reach r q :=
  v.cover.trim v.below (cov_step reg q).1.le

theorem pivot_inside (u : Pin x q) : Reach r x :=
  v.to_pivot.trim (le_of_not_gt fun l => v.stop _ l (u.reach.trim l.le v.below)) u.lt.le

theorem pivot_end (u : Pin x q) : ∀ y, Reach x y ↔ x ≤ y ∧ y ≤ stepUp reg q :=
  fun _ => ⟨fun t => ⟨t.1,v.upper _ ((v.pivot_inside u).trans t)⟩,
    fun h => (u.cover reg).trim h.1 h.2⟩

theorem short (k : Fact [x,q,z] 1) : q ⋖ z := by
  have l := (triple_shape k).2
  rcases (le_of_not_gt fun m => (cov_step reg q).2 l m).eq_or_lt with e|t
  · exact e ▸ cov_step reg q
  have w : Width reg 1 x q := ⟨z,t,k⟩
  exact ((run_cov reg q 1).1.not_ge ((v.pivot_end w.pin _).mp w.cover).2).elim

theorem last (g : Reach r x) (u : Pin x y) : y ≤ q := by
  by_contra! l
  exact (run_lt reg l 1).not_ge (v.upper _ (g.trans (u.cover reg)))

end ExactEnd

local notation "D" => leastPosCoreI reg

theorem first_placement (k : PinnedTop D G p) (low : ∀ z ∈ F, z ≤ a) (ad : a < D) :
    ∃ b f, a < b ∧ FirstPlacement D b p G F f ∧ f p < D := by
  obtain ⟨b,bd,l,s,t⟩ := stopped_successor reg ad
  let H := G ∪ G.image (stepUp reg)
  have w : Witnessed D G H := witnessed_steps reg _ _
  have high (z) (i : z ∈ H) : D ≤ z := by
    rcases Finset.mem_union.mp i with j|j
    · exact k.high _ j
    obtain ⟨x,v,rfl⟩ := Finset.mem_image.mp j
    exact (k.high _ v).trans (cov_step reg _).1.le
  obtain ⟨f,h,m,j⟩ := screened_positive reg
    (fun _ i => (low _ i).trans_lt (l.trans bd)) high bd
  let A := {x | ∃ g, Placement D b G F g ∧ g p = x}
  have place : Placement D b G F f := by
    refine ⟨⟨posCopy_mono_subset h w.1,?_⟩,(m _ (w.1 k.start)).1.le,j _ (w.1 k.start)⟩
    intro y i u
    obtain ⟨z,v,o⟩ := w.2 _ i u
    exact ⟨f z,h.2.2 [D,y,z] 1 (by simp [w.1 k.start,w.1 i,v]) o⟩
  have ip : f p ∈ A := ⟨f,place,rfl⟩
  have i : wellFounded_lt.min A ⟨_,ip⟩ ∈ A := wellFounded_lt.min_mem A _
  obtain ⟨g,r,e⟩ := i
  have least (h) (v : Placement D b G F h) : g p ≤ h p :=
    e.trans_le (wellFounded_lt.min_le (s:=A) ⟨h,v,rfl⟩)
  exact ⟨b,g,l,⟨k,s,t,fun _ i => (low _ i).trans_lt l,r,least⟩,
    (least f place).trans_lt (m _ (w.1 k.range.1)).2⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstPlacement.endpoint
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExactEnd.pivot_end
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExactEnd.short
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_placement

