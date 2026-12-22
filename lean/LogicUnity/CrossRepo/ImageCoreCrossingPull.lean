import LogicUnity.CrossRepo.ImageCoreCrossingBase

/-!
# Pulling back a cut through a single positive copy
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

/-- Add the left endpoint of the component of every point in F.
These finitely many tests work simultaneously against every target cut. -/
def TracksBases (F G : Finset Ω) (f : Ω → Ω) : Prop :=
  ∀ t ∈ F, ∃ a ∈ G, CutBase a t ∧ ∀ p, Cut p → f a < p → f t < p

include reg in
theorem track_bases (C : Cut x) (lim : ∀ t ∈ F, t < x) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ t ∈ G, t ≤ x) ∧
      ∀ b f, PosCopy b G f → TracksBases F G f := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp,by simp [TracksBases]⟩
  | @insert t F _ ih =>
    have s := Finset.subset_insert t F
    obtain ⟨G,i,j,k⟩ := ih (fun _ m => lim _ (s m))
    obtain ⟨a,B⟩ := cut_base t
    obtain ⟨A,u,h,l,w⟩ := B.confined reg C (lim _ (Finset.mem_insert_self ..))
    have g : G ⊆ G ∪ A := Finset.subset_union_left
    have v : A ⊆ G ∪ A := Finset.subset_union_right
    refine ⟨G ∪ A,?_,fun _ m => (Finset.mem_union.mp m).elim (j _) (u _),?_⟩
    · intro y m
      rcases Finset.mem_insert.mp m with rfl|m
      exacts [v l,g (i m)]
    intro b f Q y m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨a,v h,B,w _ f (posCopy_mono_subset Q v)⟩
    obtain ⟨a,r,e,z⟩ := k _ _ (posCopy_mono_subset Q g) _ m
    exact ⟨_,g r,e,z⟩

structure SplitAt (F : Finset Ω) (f : Ω → Ω) (p : Ω) : Prop where
  cut : Cut p
  low : ∀ t ∈ F, t < p → f t < p
  high : ∀ t ∈ F, p ≤ t → t ≤ f t

/-- If t below p escapes, the base of t is a strictly smaller cut.
All entries from there up to p have moved up. -/
theorem TracksBases.pull (V : TracksBases F G f) (Q : PosCopy b G f) (I : F ⊆ G)
    (C : Cut c) (keep : ∀ t ∈ F, t < c → f t < c)
    (cx : c ≤ x) (K : Cut x) (high : ∀ t ∈ F, x ≤ t → t ≤ f t) :
    ∃ p, c ≤ p ∧ p ≤ x ∧ SplitAt F f p := by
  induction x using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h x ih =>
    by_cases m : ∀ t ∈ F, t < x → f t < x
    · exact ⟨x,cx,le_rfl,K,m,high⟩
    push Not at m
    obtain ⟨t,i,l,w⟩ := m
    obtain ⟨a,j,B,L⟩ := V t i
    have fa : x ≤ f a := le_of_not_gt fun u => w.not_gt (L x K u)
    have ca := B.greatest c C (le_of_not_gt fun u => w.not_gt ((keep t i u).trans_le cx))
    have ax := B.le.trans_lt l
    have h (s) (k : s ∈ F) (n : a ≤ s) : s ≤ f s := by
      rcases le_or_gt x s with o|o
      · exact high _ k o
      rcases n.eq_or_lt with rfl|z
      · exact o.le.trans fa
      exact (o.trans_le (fa.trans (Q.1 _ j _ (I k) z).le)).le
    obtain ⟨p,u,v,z⟩ := ih _ ax ca B.cut h
    exact ⟨p,u,v.trans ax.le,z⟩

#print axioms track_bases
#print axioms TracksBases.pull

end LogicUnity.CrossRepo.ImageCoreCofinalLift
