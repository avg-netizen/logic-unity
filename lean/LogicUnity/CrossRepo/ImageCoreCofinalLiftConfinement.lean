import LogicUnity.CrossRepo.ImageCoreCofinalLiftConfined

/-!
# Exact finite detection of separation by cuts

Below any cut x the absence of an intervening cut has a finite
certificate on labels at most x. It works uniformly for every
positive placement and every target cut.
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
include reg

theorem confined_of_connected (s : Cut x) (dx : d < x) (yx : y < x)
    (u : ∀ t, d < t → t ≤ y → ¬Cut t) : Confined d x y := by
  induction y using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h y ih =>
    rcases le_or_gt y d with t|t
    · exact confined_le dx t
    have prev (a) (l : a < y) := ih a l (l.trans yx) (fun _ i j => u _ i (j.trans l.le))
    have ceil (v) (vx : v < x) : stepUp reg v ≤ x :=
      le_of_not_gt fun h => (cov_step reg v).2 vx h
    have test := cut_iff_short.mp s
    by_contra k
    apply u _ t le_rfl
    apply cut_iff_short.mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro a b z h w
      have l := h.trans yx
      have pin : Pin a b := ⟨_,w⟩
      exact lt_of_not_ge fun e => k ((prev _ h).row (xs:=[a,b]) s l
        (pin.at_succ (cov_step reg _)) (by simp) (by simp) (by simp)
        (ceil _ (test.triple l w)) e)
    · intro a t b r z h tb w
      have l := h.trans yx
      have br := List.pairwise_iff_getElem.mp (fact_shape w).1 2 3 (by simp) (by simp) (by decide)
      exact lt_of_not_ge fun e => k ((prev _ h).row (xs:=[a,t,b,r]) s l
        (tight_gap reg w tb br (reach_refl _)) (by simp) (by simp) (by simp)
        (ceil _ (test.empty l tb w)) e)
    · intro a t v p b r z h w
      have l := h.trans yx
      have br := List.pairwise_iff_getElem.mp (fact_shape w).1 4 5 (by simp) (by simp) (by decide)
      exact lt_of_not_ge fun e => k ((prev _ h).row (xs:=[a,t,v,p,b,r]) s l
        (tight_two reg w br (reach_refl _)) (by simp) (by simp) (by simp)
        (ceil _ (test.two l w)) e)
    intro a v t p b c r z h w
    have l := h.trans yx
    have cr := List.pairwise_iff_getElem.mp (fact_shape w).1 5 6 (by simp) (by simp) (by decide)
    exact lt_of_not_ge fun e => k ((prev _ h).row (xs:=[a,v,t,p,b,c,r]) s l
      (tight_three reg w cr (reach_refl _)) (by simp) (by simp) (by simp)
      (ceil _ (test.three l w)) e)

theorem NextCut.confines (v : NextCut d x) (yx : y < x) : Confined d x y :=
  confined_of_connected reg v.right v.lt yx
    (fun _ i j t => (j.trans_lt yx).not_ge (v.least _ i t))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.confined_of_connected
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.confines

