import LogicUnity.CrossRepo.DotJointPinsReachLimitAutomaticFlex

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassCollapse
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAutomaticFlex DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d k l p q r t δ j : Ω} {F : Finset Ω} {f : Ω → Ω}

/-- A fixed lower ceiling above the first reach-parent cutoff
forces any genuine drop at a first-class root to collapse its
entire horizon below the original root. -/
theorem first_class_drop_collapses_horizon
    (R : Reach a l) (Cut : ∀ z, c < z → z < a → ¬Reach z a)
    (P : PosCopy p d F f) (A : a ∈ F) (L : l ∈ F)
    (C : c < f a) (D : f a < a) : f l < a := by
  have Map : Reach (f a) (f l) := P.keep _ _ _ R (fun _ _ => ⟨A,L⟩)
  exact lt_of_not_ge fun H => Cut _ C D (Map.lower D.le H)

include hreg in
/-- If a positive copy of an incoming pin drops its target but
stays above the original source, its source image is itself an
origin of the old target. Thus the least proper origin is held
without asking for its own stamp. -/
theorem dropping_input_holds_least_origin
    (Pin : PinnedFrom d b a) (K : a ⋖ k)
    (Least : ∀ z, PinnedFrom d z a → b ≤ z)
    (P : PosCopy p d F f) (D : d ∈ F) (B : b ∈ F) (A : a ∈ F) (H : k ∈ F)
    (Fd : d ≤ f d) (Above : b < f a) (Drop : f a < a) :
    b ≤ f b := by
  by_contra! Bad
  have P' := (Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K).map P B A H
  have Low := Fd.trans_lt (P.mono _ D _ B Pin.low)
  have Pin' : PinnedFrom d (f b) (f a) := ⟨Low,P.mono _ B _ A Pin.lt,_,P'⟩
  exact Bad.not_ge (Least _ (source_tail hreg Pin' Pin Above Drop.le Bad.le))

include hreg in
/-- Earlier anchored small horizons found at a non-cofinal
input limit give arbitrary finite lower cutoffs for its images.
In the drop case the least incoming origin does not move down,
even though the input itself may still move down. -/
theorem first_class_flex_yields_held_least_origin_test
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d b) (B : a ≤ t)
    (N : ¬ReachCofinal a a) (Pin : PinnedFrom d b a) (L : LimitInputs b a)
    (Least : ∀ z, PinnedFrom d z a → b ≤ z)
    (K : a ⋖ k) (R : Reach a l) (Lj : l < j) (Kj : k < j) (Dr : d ≤ r) (Ra : r < a)
    (Old : ∀ v l, r < v → v < a → PinnedFrom d b v → IsGreatest {w | Reach v w} l →
      AnchoredBefore d r l j) {floor : Ω} (Below : floor < a) :
    ∃ G : Finset Ω, (∀ z ∈ G, z < j) ∧
      ∀ ⦃F s f⦄, G ⊆ F → PosCopy s d F f → d ≤ f d → f d ≤ r → r ≤ f r →
        f a < a → floor < f a ∧ b ≤ f b ∧ f l < a := by
  classical
  obtain ⟨cut,CA,FC,Bound,Net⟩ := noncofinal_flexible_site_has_earlier_horizons hreg U M B N Pin L
  obtain ⟨v,w,Gv,CV,VW,WA,Pv,_,T⟩ := Net _ (max_lt Ra (max_lt Below CA))
  have rv := (le_max_left _ _).trans_lt Gv
  have WF := ((le_max_left floor cut).trans (le_max_right r _)).trans_lt (Gv.trans VW)
  have CW := CV.trans VW
  have BW := (Bound _ Pin).trans_lt CW
  obtain ⟨top,Tj,S,SL,ST⟩ := Old _ _ rv (VW.trans WA) Pv T
  let G := {d,r,b,a,k,l,w} ∪ S
  have Aj := (reach_le R).trans_lt Lj
  refine ⟨G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(Dr.trans_lt Ra).trans Aj,Ra.trans Aj,Pin.lt.trans Aj,Aj,Kj,Lj,WA.trans Aj,(SL _ m).trans_lt Tj]
  intro F s f I P Fd D R' Drop
  have fw := ST (Finset.subset_union_right.trans I) P D R'
  have FA := fw.trans_lt (P.mono _ (I (by simp [G])) _ (I (by simp [G])) WA)
  have FB := dropping_input_holds_least_origin hreg Pin K Least P
    (I (by simp [G])) (I (by simp [G])) (I (by simp [G])) (I (by simp [G]))
    Fd (BW.trans FA) Drop
  exact ⟨WF.trans FA,FB,first_class_drop_collapses_horizon R FC P
    (I (by simp [G])) (I (by simp [G])) (CW.trans FA) Drop⟩

#print axioms first_class_drop_collapses_horizon
#print axioms dropping_input_holds_least_origin
#print axioms first_class_flex_yields_held_least_origin_test
end LogicUnity.CrossRepo.DotJointPinsReachLimitFirstClassCollapse
