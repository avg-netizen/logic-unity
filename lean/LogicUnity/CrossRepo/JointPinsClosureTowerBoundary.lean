import LogicUnity.CrossRepo.JointPinsClosureLayerEndRestart

/-!
# Every earlier common start has a following region

The greatest common start below any specified point exists
by continuity of reach. A restart at that start then supplies
an interval of relative levels covering the point.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {P : Ω → Prop} {r : Ω}

include hreg in
theorem greatest_start (T : Reach q t) (l : q ≤ a) (k : a ≤ t) :
    ∃ b, q ≤ b ∧ IsGreatest {z | z ≤ a ∧ Reach z t} b := by
  let B := {b | ∀ z, z ≤ a → Reach z t → z ≤ b}
  have top : a ∈ B := fun _ h _ => h
  obtain ⟨b,H,J⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨a,top⟩
  have s := le_of_not_gt (J _ top)
  have g := H _ l T
  refine ⟨b,g,⟨s,?_⟩,fun _ m => H _ m.1 m.2⟩
  rcases g.eq_or_lt with rfl|g
  · exact T
  refine reach_of_ages hreg ((botElem_le hreg _).trans_lt g) (s.trans k) ?_
  intro r h
  have m : ¬∀ z, z ≤ a → Reach z t → z ≤ r := fun e => J _ e h
  push Not at m
  obtain ⟨z,u,v,w⟩ := m
  exact JointPinsLaneThresholds.E1_of_reach w (H _ u v) (s.trans k) v

structure TowerBoundary (q d t c : Ω) : Prop where
  base : Region q t c
  limit : RegionLimit q d t c
  lt : d < t
  next : ∀ z, q ≤ z → z < d → Reach z t →
    ∃ r w, RestartRegion z r t c ∧ r < w ∧ w ≤ d ∧ LevelNet z w c ∧ Region w t c

theorem FirstOutside.boundary (U : FirstOutside P q d t S)
    (K : MinimalMixed t S) (W : ¬FixedBetween d t S)
    (ext : ∀ d, P d → ∃ b, RestartRegion d b t S) : TowerBoundary q d t S := by
  have A := (U.limit.reach hreg U.lt.le).2
  unfold FixedBetween at W
  push Not at W
  obtain ⟨n,x,y,e,h,v,i,j,g,z,m⟩ := W
  have l := (e.shape.le _ j.le).lt_of_ne m
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  refine ⟨U.base,U.limit,U.lt,?_⟩
  intro b sb k r
  obtain ⟨c,H⟩ : ∃ c, RestartRegion b c t S := by
    rcases sb.eq_or_lt with rfl|s
    · exact ⟨_,U.base.restart⟩
    exact ext _ (U.below _ s k (r.lower k.le U.lt.le))
  obtain ⟨w,V,T,_⟩ := K.restart hreg H e h v j (k.trans g) l u
  exact ⟨c,w,H,V.past,le_of_not_gt fun s =>
    V.net.clear hreg k s (A.lower s.le V.high.le),V.net,T⟩

include hreg in
theorem TowerBoundary.cover (U : TowerBoundary q d t c)
    (g : q ≤ a) (h : a < d) :
    ∃ z r w, RestartRegion z r t c ∧ r < w ∧ w ≤ d ∧ LevelNet z w c ∧
      z ≤ a ∧ a < w := by
  obtain ⟨z,k,⟨l,A⟩,M⟩ := greatest_start hreg U.base.top.1 g (h.trans U.lt).le
  obtain ⟨r,w,R,f,j,N,T⟩ := U.next _ k (l.trans_lt h) A
  exact ⟨z,r,w,R,f,j,N,l,lt_of_not_ge fun p => (R.lower.trans_lt f).not_ge
    (M (show w ∈ {u | u ≤ a ∧ Reach u t} from ⟨p,T.top.1⟩))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.cover
