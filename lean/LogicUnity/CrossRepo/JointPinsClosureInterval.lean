import LogicUnity.CrossRepo.JointPinsClosurePins

/-!
# The interval of unpinned points around a movement

At stage one the left end is a nonzero limit of pinned points and
the right end is itself pinned. Any reach from the interval to a
later pinned point is shared by cofinally many points below the
left end. The same argument works for width one with a pinned
parameter.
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


structure OpenInterval (s b c : Ω) : Prop where
  left : PinNet s b
  void : Vacant s b c
  right : PinnedBelowBelow s c
  width : b < c
  hi : c < s

theorem open_interval (m : Motion (o) S p q) :
    ∃ b c, b ≤ p ∧ q < c ∧ OpenInterval S b c := by
  classical
  obtain ⟨t,U⟩ := endpoint hreg (m.1.trans m.hi)
  obtain ⟨_,_,L⟩ := U.2.1
  have P := leastTop_pinnedBelowBelow L (U.below hreg)
  obtain ⟨c,⟨v,R⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {c | q < c ∧ PinnedBelowBelow S c} ⟨t,m.end_lt U,P⟩
  have c0 := (le_of_not_gt (K t ⟨m.end_lt U,P⟩)).trans_lt (U.below hreg)
  have V : Vacant S p c := by
    intro r pr rc pin
    rcases le_or_gt r q with h|h
    · exact m.unpinned pr h pin
    exact K _ ⟨h,pin⟩ rc
  obtain ⟨b,D,M⟩ := (@wellFounded_lt Ω _ _).has_min {b | Vacant S b c} ⟨p,V⟩
  have h := le_of_not_gt (M p V)
  refine ⟨b,c,h,v,?_,D,R,h.trans_lt (m.1.trans v),c0⟩
  intro z u
  by_contra! B
  refine M z ?_ u
  intro w j k
  rcases lt_or_ge w b with l|l
  · exact B _ j l
  exact D w l k

include hreg in
theorem OpenInterval.positive (I : OpenInterval a b c) : o < b := by
  rcases (botElem_le hreg b).eq_or_lt with m|m
  · have L := level_bottom hreg
    rw [m] at L
    obtain ⟨_,_,e⟩ := L
    exact (I.void b le_rfl I.width
      (leastTop_pinnedBelowBelow e (I.width.trans I.hi))).elim
  exact m

include hreg in
theorem OpenInterval.limit (I : OpenInterval a b c) (j : p < b) :
    ∃ v, p < v ∧ v < b := by
  by_contra! g
  obtain ⟨v,d,l,P⟩ := I.left p j
  exact I.void _ le_rfl I.width (pinned_successor hreg P
    ⟨l,fun _ h k => (g _ (d.trans_lt h)).not_gt k⟩ (I.width.trans I.hi))

include hreg in
theorem OpenInterval.tight (I : OpenInterval a b c)
    (j : b ≤ p) (k : p < c) (l : d < b) (P : PinnedBelowBelow a t)
    (F : Finset Ω) (L : ∀ r ∈ F, r < a) :
    ∃ f, PosCopy a (o) F f ∧ f p < b ∧ t ≤ f t ∧
      ∀ r ∈ F, b ≤ r → d < f r := by
  classical
  obtain ⟨v,m,u,N⟩ := I.left _ l
  let G := insert v (insert p F)
  have r : F ⊆ G := fun z w => by simp [G,w]
  have w : v ∈ G := Finset.mem_insert_self _ _
  obtain ⟨f,H,B,W⟩ := squeeze_with_pins hreg I.void (show p ∈ G by simp [G]) k
    (by
      intro z h
      simp only [G,Finset.mem_insert] at h
      rcases h with rfl|rfl|h
      exacts [u.trans_le (j.trans (k.trans I.hi).le),k.trans I.hi,L _ h])
    {v,t} (by
      intro z h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [N,P])
  exact ⟨f,H.restrict r,B,W _ (by simp),fun _ b' j' =>
    (m.trans (W _ (by simp))).trans_lt (H.mono _ w _ (r b') (u.trans_le j'))⟩

include hreg in
theorem OpenInterval.reach_below (I : OpenInterval a b c) (j : b ≤ p) (k : p < c)
    (P : PinnedBelowBelow a t) (h : c ≤ t) (u : t < a) (R : Reach p t) (l : d < b) :
    ∃ v, d < v ∧ v < b ∧ Reach v t := by
  classical
  obtain ⟨f,H,B,W,g⟩ := I.tight hreg j k l P {p,t} (by
    intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [k.trans I.hi,u])
  have U : Reach (f p) (f t) := H.keep _ _ _ R (fun _ _ => ⟨by simp,by simp⟩)
  exact ⟨_,g _ (by simp) j,B,U.lower (B.le.trans (I.width.le.trans h)) W⟩

include hreg in
theorem OpenInterval.reach (I : OpenInterval a b c) (j : b ≤ p) (k : p < c)
    (P : PinnedBelowBelow a t) (h : c ≤ t) (u : t < a) (R : Reach p t) :
    Reach b t := by
  refine reach_of_ages hreg (I.positive hreg) (I.width.le.trans h) ?_
  intro w l
  obtain ⟨v,d,m,V⟩ := I.reach_below hreg j k P h u R l
  exact JointPinsLaneThresholds.E1_of_reach d m.le (I.width.le.trans h) V

include hreg in
theorem OpenInterval.age (I : OpenInterval a b c) (j : b ≤ p) (k : p < c)
    (P : PinnedBelowBelow a t) (h : c ≤ t) (u : t < a)
    (Z : PinnedBelowBelow a d) (R : Age d p t) : Age d b t := by
  classical
  let F := ({d,p,t} : Finset Ω)
  obtain ⟨f,H,B,W⟩ := squeeze_with_pins hreg I.void (show p ∈ F by simp [F]) k
    (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [R.lo.trans (k.trans I.hi),k.trans I.hi,u])
    {d,t} (by
      intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      exacts [Z,P])
  have Q := R.map H (by simp [F]) (by simp [F]) (by simp [F])
  have M : Age d (f p) (f t) := E_lower_param (W d (by simp)) Q
  have U := M.weaken (e:=b) (c:=t) B.le (I.width.le.trans h) (W t (by simp))
    (by intro i m; interval_cases i; exact R.lo.trans_le R.le) (.inl (by decide))
  refine U.congr ?_ ?_ <;> intro i m <;> interval_cases i <;> rfl

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.open_interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenInterval.tight
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenInterval.reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenInterval.age
