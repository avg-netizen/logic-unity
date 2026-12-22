import LogicUnity.CrossRepo.DotJointPinsReachLimitSource

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j p v c : Ω}

inductive PinHeight (z d : Ω) : ℕ → Ω → Prop
  | root {v : Ω} : AnyMotion z d v → PinHeight z d 0 v
  | link {n : ℕ} {a v : Ω} : PinHeight z d n a → PinnedFrom d a v → PinHeight z d (n+1) v

theorem PinHeight.active {n : ℕ} (H : PinHeight (o) d n v) : AnyMotion (o) d v := by
  induction H with
  | root H => exact H
  | link _ P ih => exact P.active hreg ih

/-- One arbitrary finite ancestry is transported simultaneously, adding an
extra strict pin when the bottom has itself moved. No positive constraints
are inferred from an enumeration of small examples. -/
theorem extra_link_test (U : QuietObstruction q d t δ)
    (B : j ≤ t) (C : j ≤ c) (S : j < c ∨ ¬Step j)
    {n : ℕ} (H : PinHeight (o) d n v) (V : v < j) :
    ∃ A : Finset Ω, (∀ x ∈ A, x < c) ∧ d ∈ A ∧ v ∈ A ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → AnyMotion (o) d (f d) →
        PinHeight (o) d (n+1) (f v) ∧ Reach (f d) (f v) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have room (v k) (h : v < j) (K : v ⋖ k) : k ≤ j ∧ k < c := by
    have X := le_of_not_gt (K.2 h)
    refine ⟨X,?_⟩
    rcases X.eq_or_lt with rfl|X
    · exact S.resolve_right (fun h => h ⟨_,K⟩)
    exact X.trans_le C
  induction H with
  | @root v M =>
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    have R := room _ _ V K
    have P := QuietObstruction.direct hreg U (M.choose_spec.trim K) (R.1.trans B)
    have G := M.choose_spec.1
    refine ⟨{d,v,k},?_,by simp,by simp,?_⟩
    · intro x m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [G.trans (K.lt.trans R.2),K.lt.trans R.2,R.2]
    intro F s f A Q D
    have T := P.map Q (A (by simp)) (A (by simp)) (A (by simp))
    exact ⟨.link (.root D) ⟨D.choose_spec.1,Q.mono _ (A (by simp)) _ (A (by simp)) G,_,T⟩,T.reach⟩
  | @link n a v M P ih =>
    obtain ⟨A,AL,Ad,Aa,AT⟩ := ih (P.lt.trans V)
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    have R := room _ _ V K
    have T := P.pin.choose_spec.pull (reach_refl _) P.lt K
    refine ⟨A ∪ {v,k},?_,by simp [Ad],by simp,?_⟩
    · intro x m
      rcases Finset.mem_union.mp m with a|a
      · exact AL _ a
      simp only [Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with rfl|rfl
      exacts [K.lt.trans R.2,R.2]
    intro F s f I Q D
    have AF : A ⊆ F := Finset.subset_union_left.trans I
    obtain ⟨X,R'⟩ := AT AF Q D
    have Y := T.map Q (AF Aa) (I (by simp)) (I (by simp))
    exact ⟨.link X ⟨D.choose_spec.1.trans (Q.mono _ (AF Ad) _ (AF Aa) P.low),
      Q.mono _ (AF Aa) _ (I (by simp)) P.lt,_,Y⟩,reach_trans R' Y.reach⟩

/-- A failure of the active interval test forces actual ancestry chains
of unbounded finite length strictly below the obstructed reach child. -/
theorem no_stop_unbounded_pin_height (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (L : d ≤ p) (B : j ≤ t) (S : j ≤ c)
    (N : j < c ∨ ¬Step j)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j)
    (Fail : ¬ChainStop d p v c) :
    ∀ n, ∃ w < j, PinHeight (o) d n w := by
  intro n
  induction n with
  | zero => exact ⟨v,X,.root M⟩
  | succ n ih =>
    by_contra Z
    obtain ⟨w,W,H⟩ := ih
    obtain ⟨F,FL,_,_,FT⟩ := extra_link_test hreg U B S N H W
    apply Fail
    refine ⟨F,FL,?_⟩
    intro G s f I P T
    apply le_of_not_gt
    intro g'
    have M' := (ChainActive.before hreg (.inr M) T
      (L.trans g'.le)).resolve_left (L.trans_lt g').ne'
    obtain ⟨Y,R⟩ := FT I P M'
    have L' := (reach_le T).trans_lt X
    have Y' : f w < j := lt_of_not_ge fun h => A.gap _ g' L' (R.lower L'.le h)
    exact Z ⟨_,Y',Y⟩

#print axioms extra_link_test
#print axioms no_stop_unbounded_pin_height

end LogicUnity.CrossRepo.DotJointPinsReachLimitHeight

