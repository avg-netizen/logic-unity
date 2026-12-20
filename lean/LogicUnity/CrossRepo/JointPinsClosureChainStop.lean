import LogicUnity.CrossRepo.JointPinsClosureChainNode

/-!
# Excluding a displacement of the lower start into an earlier reach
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

/-- A lower bound at the endpoint that only has to hold when f d lands
between the child j and the specified target v. -/
def LandingTest (d j v l : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f →
    j ≤ f d → f d ≤ v → l ≤ f l

theorem LandingTest.of_guard (g : d < j) (b : j ≤ l)
    (T : GuardTest d j k l) (K : j ≤ k) : LandingTest d j j l := by
  classical
  obtain ⟨A,L,H⟩ := T
  refine ⟨{d,j} ∪ A,?_,?_⟩
  · intro z m
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [g.le.trans b,b,L _ m]
  intro F s f I P X Y
  exact H _ (fun _ m => I (by simp [m])) _ _ P
    (X.trans (P.mono _ (I (by simp)) _ (I (by simp)) g).le) (Y.trans K)

theorem LandingTest.of_relative (g : d < j) (b : j ≤ l)
    (T : RelativeBlock j l l) : LandingTest d j v l := by
  classical
  obtain ⟨A,L,H⟩ := T
  refine ⟨{d,j} ∪ A,?_,?_⟩
  · intro z m
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [g.le.trans b,b,L _ m]
  intro F s f I P X _
  exact H _ (fun _ m => I (by simp [m])) _ _ _ P
    (X.trans (P.mono _ (I (by simp)) _ (I (by simp)) g).le)

include hreg in
theorem ChainStop.branch (U : QuietObstruction q d t δ)
    (D : ChainStop d p u c) (G : d ≤ u) (A : ReachParent u j)
    (V : Reach j v) (R : IsGreatest {z | Reach j z} l)
    (H : l < a) (B : a ≤ t) (W : a ≤ c) (N : a < c ∨ ¬Step a)
    (T : LandingTest d j v l) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  have L := le_of_not_gt (K.2 H)
  have J := L.eq_or_lt.elim (fun E => E.trans_lt (N.resolve_right fun h => h ⟨_,E ▸ K⟩))
    (fun h => h.trans_le W)
  have Y := G.trans (A.lt.le.trans (reach_le (show Reach j l from R.1)))
  obtain ⟨X,P,Q⟩ := T
  obtain ⟨Z,E,M⟩ := D
  let F := {d,l,k} ∪ (X ∪ Z)
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [Y.trans_lt (H.trans_le W),H.trans_le W,J,(P _ m).trans_lt (H.trans_le W),E _ m]
  intro G' s f I C' X'
  rcases lt_or_ge (f d) j with h|h
  · have A' := X'.lower h.le (reach_le V)
    have u' := le_of_not_gt fun g => A.gap _ g h A'
    exact M (fun _ m => I (by simp [F,m])) C' (A'.lower u' A.lt.le)
  have Z' := Q (fun _ m => I (by simp [F,m])) C' h (reach_le X')
  have T' : Reach (f d) (f k) := C'.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (Y.trans K.le) (L.trans B))
    (fun _ _ => ⟨I (by simp [F]),I (by simp [F])⟩)
  have R' := Reach.lower R.1 h ((reach_le X').trans (R.2 V))
  exact ((Z'.trans_lt (C'.mono _ (I (by simp [F])) _ (I (by simp [F])) K.lt)).not_ge
    (R.2 (reach_trans R' T'))).elim

include hreg in
theorem ChainStop.step (U : QuietObstruction q d t δ) (D : ChainStop d p u c)
    (G : d ≤ u) (A : ReachParent u j) (S' : Step j)
    (H : j < a) (B : a ≤ t) (W : a ≤ c) (N : a < c ∨ ¬Step a) : ChainStop d p j c := by
  have T : IsGreatest {z | Reach j z} j := ⟨reach_refl _,fun _ R =>
    le_of_not_gt fun g => no_step_of_reach R g S'⟩
  exact D.branch hreg U G A (reach_refl _) T H B W N
    (.of_relative (G.trans_lt A.lt) le_rfl (.base _))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LandingTest.of_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LandingTest.of_relative
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.branch
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.step
