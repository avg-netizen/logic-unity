import LogicUnity.CrossRepo.JointPinsClosureClusterPassage

/-!
# Row tests at moving limits without any isolation hypothesis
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

theorem ReachCofinal.shared (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (G : d < j) (V : j ≤ t) : ∃ a l, SharedReach d j a l ∧ l ≤ t := by
  let T := {l | ∃ a, d < a ∧ a < j ∧ Reach a j ∧ IsGreatest {u | Reach a u} l}
  have X (z) (g : d < z) (b : z < j) (u) (R : Reach z u) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1
      (U.limit.1.trans g).le (b.le.trans V)) R)
  obtain ⟨r,g,h,R⟩ := Q _ G
  obtain ⟨w,W⟩ := bounded_reach_top (X r g h)
  obtain ⟨l,⟨a,A,B,C',L⟩,Y⟩ := (@wellFounded_lt Ω _ _).has_min T ⟨w,r,g,h,R,W⟩
  refine ⟨_,_,⟨A,B,C',L,?_⟩,X _ A B _ L.1⟩
  intro b p q M
  obtain ⟨k,K⟩ := bounded_reach_top (X b p q)
  exact Reach.lower K.1 (q.le.trans (L.2 C')) (le_of_not_gt (Y _ ⟨_,p,q,M,K⟩))

include hreg in
theorem SharedReach.closed (T : SharedReach d j a l) (Q : ReachCofinal j j) : Reach j l := by
  have L : ReachCofinal j l := by
    intro z h
    obtain ⟨v,g,k,R⟩ := Q _ (max_lt T.below h)
    exact ⟨_,(le_max_right _ _).trans_lt g,k,T.common _ (T.above.trans
      ((le_max_left _ _).trans_lt g)) k R⟩
  exact L.closed hreg (T.above.trans T.below) (T.top.2 T.to_limit)

theorem RowGuard.extend_top (T : RowGuard d b l δ)
    (H : ∀ z, Reach b z → z ≤ l) : RowGuard d b t δ :=
  fun {_ _ _ _} e V s g _ R => T e V s g (H _ R) R

/-- Earlier exceptions are immaterial along a cofinal reach. Once their
reach maxima agree with that at j, all the relevant inputs are covered. -/
theorem EarlierRows.unrestricted (E' : EarlierRows (o) d j t δ)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) : GuardLimit d j t δ := by
  have h := M.choose_spec.1
  have L (a) (g : d ≤ a) (k : a < j) (R : Reach a j) (l) (T : Reach j l) :
      RowGuard d a l δ := by
    have X := ChainActive.before hreg (Or.inr M) R g
    have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le B) T)
    exact (E' a k (no_step_of_reach R k) X).along k R Q T V
  refine ⟨h,B,Q,L,?_⟩
  obtain ⟨a,l,H,_⟩ := Q.shared U h B
  intro z b
  obtain ⟨u,g,k,R⟩ := Q _ (max_lt H.below b)
  have p := (le_max_left _ _).trans g.le
  have T := L _ (H.above.le.trans p) k R l (H.closed hreg Q)
  exact ⟨_,(le_max_right _ _).trans_lt g,k,R,T.extend_top (fun _ => H.sub p k.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachCofinal.shared
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SharedReach.closed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.extend_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRows.unrestricted
