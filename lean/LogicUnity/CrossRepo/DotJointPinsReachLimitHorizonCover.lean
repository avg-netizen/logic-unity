import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitStrongAnchorCore

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonCover
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
open DotJointPinsReachLimitLocalCover DotJointPinsReachLimitStopFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q r t δ j l : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- Within its last reach class, a cofinal input inherits an anchor
for its whole horizon from an earlier compatible source. This
conclusion never uses an anchor or stamp at the input itself. -/
theorem cofinal_input_inherits_horizon
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Q : ReachCofinal a a) (A : a ≤ t) (R : r < a)
    (Top : IsGreatest {z | Reach a z} l)
    (Earlier : ∀ b, r < b → b < a → Reach b a → AnyMotion (o) d b →
      IsGreatest {z | Reach b z} l → AnchoredBefore d r l j) :
    AnchoredBefore d r l j := by
  have B := M.choose_spec.1
  have Room (x) (D : d < x) (X : x ≤ a) (z) (Z : Reach x z) : z ≤ t :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D).le (X.trans A)) Z)
  obtain ⟨cut,dc,ca,Tail⟩ := final_top_class hreg Top Room B
  obtain ⟨b,P,ba,Rb⟩ := Q _ (max_lt ca R)
  have C := (le_max_left _ _).trans_lt P
  have Db := dc.trans_lt C
  have Mb := (ChainActive.before hreg (.inr M) Rb Db.le).resolve_left Db.ne'
  exact Earlier _ ((le_max_right _ _).trans_lt P) ba Rb Mb (Tail _ C Rb)

include hreg in
/-- An anchored horizon can replace the point anchor in the row
test. Within the horizon the earlier source row supplies the
finite-layer marker or a genuine terminal escape. Beyond the
horizon the anchor itself rules out a strict crossing. -/
theorem anchored_horizon_fixed_or_escape
    (U : QuietObstruction q d t δ)
    (e : E n x y) (V : y n < δ) (H : j ≤ y n) (s : i < n)
    (X : FiniteLayer a (x i)) (L : x i ≤ l)
    (Top : Reach a l) (lj : l < j) (Anc : AnchoredBefore d r l j)
    (Row : SourceRow (o) d a t δ) (S : ChainStop d r (x i) (y n))
    (dr : d ≤ r) (rX : r ≤ x i) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : LocalMarker d r n x y) :
    x i = y i ∨ SourceEscape (o) d a n x y i := by
  classical
  rcases le_or_gt (y i) l with Bound|Cross
  · have K := X.le.trans (e.shape.le _ s.le)
    rcases Row e V s K Y (Top.lower K Bound) M with ⟨Mk,_⟩|Esc
    · exact .inl (marked_finite e Mk.here s.le X)
    exact .inr Esc
  · obtain ⟨b,B,T⟩ := Anc
    obtain ⟨f,R,Z⟩ := pin_with_local_marker hreg U e V s
      ((dr.trans rX).trans (e.shape.le _ s.le)) Y M P S T (B.trans_le H)
      (F:={l,y i}) (by
        intro z m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        exact m.elim (fun E => E.trans_lt (lj.trans_le H))
          (fun E => E.trans_lt (e.shape.right _ _ s le_rfl)))
    exact (L.not_gt (Z.trans_lt ((R.mono _ (by simp) _ (by simp) Cross).trans_eq
      (R.pin _ s.le (by simp))))).elim

#print axioms cofinal_input_inherits_horizon
#print axioms anchored_horizon_fixed_or_escape
end LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonCover
