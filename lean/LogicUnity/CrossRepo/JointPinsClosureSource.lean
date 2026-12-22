import LogicUnity.CrossRepo.JointPinsClosureInputTop

/-!
# Origins of direct pins on an incoming reach path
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- A pinned pair strictly above d. Pins based at d are handled
by the original exceptional-row theorem. -/
structure PinnedFrom (d b w : Ω) : Prop where
  low : d < b
  lt : b < w
  pin : ∃ k, DirectPin b w k

def IncomingPin (d w : Ω) := ∃ b, PinnedFrom d b w

def EarlierLast (z d j : Ω) := ∀ b < j, AnyMotion z d b → LastInput b

/-- No direct pin based strictly above d can cross a moving
accumulation before the cut. -/
def ClearLimits (z d j : Ω) :=
  ∀ v < j, AnyMotion z d v → ReachCofinal v v → ¬IncomingPin d v

def GoodLimits (z d j t δ : Ω) :=
  ∀ v < j, AnyMotion z d v → ReachCofinal v v → GuardTail d v t δ

def PlainChildren (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ∀ b, ChainActive z d b → ReachParent b v →
    ¬IncomingPin d v → RowGuard d v t δ

theorem PinnedFrom.reach (P : PinnedFrom d b w) : Reach b w := P.pin.choose_spec.reach

theorem PinnedFrom.cofinal (P : PinnedFrom d b w) : ReachCofinal b b :=
  P.pin.choose_spec.cofinal P.lt

theorem PinnedFrom.above (P : PinnedFrom d b w) (M : AnyMotion (o) d w) :
    AnyMotion (o) d b :=
  (ChainActive.before hreg (.inr M) P.reach P.low.le).resolve_left P.low.ne'

theorem PinnedFrom.active (P : PinnedFrom d b w) (M : AnyMotion (o) d b) :
    AnyMotion (o) d w :=
  P.pin.choose_spec.active hreg M P.lt

include hreg in
theorem PinnedFrom.trim (P : PinnedFrom d b w) (h : b < v) (R : Reach v w) :
    PinnedFrom d b v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  exact ⟨P.low,h,k,P.pin.choose_spec.pull R h K⟩

theorem GoodLimits.clear (G : GoodLimits (o) d j t δ)
    (U : QuietObstruction q d t δ) : ClearLimits (o) d j := by
  rintro v h M Q ⟨b,Y⟩
  exact (G _ h M Q).no_cross hreg U Y.pin.choose_spec Y.low Y.lt (reach_refl _)

theorem ClearLimits.order (G : ClearLimits (o) d j)
    (M : AnyMotion (o) d w) (P : PinnedFrom d b w) (V : PinnedFrom d a v)
    (K : a < j) (R : Reach a w) : a ≤ b := by
  apply le_of_not_gt
  intro h
  have E := P.trim hreg h R
  exact G _ K ((ChainActive.before hreg (.inr M) R V.low.le).resolve_left V.low.ne') V.cofinal ⟨_,E⟩

theorem ClearLimits.unique (G : ClearLimits (o) d j) (K : w ≤ j)
    (M : AnyMotion (o) d w) (P : PinnedFrom d b w) (V : PinnedFrom d a w) : a = b :=
  (G.order hreg M P V (V.lt.trans_le K) V.reach).antisymm
    (G.order hreg M V P (P.lt.trans_le K) P.reach)

theorem LastAt.bound_before (H : LastAt b j) (P : PinnedFrom d b u) (K : u < j) :
    ∃ r, u ≤ r ∧ r < j ∧ ∀ v, r < v → v < j → ¬PinnedFrom d b v := by
  obtain ⟨r,l,g,h,T,Y⟩ := H _ _ P.lt K P.pin.choose_spec
  refine ⟨r,Y _ _ P.lt K P.pin.choose_spec,h,?_⟩
  exact fun _ s k V => s.not_ge (Y _ _ V.lt k V.pin.choose_spec)

#print axioms PinnedFrom.trim
#print axioms GoodLimits.clear
#print axioms ClearLimits.unique
#print axioms LastAt.bound_before

end LogicUnity.CrossRepo.JointPinsClosure
