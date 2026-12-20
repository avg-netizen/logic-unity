import LogicUnity.CrossRepo.JointPinsClosureOverlapClear

/-!
# Marking the lower input of a reachable pair on all marked rows of its interval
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

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem Overlap.mark (R : Reach u v)
    (e : E n x y) (s : i < n) (h : u ≤ x i) (k : y i ≤ v)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) u u := by
  classical
  obtain ⟨A,L,J⟩ := M
  let B := {d,a,u,y i} ∪ A
  have Y := h.trans (e.shape.le _ s.le)
  have Z := Y.trans_lt (e.shape.right _ _ s le_rfl)
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [D.low.1.trans Z,D.age.lo.trans Z,Z,e.shape.right _ _ s le_rfl,L _ m]
  intro F f P I
  have X : d ∈ F := I (by simp [B])
  have V : a ∈ F := I (by simp [B])
  have U : u ∈ F := I (by simp [B])
  have G : y i ∈ F := I (by simp [B])
  have fd := J _ _ P (fun _ m => I (by simp [B,m]))
  have T : Reach (f a) (f (y i)) := P.keep _ _ _ (Reach.lower D.band.top.1
    (D.age.lo.le.trans Y) (k.trans D.inside)) (fun _ _ => ⟨V,G⟩)
  have H : Reach (f u) (f (y i)) := P.keep _ _ _ (R.lower Y k) (fun _ _ => ⟨U,G⟩)
  rw [P.pin _ s.le G] at H T
  have W := (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
  have fa : a ≤ f a := le_of_not_gt fun m =>
    W _ (fd.trans_lt (P.mono _ X _ V D.first.1)) m (T.lower m.le (D.age.lo.le.trans h))
  exact le_of_not_gt fun j =>
    D.clear hreg j ((H.lower j.le h).param (fa.trans_lt (P.mono _ V _ U D.age.lo)))

theorem Overlap.floor (e : E n x y) (s : i < n) (h : u ≤ y i)
    (g : w < y n) (k : y n ≤ v) : u ≤ x i := by
  have B := D.before_top hreg
  have z := D.stuck.limit.floor e (k.trans_lt (B.trans D.stuck.base.bound))
    s (D.low.1.le.trans h) ((e.shape.right _ _ s le_rfl).le.trans (k.trans B.le))
  exact le_of_not_gt fun m => m.not_ge (h.trans_eq
    (D.quiet hreg e g k s z (m.le.trans D.low.hi.le)).symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.floor
