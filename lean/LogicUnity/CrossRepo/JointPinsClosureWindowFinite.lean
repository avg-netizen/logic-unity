import LogicUnity.CrossRepo.JointPinsClosureWindowLift

/-!
# Lifting every finite successor whose predecessor is stationary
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.input_mark (e : E n x y) (s : i < n)
    (h : u ≤ x i) (k : y i ≤ v)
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
    exacts [D.motion.1.trans Z,(D.start hreg).trans Z,Z,e.shape.right _ _ s le_rfl,L _ m]
  intro F f P I
  have X : d ∈ F := I (by simp [B])
  have V : a ∈ F := I (by simp [B])
  have U : u ∈ F := I (by simp [B])
  have G : y i ∈ F := I (by simp [B])
  have fd := J _ _ P (fun _ m => I (by simp [B,m]))
  have T : Reach (f a) (f (y i)) := P.keep _ _ _ (Reach.lower D.band.top.1
    ((D.start hreg).le.trans Y) (k.trans D.inside)) (fun _ _ => ⟨V,G⟩)
  have H : Reach (f u) (f (y i)) := P.keep _ _ _ ((D.reach hreg).lower Y k) (fun _ _ => ⟨U,G⟩)
  rw [P.pin _ s.le G] at H T
  have W := (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
  have fa : a ≤ f a := le_of_not_gt fun m =>
    W _ (fd.trans_lt (P.mono _ X _ V D.first.1)) m (T.lower m.le ((D.start hreg).le.trans h))
  exact le_of_not_gt fun j =>
    D.no_age hreg j ((H.lower j.le h).param (fa.trans_lt (P.mono _ V _ U (D.start hreg))))

theorem ShieldedWindow.lift_finite (G : FiniteLayer u k) (L : k ⋖ l) (h : l ≤ v)
    (N : ¬AnyMotion (o) d k) : LiftableRoof u l := by
  have q' := G.le.trans_lt L.lt
  have z := G.next L
  refine ⟨q',?_,fun _ p g => (z.lower p.le g.le).no_reach p g⟩
  intro n x y e Y i s p
  have V := Y.le.trans h
  have b := V.trans_lt (D.bound hreg)
  have J (i) (s : i < n) := (e.shape.right _ _ s le_rfl).le.trans V
  have H (i) (s : i < n) := (J _ s).trans (D.upper hreg)
  have P (i) (s : i < n) (m : d ≤ y i) := D.stuck.limit.floor e b s m (H _ s)
  have W := D.motion.1.le.trans p
  have A := row_system hreg e s D.first.lo ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    (P _ s W) ((e.shape.le _ s.le).trans (H _ s)))
  have M := (A.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)).resolve_right
    (by
      rintro ⟨U,M⟩
      have E := le_antisymm (L.le_of_lt (U.lt.trans_eq Y)) (U.le_of_lt (L.lt.trans_eq Y.symm))
      exact N ⟨_,E ▸ M⟩)
  have low (j) (r : j < n) (m : d ≤ y j) (q : x j < u) : x j = y j := by
    obtain ⟨_,K,_,h',R,_⟩ := D.shields _ q
    exact (R.hold e ((h'.trans q').trans_eq Y.symm) b r (P _ r m) K M).1
  have X := le_of_not_gt fun m => m.not_ge (p.trans_eq (low _ s W m).symm)
  have T := D.input_mark hreg e s X (J _ s) M
  intro j r
  rcases r.eq_or_lt with rfl|r
  · exact marked_finite e T le_rfl
      (z.lower (X.trans (e.shape.left _ _ s le_rfl).le) ((e.shape.le _ le_rfl).trans_eq Y))
  rcases lt_or_ge (y j) d with h'|h'
  · have j' : j < i := by
      by_contra! m
      rcases m.eq_or_lt with rfl|m
      exacts [h'.not_ge W,h'.not_ge (W.trans (e.shape.right _ _ m r.le).le)]
    exact D.stuck.limit.prior e b s W (H _ s) j' h'
  rcases lt_or_ge (x j) u with p|p
  · exact low _ r h' p
  exact marked_finite e T r.le (z.lower p
    ((e.shape.le _ r.le).trans ((e.shape.right _ _ r le_rfl).le.trans_eq Y)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.input_mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.lift_finite
