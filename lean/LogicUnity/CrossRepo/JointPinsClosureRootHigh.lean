import LogicUnity.CrossRepo.JointPinsClosureRootDrop
import LogicUnity.CrossRepo.JointPinsClosureRootInput
import LogicUnity.CrossRepo.JointPinsClosurePairKeep

/-!
# Restoring a finite prefix while lowering a reachable interval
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
variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.control (H : j ⋖ k) (R : Reach j l) : RootControl j k l :=
  ⟨.inr H,R,fun e h t s g =>
    D.guard_high hreg H e h (R.lower (H.le.trans h.le) t) s g⟩

omit D in
theorem MovingBase.control (A : MovingBase hreg q d a p c t δ b r u w v j)
    (H : j ⋖ k) (R : Reach j l) : RootControl j k l :=
  (A.controlled hreg).control hreg H R

omit D in
include hreg in
theorem RootControl.lower_high (C' : RootControl j k l) (e : E n x y) (m : On F n x y)
    (P : PosCopy s' a F f) (B : z' ∈ F) (G : z' < j) (Z : z' ≤ f z')
    (V : y n ≤ l) (h : k < y n) (s : i < n) (g : j ≤ y i) :
    E n (restoreThrough z' f ∘ x) (restoreThrough z' f ∘ y) := by
  have T := C'.fix e h V s g
  have H := C'.finite
  have W : FixThrough z' n x y := by
    intro F low
    obtain ⟨f,Q,V⟩ := T F low
    exact ⟨f,Q,fun _ m r => V _ m (r.trans (G.le.trans H.le))⟩
  have X := (C'.row e h V s g).2
  have Y := lt_of_not_ge fun p => h.not_ge ((X _ le_rfl p).symm.le.trans p)
  rcases le_or_gt (x 0) z' with L|L
  · exact mapped_suffix hreg P e m W B B le_rfl Z (G.trans (H.le.trans_lt Y)) L
      (fun _ p a => X _ p.le (a.trans (G.le.trans H.le)))
      (fun _ _ _ E A B _ _ => through_head E (A.trans B.symm) (Z.trans_eq A.symm))
  have Q (i) (p : i ≤ n) : z' < x i :=
    (Nat.zero_le i).eq_or_lt.elim (fun a => L.trans_eq (congrArg x a))
      (fun a => L.trans (e.shape.left _ _ a p))
  exact (P.keep _ _ _ e m).congr (fun _ p =>
    (show restoreThrough z' f _ = _ from if_neg (Q _ p).not_ge).symm)
    (fun _ p => (show restoreThrough z' f _ = _ from
      if_neg ((Q _ p).trans_le (e.shape.le _ p)).not_ge).symm)

theorem ControlledBase.lower_all (H : j ⋖ k) (R : Reach j l)
    (P : PosCopy s' d F f) (B : z' ∈ F) (J : j ∈ F) (K : k ∈ F)
    (A : u ≤ z') (G : z' < j) (Z : z' ≤ f z')
    (I : ∀ z ∈ F, z < j → z ≤ z') (W : ∀ z ∈ F, z ≤ l)
    (L : LiftableRoof u (f j)) (M : f j ⋖ f k) (V : ∀ z ∈ F, f z < j)
    (e : E n x y) (m : On F n x y) :
    E n (restoreThrough z' f ∘ x) (restoreThrough z' f ∘ y) := by
  have Y := W _ (m _ le_rfl).2
  rcases le_or_gt (y n) k with h|h
  · have T := D.step_up hreg H
    have Q : PairDrop F (restoreThrough z' f) j k (f j) (f k) :=
      ⟨H,M,V _ J,restore_order P.mono B Z,
        fun _ b h => (I _ b h).trans_lt (Z.trans_lt (P.mono _ B _ J G)),
        fun _ b h => if_pos (I _ b h),if_neg G.not_ge,if_neg (G.trans H.lt).not_ge⟩
    have U := P.keep _ _ _ T (fun _ _ => ⟨J,K⟩)
    exact D.pair_keep hreg D.roof D.within (D.capped hreg T) T Q
      (L.terminal (D.reached hreg) (V _ J).le) U L.lt.le e m h
  by_cases T : ∃ i < n, j ≤ y i
  · obtain ⟨_,p,q⟩ := T
    exact (D.control hreg H R).lower_high hreg e m P B G Z Y h p q
  push Not at T
  exact lower_unpinned e m P B J A G Z D.roof (D.reached hreg)
    (R.lower (H.le.trans h.le) Y) (H.le.trans h.le) (V _ (m _ le_rfl).2) I T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.control
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.control
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.lower_high
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.lower_all
