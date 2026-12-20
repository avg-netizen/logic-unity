import LogicUnity.CrossRepo.JointPinsClosurePairUnpinned

/-!
# Preserving all finite rows when lowering a moving limit and its successor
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

theorem ShieldedWindow.fixed_before (L : LiftableRoof u j) (T : j ≤ v)
    (e : E n x y) (B : y n < δ) (l : i < n) (Y : y i = j) :
    ∀ m < i, x m = y m := by
  intro m h
  have g := (e.shape.right _ _ h l.le).trans_eq Y
  have r := h.trans l
  rcases lt_or_ge (y m) d with k|k
  · exact D.stuck.limit.prior e B l (D.motion.1.le.trans (L.lt.le.trans_eq Y.symm))
      (Y.le.trans (T.trans (D.upper hreg))) h k
  rcases lt_or_ge (y m) u with p|p
  · have J := g.le.trans (T.trans (D.upper hreg))
    have P := D.stuck.limit.floor e B r k J
    have A := row_system hreg e r D.first.lo
      ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower P ((e.shape.le _ r.le).trans J))
    have M := (A.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
      D.stuck.base.bound)).resolve_right (fun z =>
        z.1.2 (e.shape.right _ _ h l.le) (e.shape.right _ _ l le_rfl))
    obtain ⟨_,K,_,h',R,_⟩ := D.shields _ ((e.shape.le _ r.le).trans_lt p)
    exact (R.hold e ((h'.trans (L.lt.trans_eq Y.symm)).trans
      (e.shape.right _ _ l le_rfl)) B r P K M).1
  have Q : E i x y := e.restrict (φ:=id) (fun _ _ h _ => h) rfl l.le
  exact L.proper _ _ _ Q Y _ h p _ h.le

theorem ShieldedWindow.pair_keep (L : LiftableRoof u j) (V : j ≤ v)
    (K : k ≤ v) (A : Reach j k) (Q : PairDrop F f j k z' s')
    (T : TerminalLift z' j) (R : Reach z' s') (g : u ≤ z')
    (e : E n x y) (m : On F n x y) (B : y n ≤ k) :
    E n (f ∘ x) (f ∘ y) := by
  by_cases G : ∃ i < n, j ≤ y i
  · obtain ⟨i,l,p⟩ := G
    have H := e.shape.right _ _ l le_rfl
    have Y := le_antisymm (Q.top.le_of_lt (H.trans_le B)) p
    have W := le_antisymm B (le_of_not_gt (Q.top.2 (p.trans_lt H)))
    rcases ((e.shape.le _ l.le).trans_eq Y).eq_or_lt with X|X
    · have P := D.fixed_before hreg L V e
        (B.trans_lt (K.trans_lt (D.bound hreg))) l Y
      have M := le_antisymm ((e.shape.le _ le_rfl).trans B)
        (le_of_not_gt (Q.top.2 (X.symm.trans_lt (e.shape.left _ _ l le_rfl))))
      refine (E.refl (image_shape e.shape Q.order m).left).congr (fun _ _ => rfl) ?_
      intro h r
      apply congrArg f
      rcases r.eq_or_lt with rfl|r
      · exact M.trans W.symm
      rcases lt_trichotomy h i with a|rfl|a
      · exact P _ a
      · exact X.trans Y.symm
      exact (Q.top.2 (p.trans_lt (e.shape.right _ _ a r.le))
        ((e.shape.right _ _ r le_rfl).trans_le B)).elim
    exact Q.moved T e m W l Y X
  push Not at G
  exact Q.unpinned L ((D.reach hreg).lower (L.lt.le.trans Q.top.le) K) A R g e m B G

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.fixed_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.pair_keep
