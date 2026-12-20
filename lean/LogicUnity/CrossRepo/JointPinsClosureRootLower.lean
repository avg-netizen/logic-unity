import LogicUnity.CrossRepo.JointPinsClosureBandTerminal
import LogicUnity.CrossRepo.JointPinsClosureWindowInterior

/-!
# Repair of a row with all proper inputs below an arbitrary protected start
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

theorem stretch_lower (e : E n x y)
    (Y : ∀ i < n, y i < j) (X : x n < j) (R : j ≤ y n)
    (T : Reach j (f (y n))) (L : ∀ z ∈ F, z < j → f z = z) (m : On F n x y) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have P := e.weaken le_rfl X.le R Y (.inr rfl)
  have V := P.lift (c:=f (y n)) (by simpa using T)
  apply E.congr V
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact (L _ (m _ le_rfl).1 X).symm
    rw [Function.update_of_ne h.ne]
    exact (L _ (m _ h.le).1 ((e.shape.le _ h.le).trans_lt (Y _ h))).symm
  intro i h
  rcases h.eq_or_lt with rfl|h
  · exact Function.update_self ..
  rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
  exact (L _ (m _ h.le).2 (Y _ h)).symm

theorem restore_lower (H : FiniteLayer j k) (e : E n x y) (m : On F n x y)
    (w : k < y n) (Y : ∀ i < n, y i < j) (R : Reach j (y n))
    (Q : Reach j (f (y n))) (V : k < f (y n))
    (O : OrderOn F (restoreThrough k f)) (P : E n (f ∘ x) (f ∘ y))
    (K : k ∈ F) (M : k ≤ f k) (A : OrderOn F f) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  classical
  have B : restoreThrough k f (y n) = f (y n) := if_neg w.not_ge
  have T : Reach j (restoreThrough k f (y n)) := B.symm ▸ Q
  rcases lt_or_ge (x n) j with h|h
  · exact stretch_lower e Y h (H.le.trans w.le) T
      (fun _ _ g => if_pos (g.le.trans H.le)) m
  rcases le_or_gt (x n) k with u|u
  · exact restore_terminal e h u w Y R Q V
      (fun g => (H.lower h u).no_reach g (u.trans_lt w))
  have X : restoreThrough k f (x n) = f (x n) := if_neg u.not_ge
  rcases Nat.eq_zero_or_pos n with rfl|l
  · exact P.congr (fun _ p => by rw [Nat.eq_zero_of_le_zero p]; exact X.symm)
      (fun _ p => by rw [Nat.eq_zero_of_le_zero p]; exact B.symm)
  have D := H.le.trans (M.trans (A _ K _ (m _ le_rfl).1 u).le)
  have Z := carried e R l h Y (D.trans_eq X.symm) ((image_shape e.shape O m).le _ le_rfl) T
  refine Z.congr ?_ ?_
  · intro i q
    rcases q.eq_or_lt with rfl|q
    · exact if_neg h.not_gt
    have t := (e.shape.le _ q.le).trans_lt (Y _ q)
    exact (show resetAt j (restoreThrough k f) (x i) = x i from if_pos t).trans
      (show restoreThrough k f (x i) = x i from if_pos (t.le.trans H.le)).symm
  intro i q
  rcases q.eq_or_lt with rfl|q
  · exact if_neg (H.le.trans w.le).not_gt
  exact (show resetAt j (restoreThrough k f) (y i) = y i from if_pos (Y _ q)).trans
    (show restoreThrough k f (y i) = y i from if_pos ((Y _ q).le.trans H.le)).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.stretch_lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_lower
