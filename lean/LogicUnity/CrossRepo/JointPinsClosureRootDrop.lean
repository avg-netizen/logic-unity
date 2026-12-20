import LogicUnity.CrossRepo.JointPinsClosureRootFix
import LogicUnity.CrossRepo.JointPinsClosureShiftFixed

/-!
# Lowering an unpinned roof across an interval of arbitrary length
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

/-- Restore the input prefix through b when both terminal points were
lowered into the gap between b and j, or the left point was already low. -/
theorem lower_unpinned (e : E n x y) (m : On F n x y)
    (P : PosCopy l d F f) (B : b ∈ F) (J : j ∈ F) (a : u ≤ b)
    (G : b < j) (Z : b ≤ f b) (L : LiftableRoof u j)
    (V : Reach u j) (R : Reach j (y n)) (h : j ≤ y n) (t : f (y n) < j)
    (I : ∀ z ∈ F, z < j → z ≤ b) (A : ∀ i < n, y i < j) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have X := e.shape.le _ le_rfl
  have H := image_shape e.shape (restore_order P.mono B Z) m
  have Y := G.trans_le h
  have W : restoreThrough b f (y n) = f (y n) := if_neg Y.not_ge
  have M := Z.trans_lt (P.mono _ B _ J G)
  have U : Reach (f j) (f (y n)) := P.keep _ _ _ R
    (fun _ _ => ⟨J,(m _ le_rfl).2⟩)
  have Q (E' : At n x y (restoreThrough b f (x n)) (f (y n))) :
      E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
    apply E.congr E'
    · intro i p
      rcases p.eq_or_lt with rfl|p
      · exact Function.update_self ..
      rw [Function.update_of_ne p.ne]
      exact (show restoreThrough b f (x i) = x i from if_pos
        (I _ (m _ p.le).1 ((e.shape.le _ p.le).trans_lt (A _ p)))).symm
    intro i p
    rcases p.eq_or_lt with rfl|p
    · exact (Function.update_self ..).trans W.symm
    rw [Function.update_of_ne p.ne]
    exact (show restoreThrough b f (y i) = y i from if_pos (I _ (m _ p.le).2 (A _ p))).symm
  have D := (H.le _ le_rfl).trans_eq W
  have K (i) (p : i < n) := (I _ (m _ p.le).2 (A _ p)).trans_lt M
  have e' := JointPinsCoreHardWalls.reach_le U
  rcases lt_or_ge (x n) j with w|w
  · have E : restoreThrough b f (x n) = x n := if_pos (I _ (m _ le_rfl).1 w)
    exact Q (e.weaken E.ge D (t.le.trans h) (fun _ p => (K _ p).trans_le e') (.inr E))
  have F' : restoreThrough b f (x n) = f (x n) := if_neg (G.trans_le w).not_ge
  rcases Nat.eq_zero_or_pos n with rfl|p
  · exact (P.keep _ _ _ e m).congr
      (fun _ h => by rw [Nat.eq_zero_of_le_zero h]; exact F'.symm)
      (fun _ h => by rw [Nat.eq_zero_of_le_zero h]; exact W.symm)
  have g := (w.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun g => (P.mono _ J _ (m _ le_rfl).1 g).le)).trans_eq F'.symm
  apply Q
  by_cases N : ∃ i < n, u ≤ y i
  · obtain ⟨i,z,r⟩ := N
    have T := shorten_terminal e p R w A le_rfl le_rfl h
    have EE := L.proper _ _ _ T (Function.update_self ..) i z
      (by rwa [Function.update_of_ne z.ne])
    have C' := update_inc e.shape.left (e'.trans (t.le.trans w))
      (fun i l => (e.shape.le _ l.le).trans_lt (K i l))
    have D' : At n x y (f j) (f (y n)) := by
      refine ((E.refl C').lift (c:=f (y n)) (by simpa using U)).congr (fun _ _ => rfl) ?_
      intro i l
      rcases l.eq_or_lt with rfl|l
      · simp
      simpa [l.ne] using EE _ l.le
    exact D'.weaken p g D le_rfl (fun _ i => (K _ i).trans_le e')
  push Not at N
  exact shorten_terminal e p (JointPinsCoreHardWalls.reach_trans V R) (L.lt.le.trans w)
    N ((a.trans M.le).trans g) D (t.le.trans h)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.lower_unpinned
