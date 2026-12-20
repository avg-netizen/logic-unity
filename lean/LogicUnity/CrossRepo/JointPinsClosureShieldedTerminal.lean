import LogicUnity.CrossRepo.JointPinsClosureShieldedPins

/-!
# Repairing terminal rows at the three successive anchors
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.terminal (e : E n x y) (k : w' < y n) (V : y n ≤ v)
    (L : x n ≤ w') (h : d ≤ x n) (s : w' < f (y n)) (z' : f (y n) ≤ v) :
    E n (restoreThrough w' f ∘ x) (restoreThrough w' f ∘ y) := by
  have B := D.band
  have U := D.stuck
  have K := V.trans_lt (D.bound hreg)
  have W (z) (q : z < y n) := q.le.trans V
  have I (i) (j : i < n) := W _ (e.shape.right _ _ j le_rfl)
  have A := (D.start hreg).trans (D.cut hreg)
  rcases lt_or_ge (x n) a with x'|x'
  · obtain ⟨b',g,z,C'⟩ := B.first.below _ x'
    have Y (i) (j : i < n) : y i < d := by
      by_contra! T
      have X := U.limit.floor e K j T ((I _ j).trans (D.upper hreg))
      have Y := e.shape.left _ _ j le_rfl
      have Q := (D.touch hreg e K k W j X (Y.le.trans L)).2
      exact (z.trans (A.trans k)).not_ge
        (C'.level.blocks (Q.age e (X.trans_lt Y)) g.le)
    have R := (U.limit.reach hreg U.lt.le).2
    have b := D.first.1.trans A
    exact restore_terminal e h L k Y (R.lower (b.trans k).le (V.trans (D.upper hreg)))
      (R.lower (b.trans s).le (z'.trans (D.upper hreg))) s
      (fun h R => (z.trans (A.trans k)).not_ge (C'.level.blocks (R.param h) g.le))
  rcases lt_or_ge (x n) u with G|G
  · obtain ⟨l,m,_,g,T,_⟩ := D.shields _ G
    have y' := g.trans ((D.cut hreg).trans k)
    have Y (i) (j : i < n) : y i < a := by
      by_contra! p'
      have X := U.limit.floor e K j (D.first.1.le.trans p') ((I _ j).trans (D.upper hreg))
      have Y := e.shape.left _ _ j le_rfl
      obtain ⟨P,Q⟩ := D.touch hreg e K k W j X (Y.le.trans L)
      have Z := p'.trans_eq P.symm
      have R := B.guarded_promote hreg U (D.base_guard hreg).anchor (D.cut hreg).le
        e K k j Z (.inr V) ((I _ j).trans D.inside) Q
      exact y'.not_ge (T.level.blocks (R.age e (Z.trans_lt Y)) m)
    exact restore_terminal e x' L k Y (Reach.lower B.top.1 (A.trans k).le (V.trans D.inside))
      (Reach.lower B.top.1 (A.trans s).le (z'.trans D.inside)) s
      (fun g R => y'.not_ge (T.level.blocks (R.param g) m))
  have T := D.gate
  have Y (i) (j : i < n) : y i < u := by
    by_contra! p'
    have X := D.first_floor hreg e K k W j p'
    have Y := e.shape.left _ _ j le_rfl
    have J := (D.touch hreg e K k W j (D.motion.1.le.trans X) (Y.le.trans L)).2
    have R := D.promote_input hreg e K k W j X J
    exact k.not_ge (T.blocks (R.age e (X.trans_lt Y)) L)
  exact restore_terminal e G L k Y ((D.reach hreg).lower ((D.cut hreg).trans k).le V)
    ((D.reach hreg).lower ((D.cut hreg).trans s).le z') s
    (fun h R => k.not_ge (T.blocks (R.param h) L))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.terminal
