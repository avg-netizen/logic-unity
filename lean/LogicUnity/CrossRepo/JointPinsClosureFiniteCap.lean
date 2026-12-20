import LogicUnity.CrossRepo.JointPinsClosureRestartMixed

/-!
# Bounded motions at a limiting start

At a limiting common start, a finite bound on the inputs
moving to the start forces every finite output to stay put
in rows above that bound. The start itself then has a lower
test in every row carrying a proper input in common reach.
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


open JointPinsFiniteGapRigidity
variable {i : ℕ} {r : Ω}

structure FiniteCap (q d b t : Ω) : Prop where
  base : Region q t S
  limit : RegionLimit q d t S
  gt : d < b
  band : FiniteLayer d b
  far : ¬NearLayer d t
  cap : ∀ a r, Motion (o) a d r → r ≤ t → r < b

theorem FiniteCap.long (L : FiniteCap hreg q d b t) : LongRigid (o) d :=
  L.limit.finite hreg L.far L.base.bound

theorem FiniteCap.bound (L : FiniteCap hreg q d b t) : b < t :=
  NearLayer.apart (.inr L.band) L.far

theorem FiniteCap.high (L : FiniteCap hreg q d b t) : Reach d t :=
  (L.limit.reach hreg (L.gt.trans (L.bound hreg)).le).2

theorem FiniteCap.hold (L : FiniteCap hreg q d b t) (e : E n x y)
    (k : y n < S) (s : b < y n)
    (j : i < n) (v : FiniteLayer d (x i)) : x i = y i := by
  obtain ⟨m,U⟩ := v
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro h
  have W := L.long hreg
  obtain ⟨w,N,_⟩ := finite_motion hreg e j h W.1 (W.2 _ ⟨m,U⟩) U
  have x' := L.base.proper _ _ _ e k _ j (L.limit.1.le.trans (iterSucc_le U))
    (NearLayer.apart (.inr ⟨m,U⟩) L.far).le
  exact w.2 (L.cap _ _ N x') s

theorem FiniteCap.mark (L : FiniteCap hreg q d b t) (e : E n x y)
    (s : b < y n) (j : i < n) (g : d ≤ y i) (u : y i ≤ t) :
    Marked (Response n x y E E) (y n) d d := by
  have R := (L.high hreg).lower g u
  have z : d ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with h|h
    · exact g.trans_eq h.symm
    exact incoming_floor hreg (L.long hreg).1 R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) h)
  have N := row_system hreg e j ((botElem_le hreg _).trans_lt L.limit.1)
    ((L.high hreg).lower z ((e.shape.le _ j.le).trans u))
  exact (N.dichotomy hreg (L.long hreg).1).resolve_right fun H =>
    H.1.2 (L.cap _ _ H.2 u) s

theorem FiniteLayer.no_reach (K : FiniteLayer d r) (h : d < r) (k : r < a)
    (R : Reach r a) : False := by
  obtain ⟨m,U⟩ := K
  cases m with
  | zero => exact h.ne (iterSucc_zero.mp U)
  | succ m =>
    obtain ⟨z,_,w⟩ := U
    exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt w k R

theorem FiniteLayer.level (K : FiniteLayer d r) : PrefixLevel d r := by
  obtain ⟨m,U⟩ := K
  induction m generalizing r with
  | zero =>
    obtain rfl := iterSucc_zero.mp U
    exact PrefixLevel.base _
  | succ m ih =>
    obtain ⟨z,h,w⟩ := U
    exact (ih h).next w

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteCap.mark
