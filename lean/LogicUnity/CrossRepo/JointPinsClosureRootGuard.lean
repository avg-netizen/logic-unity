import LogicUnity.CrossRepo.JointPinsClosurePathFirst
import LogicUnity.CrossRepo.JointPinsClosureRootLast

/-!
# A single exceptional input when the lower start has no marker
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

/-- A row with no finite lower bound at d has a single exceptional input. -/
structure RootException (z d : Ω) (n : ℕ) (x y : ℕ → Ω) (i : ℕ) : Prop where
  motion : Motion z (y n) d (y i)
  anchor : x 0 ≤ d
  lower : d ≤ x i
  prior : ∀ m < n, m ≠ i → x m = y m ∧ y m < d

/-- The local row condition is imposed only when a lower bound at d
can be forced. Successor thresholds must exclude a motion at the threshold. -/
structure RootGuard (z d j k l : Ω) : Prop where
  low : d ≤ j
  step : j = k ∨ j ⋖ k
  reach : Reach j l
  safe : ¬AnyMotion z d k
  row : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → k < y n → y n ≤ l →
    i < n → j ≤ y i → Marked (Response n x y E E) (y n) d d →
      Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ k → x m = y m

theorem RootGuard.finite (D : RootGuard z' d j k l) : FiniteLayer j k :=
  D.step.elim (fun h => h ▸ FiniteLayer.base _) (fun H => (FiniteLayer.base j).next H)

theorem RootGuard.raise (D : RootGuard z' d j k l)
    (P : OrderOn F f) (J : j ∈ F) (K : k ∈ F) (A : j ≤ f j) :
    k ≤ f k := by
  rcases D.step with rfl|H
  · exact A
  exact le_of_not_gt (H.2 (A.trans_lt (P _ J _ K H.lt)))

theorem QuietObstruction.exceptional (U : QuietObstruction q d t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (G : d ≤ y i) (Y : y i ≤ t)
    (N : ¬Marked (Response n x y E E) (y n) d d) : RootException (o) d n x y i := by
  classical
  have X := U.limit.floor e V s G Y
  have A := U.limit.rigid hreg U.lt U.base.bound
  have g := (botElem_le hreg _).trans_lt U.limit.1
  have R := (U.limit.reach hreg U.lt.le).2
  have W := row_system hreg e s g (R.lower X ((e.shape.le _ s.le).trans Y))
  obtain ⟨B,M⟩ := (W.dichotomy hreg A).resolve_left N
  refine ⟨M,le_of_not_gt fun H => N ⟨{d},by simpa using G.trans_lt B.lt,
    fun _ _ P I => (P.fix _ (I (Finset.mem_singleton_self _)) H).ge⟩,X,?_⟩
  intro m b h
  have w := h.lt_or_gt.resolve_right fun l =>
    B.2 (e.shape.right _ _ l b.le) (e.shape.right _ _ b le_rfl)
  have p := e.shape.right _ _ w s.le
  have L := p.le.trans Y
  have Z : y m < d := by
    refine lt_of_not_ge fun r => N ?_
    have F := U.limit.floor e V b r L
    exact (row_system hreg e b g (R.lower F ((e.shape.le _ b.le).trans L))).interior
      hreg A p B.lt
  exact ⟨U.limit.prior e V s G Y w Z,Z⟩

theorem QuietObstruction.safe_succ (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (H : j ⋖ k) (V : k ≤ t) : ¬AnyMotion (o) d k := by
  rintro ⟨_,N⟩
  exact M.choose_spec.1.ne (U.quiet_at hreg N V _ _ _ (M.choose_spec.trim H).2
    rfl 1 (by decide) U.limit.1.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.raise
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.exceptional
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.safe_succ
