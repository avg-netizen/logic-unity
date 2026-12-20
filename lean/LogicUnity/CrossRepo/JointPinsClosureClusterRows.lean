import LogicUnity.CrossRepo.JointPinsClosureClusterRegion

/-!
# The first moving accumulation has row agreement at each earlier start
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

/-- A limit of starts reaching j, with row agreement at every strict
predecessor of j along this path. -/
structure GuardLimit (d j t δ : Ω) : Prop where
  low : d < j
  bound : j ≤ t
  cofinal : ReachCofinal j j
  rows : ∀ a, d ≤ a → a < j → Reach a j → ∀ l, Reach j l → RowGuard d a l δ
  tail : ∀ z < j, ∃ b, z < b ∧ b < j ∧ Reach b j ∧ RowGuard d b t δ

theorem RowGuard.lower (P : RowGuard d p t δ) (V : l ≤ t) : RowGuard d p l δ :=
  fun {_ _ _ _} e v s g b => P e v s g (b.trans V)

theorem NoMovingCluster.limit (N : NoMovingCluster (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (M : AnyMotion (o) d j) (Q : ReachCofinal j j) : GuardLimit d j t δ := by
  suffices H : ∀ a, d ≤ a → a < j → Reach a j → RowGuard d a t δ by
    refine ⟨M.choose_spec.1,B,Q,?_,?_⟩
    · intro a g h R l X
      exact (H a g h R).lower (U.base.top.2 (reach_trans
        (Reach.lower U.base.top.1 (U.limit.1.trans M.choose_spec.1).le B) X))
    intro z h
    obtain ⟨b,g,k,R⟩ := Q _ (max_lt M.choose_spec.1 h)
    exact ⟨_,(le_max_right _ _).trans_lt g,k,R,H _ ((le_max_left _ _).trans g.le) k R⟩
  intro a g h R
  rcases g.eq_or_lt with rfl|g
  · exact RowGuard.base U
  have H := ChainActive.before hreg (Or.inr M) R g.le
  have L := (U.limit.reach hreg U.lt.le).2.lower g.le (h.le.trans B)
  obtain ⟨p,G,T⟩ := reach_parent_of_gap hreg L g (N _ h (H.resolve_left g.ne'))
  obtain ⟨_,D⟩ := N.nodes hreg U J B _ h (no_step_of_reach R h)
    _ (H.before hreg T.reach G) T
  exact D.row

variable (D : GuardLimit d j t δ)
include D

theorem GuardLimit.before (e : E n x y) (V : y n < δ)
    (s : i < n) (g : j ≤ y i) (_v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) (r : m ≤ n) (h : x m < j) :
    x m = y m := by
  obtain ⟨a,b,k,W⟩ := D.cofinal _ (max_lt D.low h)
  have G := (le_max_left _ _).trans b.le
  have X := (le_max_right _ _).trans b.le
  exact (D.rows a G k W _ R e V s (k.le.trans g) le_rfl (reach_trans W R) M).2 m r X

theorem GuardLimit.floor (e : E n x y) (V : y n < δ)
    (s : i < n) (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) : j ≤ x i :=
  le_of_not_gt fun h => h.not_ge (g.trans_eq (D.before e V s g v R M s.le h).symm)

include hreg in
theorem GuardLimit.image (U : QuietObstruction q d t δ)
    (P : PosCopy s' b F f) (A : d ∈ F) (Y : w ∈ F) (h : j ≤ w) (v : w ≤ t)
    (X : d ≤ f d) (L : f d < j) (K : j ≤ f w) (Y' : Reach j l) :
    RowGuard d (f d) l δ := by
  have R : Reach (f d) (f w) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans h) v)
    (fun _ _ => ⟨A,Y⟩)
  exact D.rows _ X L (R.lower L.le K) _ Y'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.NoMovingCluster.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.floor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.image
