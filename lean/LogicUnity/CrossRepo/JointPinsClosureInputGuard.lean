import LogicUnity.CrossRepo.JointPinsClosureInputFirst

/-!
# Guards at the origin of the first input limit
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

include hreg in
theorem GuardTail.exception (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
    (X : SpineStop d j) (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (N : ¬Marked (Response n x y E E) (y n) j j) :
    y i ⋖ y n ∧ RootException d j n x y i := by
  classical
  obtain ⟨B,H⟩ := (D.dichotomy hreg U X e V s g v R M).resolve_left N
  refine ⟨B,H,le_of_not_gt fun L => N ⟨{j},by simpa using g.trans_lt B.lt,
    fun _ _ P I => (P.fix _ (I (Finset.mem_singleton_self _)) L).ge⟩,
    D.floor e V s g v R M,?_⟩
  intro m p a
  have w := a.lt_or_gt.resolve_right fun l =>
    B.2 (e.shape.right _ _ l p.le) (e.shape.right _ _ p le_rfl)
  have k := e.shape.right _ _ w s.le
  have L : y m < j := by
    refine lt_of_not_ge fun r => ?_
    have T := (D.dichotomy hreg U X e V p r (k.le.trans v) (R.lower r k.le) M).resolve_left N
    exact T.1.2 k B.lt
  exact ⟨D.before e V s g v R M p.le ((e.shape.le _ p.le).trans_lt L),L⟩

structure FirstInput (z d b j : Ω) : Prop where
  prior : PinInitial z d j
  moves : AnyMotion z d b
  limit : InputLimit b j

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
variable (D : FirstInput (botElem hreg) d b j) (B : j ≤ t)
include hreg U J D B

theorem FirstInput.guards : GoodLimits (o) d j t δ :=
  D.prior.limits hreg U ((D.prior.source_nodes hreg U J B).plain hreg) B

theorem FirstInput.clear : ClearLimits (o) d j :=
  (D.guards hreg U J B).clear hreg U

theorem FirstInput.direct (K : j ⋖ k) : DirectPin b j k :=
  D.limit.first_pin hreg D.moves U J D.prior B K

theorem FirstInput.pinned : PinnedFrom d b j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨_,K⟩ := exists_covBy_of_noMaxOrder j
  exact ⟨D.moves.choose_spec.1,D.limit.lt,_,D.direct hreg U J B K⟩

theorem FirstInput.active : AnyMotion (o) d j :=
  (D.pinned hreg U J B).active hreg D.moves

theorem FirstInput.root : GuardTail d b t δ :=
  D.guards hreg U J B _ D.limit.lt D.moves (D.pinned hreg U J B).cofinal

theorem FirstInput.escape (V : y i = j)
    (P : Marked (Response n x y E E) (y n) b b) : ¬SourceEscape (o) d p n x y i := by
  intro X
  obtain ⟨a,_,Z,N⟩ := X.unmarked
  rw [V] at Z
  obtain rfl := (D.clear hreg U J B).unique hreg le_rfl (D.active hreg U J B)
    (D.pinned hreg U J B) Z
  exact N P

theorem FirstInput.prior_row (K : p < j) (H : Reach p j) (G : b ≤ p) :
    SourceRow (o) d p t δ := by
  have M := D.limit.predecessor hreg D.moves G K H
  by_cases Q : ReachCofinal p p
  · exact (D.guards hreg U J B _ K M Q).source_row hreg U M
      (fun _ h => D.clear hreg U J B _ (h.trans K))
  have g := M.choose_spec.1
  have R := (U.limit.reach hreg U.lt.le).2.lower g.le (K.le.trans B)
  obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg R g Q
  obtain ⟨_,T⟩ := D.prior.source_nodes hreg U J B _ K (no_step_of_reach H K) _
    (ChainActive.before hreg (.inr M) A.reach G) A
  exact T.row

#print axioms GuardTail.exception
#print axioms FirstInput.root
#print axioms FirstInput.escape
#print axioms FirstInput.prior_row

end LogicUnity.CrossRepo.JointPinsClosure
