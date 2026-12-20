import LogicUnity.CrossRepo.JointPinsClosureInternal

/-!
# Quiet roofs at the boundary of a restart tower

No proper point between the original start and the
boundary moves at any roof reaching that boundary. The
input of any motion down to the boundary inherits this
absence of movement at its own roof.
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
variable {r δ : Ω} {i : ℕ}

def QuietRoof (q a : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n = a → ∀ i < n, q ≤ x i → x i = y i

theorem TowerBoundary.block (U : TowerBoundary q d t δ)
    (M : Motion (o) a p r) (g : q ≤ p) (l : p < d) (h : d ≤ a) (k : a < δ) :
    False := by
  obtain ⟨z,b,w,T,V,H,N,L,A⟩ := U.cover hreg g l
  rcases L.eq_or_lt with rfl|m
  · have r' := T.proper _ _ _ M.2 k 1 (by decide) le_rfl (l.trans U.lt).le
    exact (lt_irrefl _) (T.over M.2 k (i:=1) (by decide) M.1 r' (V.trans_le (H.trans h)))
  obtain ⟨b',j,_,s,_,D⟩ := N _ A
  exact M.1.ne (D _ _ _ M.2 (s.trans_le (H.trans h)) k 1 (by decide) m j)

include hreg in
theorem TowerBoundary.quiet (U : TowerBoundary q d t δ)
    (e : E n x y) (h : d ≤ y n) (k : y n < δ) (j : i < n)
    (g : q ≤ x i) (l : x i < d) : x i = y i := by
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro v
  exact U.block hreg (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) v) g l h k

include hreg in
theorem TowerBoundary.at_start (U : TowerBoundary q d t δ) : QuietRoof q d := by
  intro n x y e Y i j g
  exact U.quiet hreg e Y.ge (Y.trans_lt (U.lt.trans U.base.bound)) j g
    (((e.shape.le _ j.le).trans_lt (e.shape.right _ _ j le_rfl)).trans_eq Y)

theorem TowerBoundary.at_motion_before (U : TowerBoundary q d t δ)
    (room : ∀ p, r ⋖ p → p < δ)
    (M : Motion (o) a d r) (k : r ≤ t) : QuietRoof q r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder r
  have s := room _ w
  intro n x y e Y i j g
  let F := insert q (rowSupport n x y)
  have Q : q ∈ F := Finset.mem_insert_self _ _
  have B : On F n x y := fun _ h =>
    ⟨Finset.mem_insert_of_mem (mem_rowSupport_left h),
      Finset.mem_insert_of_mem (mem_rowSupport_right h)⟩
  have L := U.limit.1.trans M.1
  obtain ⟨f,H,V⟩ := U.base.fixed _ _ _ (M.trim w).2 s 1 (by decide) L.le k F (by
    intro a m
    change a < p
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [L.trans w.lt,rowSupport_lt_of_roof_lt e (Y.trans_lt w.lt) _ m])
  have R : r ∈ F := Y ▸ (B _ le_rfl).2
  have fr : f r = d := H.pin 1 (by decide) R
  have P := H.keep _ _ _ e B
  have A := (congrArg f Y).trans fr
  have W : q ≤ f (x i) := by
    have h := V _ Q le_rfl
    rcases g.eq_or_lt with l|l
    exacts [h.ge.trans_eq (congrArg f l),h.ge.trans (H.mono _ Q _ (B _ j.le).1 l).le]
  have G := U.at_start hreg _ _ _ P A i j W
  exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun l =>
    (H.mono _ (B _ j.le).1 _ (B _ j.le).2 l).ne G

theorem TowerBoundary.at_motion (U : TowerBoundary q d t S)
    (M : Motion (o) a d r) (k : r ≤ t) : QuietRoof q r := by
  refine U.at_motion_before hreg ?_ M k
  intro p w
  exact (le_of_not_gt (w.2 (k.trans_lt U.base.bound))).lt_of_ne fun h =>
    JointPinsStageTwoTest.stageOne_not_covBy hreg _ (h ▸ w)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.at_motion
