import LogicUnity.CrossRepo.JointPinsClosureClusterInterior

/-!
# The exact immediate exception at a cofinal moving limit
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
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

theorem GuardLimit.dichotomy (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion d (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := D.floor e V s g v R M
  have nz := (botElem_le hreg _).trans_lt D.low
  have A := row_system hreg e s nz (R.lower X (e.shape.le _ s.le))
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,g,A.mark⟩
  have b : w ≤ y i := le_of_not_gt (K _ ⟨g,A.mark⟩)
  rcases l.eq_or_lt with rfl|h
  · exact Or.inl Y
  obtain ⟨k,p⟩ := exists_covBy_of_noMaxOrder w
  have N := D.rise hreg U e V s h b v R M Y (fun _ a q m => K _ ⟨a,m⟩ q) p
  have c := e.shape.right _ _ s le_rfl
  rcases (le_of_not_gt (p.2 (b.trans_lt c))).eq_or_lt with r|r
  · subst k
    have E := b.eq_or_lt.resolve_right fun z => p.2 z c
    exact Or.inr (E ▸ (show w ⋖ y n ∧ Motion d (y n) j w from ⟨p,N⟩))
  exact Or.inl (D.interior hreg U e V s h b v R M Y N r)

theorem GuardLimit.exception (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (N : ¬Marked (Response n x y E E) (y n) j j) :
    y i ⋖ y n ∧ RootException d j n x y i := by
  classical
  obtain ⟨B,H⟩ := (D.dichotomy hreg U e V s g v R M).resolve_left N
  refine ⟨B,H,le_of_not_gt fun L => N ⟨{j},by simpa using g.trans_lt B.lt,
    fun _ _ P I => (P.fix _ (I (Finset.mem_singleton_self _)) L).ge⟩,
    D.floor e V s g v R M,?_⟩
  intro m p a
  have w := a.lt_or_gt.resolve_right fun l =>
    B.2 (e.shape.right _ _ l p.le) (e.shape.right _ _ p le_rfl)
  have k := e.shape.right _ _ w s.le
  have L : y m < j := by
    refine lt_of_not_ge fun r => ?_
    have T := (D.dichotomy hreg U e V p r (k.le.trans v) (R.lower r k.le) M).resolve_left N
    exact T.1.2 k B.lt
  exact ⟨D.before e V s g v R M p.le ((e.shape.le _ p.le).trans_lt L),L⟩

theorem GuardLimit.immediate (H : Motion d k j w) (R : Reach j w)
    (W : w ≤ t) (V : k < δ) : w ⋖ k := by
  have M := QuietObstruction.anchored hreg U le_rfl H V W
  have X := D.dichotomy hreg U H.2 V (i:=1) (by decide) H.1.le W R M
  exact (X.resolve_left fun Y => H.1.ne (marked_finite H.2 Y (i:=1) (by decide)
    (FiniteLayer.base j))).1

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.exception
#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.immediate
