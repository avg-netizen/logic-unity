import LogicUnity.CrossRepo.JointPinsClosureFreeMarked

/-!
# A greatest moving input for the first failure of an internal motion ban

Two later inputs exclude any earlier anchored movement. Hence
a cofinal sequence of moving inputs has a quiet supremum and
the downward substitution turns it into an actual last input.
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


variable {P : Ω → Ω → Prop} {u : Ω}

theorem ProperBand.free_quiet (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (V : MotionFree a u) (R : a ≤ u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u) : QuietRoof q u := by
  have v := X.trans B.high
  have h := v.trans_lt U.base.bound
  intro n x y e Y i j g
  have y' := (e.shape.right _ _ j le_rfl).trans_eq Y
  have y := y'.le.trans v
  have k := Y.trans_lt h
  have z := R.trans_eq Y.symm
  rcases lt_or_ge (x i) d with x'|x'
  · exact U.quiet _ _ _ e (M.1.le.trans z) k _ j g x'
  have W := row_system hreg e j M.lo
    ((U.limit.reach hreg U.lt.le).2.lower x' ((e.shape.le _ j.le).trans y))
  obtain ⟨w,m,p⟩ := Z _ y'
  have T := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) m (p.trans_eq Y.symm)
  rcases lt_or_ge (x i) a with l|l
  · exact (B.first.hold hreg e z k j x' l T).1
  exact B.free_marked hreg U K M L N V h.le e k j l y'
    ((e.shape.le _ j.le).trans (y'.le.trans X)) T

theorem ProperBand.cofinal_motion (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages MotionFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (R : a < u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u ∧ AnyMotion (o) d w) :
    MotionFree a u ∧ AnyMotion (o) d u := by
  have V : MotionFree a u := by
    intro s x y D h
    obtain ⟨w,g,l,Q⟩ := Z _ (D.hi.trans_le h)
    obtain ⟨r,j,v,H⟩ := Z _ l
    exact B.reflect_anchor hreg U K M H (v.le.trans X) Q j D
      (D.1.trans g).le (g.trans j)
  have Q := B.free_quiet hreg U K M L N V R.le X
    (fun z k => by obtain ⟨w,g,h,_⟩ := Z z k; exact ⟨_,g,h⟩)
  have A := U.limit.flat (X.trans B.high) U.base.bound Q
  exact ⟨V,A.motion hreg ((U.limit.reach hreg U.lt.le).2.lower
    (M.1.trans R).le (X.trans B.high)) M.lo le_rfl (M.1.trans R) Z⟩

theorem ProperBand.greatest_motion (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages MotionFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b) (v : b ≤ c) :
    ∃ u, b ≤ u ∧ u ≤ c ∧ AnyMotion (o) d u ∧
      ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u := by
  classical
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ x}
  have Y : c ∈ A := fun _ _ h => h
  obtain ⟨u,J,H⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,Y⟩
  have g := J _ N v
  have h := le_of_not_gt (H _ Y)
  refine ⟨_,g,h,?_,J⟩
  by_contra T
  refine T (B.cofinal_motion hreg U K M L N (L.lt.trans_le g) h ?_).2
  intro z k
  have Q : ¬∀ w, AnyMotion (o) d w → w ≤ c → w ≤ z := fun D => H _ D k
  push Not at Q
  obtain ⟨w,W,l,m⟩ := Q
  exact ⟨_,m,(J _ W l).lt_of_ne (fun e => T (e ▸ W)),W⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.cofinal_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.greatest_motion
