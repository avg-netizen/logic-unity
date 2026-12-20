import LogicUnity.CrossRepo.JointPinsClosureReflectAnchor

/-!
# Anchored and marked movements below a roof

The least output of a marked movement below a given input
bound must itself admit a motion fixing the new start.
Only the input is bounded here. The original roof may be higher.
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

theorem ProperBand.first_motion (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (V : BeforeMarked d a (x i) t u)
    (e : E n x y) (v : y n < δ) (j : i < n)
    (g : a ≤ x i) (l : x i < y i) (k : y i < u) (h : x i ≤ c)
    (W : Marked (Response n x y E E) (y n) d d) :
    Motion a (y n) (x i) (y i) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have z : b ≤ x i := le_of_not_gt fun s =>
    l.ne (B.finite_touch hreg U e v j g h ((L.all _ s).resolve_left g.not_gt) W).1
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨_,D⟩ := N
  have y' := z.trans_lt l
  have r' := le_of_not_gt (w.2 y')
  have t' := r'.trans_lt (e.shape.right _ _ j le_rfl)
  have T := B.first_fixed hreg U K M (D.trim w) L.lt V e v
    (.inr ⟨r',l.trans k⟩) t' j z h le_rfl W
  have Y := T.pin_level e j B.level h
  exact (B.post_promote hreg U K M (D.trim w) L.lt e v t' j g y'.le Y T).relative_motion
    e j (L.lt.trans_le z) l

theorem ProperBand.free_marked (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (V : MotionFree a u) (R : u ≤ δ)
    (e : E n x y) (v : y n < δ) (j : i < n)
    (g : a ≤ x i) (k : y i < u) (h : x i ≤ c)
    (W : Marked (Response n x y E E) (y n) d d) :
    x i = y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro l
  let A := {w | a ≤ w ∧ w ≤ c ∧ ∃ n x y i, E n x y ∧ y n < δ ∧ i < n ∧
    x i = w ∧ x i < y i ∧ y i < u ∧ Marked (Response n x y E E) (y n) d d}
  have X : x i ∈ A := ⟨g,h,_,_,_,_,e,v,j,rfl,l,k,W⟩
  obtain ⟨w,⟨G,H,n',x',y',i',E',v',j',rfl,l',k',W'⟩,J⟩ :=
    (@wellFounded_lt Ω _ _).has_min A ⟨_,X⟩
  have Z : BeforeMarked d a (x' i') t u := by
    rintro w s y ⟨_,_,_,_,T,Y,h,rfl,g,_,U⟩
    exact J _ ⟨s,y.le.trans H,_,_,_,_,T,Y.trans_le R,h,rfl,g,
      (T.shape.right _ _ h le_rfl).trans Y,U⟩ y
  have D := B.first_motion hreg U K M L N Z E' v' j' G l' k' H W'
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder (y' i')
  exact V _ _ _ (D.trim s) (le_of_not_gt (s.2 k'))

theorem ProperBand.free_before (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (V : MotionFree a u) (R : u ≤ δ) (X : u ≤ c) :
    BeforeMarked d a u t u := by
  rintro z g _ ⟨_,_,_,_,e,v,j,rfl,l,h,W⟩
  have y := (e.shape.right _ _ j le_rfl).trans v
  exact l.ne (B.free_marked hreg U K M L N V R e (v.trans_le R) j g y
    (l.le.trans (y.le.trans X)) W)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.free_marked
