import LogicUnity.CrossRepo.JointPinsClosureInfiniteBand

/-!
# Proper bands whose last descent comes from a finite position

This formulation allows any finite number of extra successors
after the first descent. At a least stuck limit the last input is
either the start itself or the second point after it.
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


open JointPinsClosureStuckLimit (QuietObstruction BelowStuckLimitDichotomy)
variable {r u' δ : Ω} {i : ℕ}

structure FiniteEndBand (q d a p c t δ b r : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  first : Motion (o) p d a
  layer : FiniteLayer a b
  step : b ⋖ r
  below : r < c
  motion : Motion (o) r d b
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b

theorem ProperBand.finite_below (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (A : FiniteLayer a r) : r < c :=
  lt_of_not_ge fun g => B.infinite hreg U (A.lower (B.step.le.trans B.low) g)

theorem ProperBand.finite_end (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : BelowStuckLimitDichotomy hreg q d t δ)
    (M : Motion (o) p d a) :
    ∃ b r, FiniteEndBand hreg q d a p c t δ b r ∧ (b = a ∨ p ⋖ b) := by
  classical
  by_cases N : ∃ b, a < b ∧ b ≤ c ∧ AnyMotion (o) d b
  · obtain ⟨b,g,l,r,V⟩ := N
    obtain ⟨w,s'⟩ := B.last_motion hreg U K M V g l
    have A := ((FiniteLayer.base a).next B.step).next w
    refine ⟨b,r,⟨B,U,M,A,s',B.finite_below hreg U (A.next s'),V,?_⟩,.inr w⟩
    rintro u ⟨_,T⟩ h
    exact le_of_not_gt fun k => (B.last_motion hreg U K M T (g.trans k) h).1.2 w.lt k
  refine ⟨a,p,⟨B,U,M,.base a,B.step,B.finite_below hreg U
    ((FiniteLayer.base _).next B.step),M,?_⟩,.inl rfl⟩
  exact fun _ H L => le_of_not_gt fun z => N ⟨_,z,L,H⟩

theorem FiniteEndBand.layer_top (D : FiniteEndBand hreg q d a p c t δ b r) :
    FiniteLayer a r := D.layer.next D.step

theorem FiniteEndBand.mark (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ y i) (l : y i ≤ c) :
    Marked (Response n x y E E) (y n) d d := by
  have U := D.stuck
  have X := U.limit.floor e v j g (l.trans D.band.high)
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X
      ((e.shape.le _ j.le).trans (l.trans D.band.high)))
  exact (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
    fun ⟨w,N⟩ => D.step.lt.not_ge ((w.le_of_lt k).trans (D.last _ ⟨_,N⟩ l))

theorem FiniteEndBand.touch (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ r) (h : y i ≤ c) :
    x i = y i ∧ FixThrough d n x y := by
  have M := D.mark hreg e k v j (g.trans (e.shape.le _ j.le)) h
  rcases lt_or_ge (x i) a with z|z
  · exact D.band.first.hold hreg e ((D.layer_top hreg).le.trans_lt k).le
      v j g z M
  exact D.band.finite_touch hreg D.stuck e v j z (l.trans D.below.le)
    ((D.layer_top hreg).lower z l) M

theorem FiniteEndBand.floor (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : a ≤ y i) (l : y i ≤ c) : a ≤ x i := by
  have X := D.stuck.limit.floor e v j (D.first.1.le.trans g) (l.trans D.band.high)
  exact le_of_not_gt fun h => h.not_ge (g.trans_eq
    (D.touch hreg e v k j X (h.le.trans (D.layer_top hreg).le) l).1.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.finite_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.touch
