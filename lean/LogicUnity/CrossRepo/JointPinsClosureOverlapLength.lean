import LogicUnity.CrossRepo.JointPinsClosureOverlapMark

/-!
# An overlapping pair related by reach has length at most omega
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

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem Overlap.lift (R : Reach u v) (L : LayerEnd u b) (k : b ≤ v) :
    LiftableRoof u b := by
  refine ⟨L.lt,?_,fun _ g l => ((L.all _ l).resolve_left g.not_gt).no_reach g l⟩
  intro n x y e Y i j g
  obtain ⟨z,s,h⟩ := L.limit hreg L.lt
  have A := ((le_of_not_gt ((D.step hreg).2 s)).trans_lt h).trans_eq Y.symm
  have V := Y.le.trans k
  have v' := V.trans (D.before_top hreg).le
  have K := v'.trans_lt D.stuck.base.bound
  have t' (s) (m : s < n) := (e.shape.right _ _ m le_rfl).trans_eq Y
  have H (s) (m : s < n) := (t' _ m).le.trans k
  have X := D.floor hreg e j g A V
  have W := row_system hreg e j D.first.lo ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    (D.low.1.le.trans X) ((e.shape.le _ j.le).trans ((H _ j).trans (D.before_top hreg).le)))
  obtain ⟨z,s,h⟩ := L.limit hreg (t' _ j)
  have M := W.interior hreg (D.stuck.limit.rigid hreg D.stuck.lt D.stuck.base.bound)
    s (h.trans_eq Y.symm)
  intro z f
  rcases f.eq_or_lt with rfl|f
  · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
    intro m
    have G := (L.all _ (m.trans_eq Y)).resolve_left
      (X.trans (e.shape.left _ _ j le_rfl).le).not_gt
    exact m.ne (marked_finite e (D.mark hreg R e j X (H _ j) M) le_rfl G)
  rcases lt_or_ge (y z) d with l|l
  · have i' : z < i := by
      by_contra! h
      have G := D.low.1.le.trans g
      rcases h.eq_or_lt with rfl|h
      exacts [l.not_ge G,l.not_ge (G.trans (e.shape.right _ _ h f.le).le)]
    exact D.stuck.limit.prior e K j (D.low.1.le.trans g)
      ((H _ j).trans (D.before_top hreg).le) i' l
  have T := D.stuck.limit.floor e K f l ((H _ f).trans (D.before_top hreg).le)
  rcases le_or_gt (x z) w with b'|b'
  · exact D.quiet hreg e A V f T b'
  have Z := D.low.hi.trans b'
  exact marked_finite e (D.mark hreg R e f Z.le (H _ f) M) f.le
    ((L.all _ ((e.shape.le _ f.le).trans_lt (t' _ f))).resolve_left Z.not_gt)

theorem Overlap.length (R : Reach u v) : FiniteLayer u v ∨ LayerEnd u v := by
  refine or_iff_not_imp_left.mpr ?_
  intro V
  obtain ⟨b,k,L⟩ := layer_end (show ¬NearLayer u v from
    fun H => V (H.resolve_left D.lt.not_gt))
  have H := ((D.lift hreg R L k).terminal R k).pull_motion hreg k D.high
    (D.low.1.trans L.lt)
  exact (k.eq_or_lt.resolve_right (fun m => D.empty hreg L.lt m H)) ▸ L

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.length
