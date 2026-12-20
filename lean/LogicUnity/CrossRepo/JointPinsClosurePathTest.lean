import LogicUnity.CrossRepo.JointPinsClosurePathStep
import LogicUnity.CrossRepo.JointPinsClosureShortAmbient

/-!
# A support at the next rigid start separates all high pairs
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (D : PathBlock (botElem hreg) d a t)
include D

/-- f need only preserve a lower bound at d. If f w stays on the
path to t, the first nonmoving start cannot be lowered past it. -/
theorem PathBlock.next_test (G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w) (nz : o < d) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ w) ∧
      ∀ ⦃F r b f⦄, A ⊆ F → PosCopy r b F f → f (o) = (o) → d ≤ f d →
        Reach (f w) w → w ≤ f w := by
  classical
  have h := D.last.lower.trans_lt G
  have B := D.last.no_later hreg R G le_rfl (reach_le R)
  obtain ⟨A,L,U⟩ := nonmoving_test hreg nz h B
  let C' := insert d (insert w A)
  refine ⟨C',?_,?_⟩
  · intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact h.le
    exact (Finset.mem_insert.mp m).elim Eq.le (L _)
  intro F r b f H P O X Y
  have g := X.trans_lt (P.mono _ (H (by simp [C'])) _ (H (by simp [C'])) h)
  exact le_of_not_gt fun k => U _ (fun _ m => H (by simp [C',m])) _ _ _ P O
    (D.last.inside hreg (reach_trans Y R) g (le_of_not_gt fun l => Z _ l k Y))

theorem PathBlock.high_split (G : a < w) (R : Reach w t)
    (Z : ∀ z, a < z → z < w → ¬Reach z w) (nz : o < d)
    (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (l : x i < y i) (m : y i ≤ t) (X : d ≤ x i) :
    y i < w ∨ w < x i := by
  classical
  refine or_iff_not_imp_left.mpr ?_
  intro N
  have W := le_of_not_gt N
  obtain ⟨A,L,P⟩ := D.next_test hreg G R Z nz
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,J⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨Y,T',E⟩ := K.successor_motion hreg T e h v s g l m J
  obtain ⟨B,V,M⟩ := (D.root.mark hreg nz T'.2 (i:=1) (by decide) X
    (D.start.lower (X.trans l.le) m)).resolve_right fun Q => Q.1.2 Y J.lt
  let F := {o,w,t,y i} ∪ (A ∪ B)
  obtain ⟨f,H,ft⟩ := E F (by
    intro z p
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with (rfl|rfl|rfl|rfl)|p|p
    exacts [(botElem_le hreg _).trans_lt J.lt,(reach_le R).trans_lt J.lt,
      J.lt,m.trans_lt J.lt,((L _ p).trans (reach_le R)).trans_lt J.lt,V _ p])
  have B' : y i ∈ F := by simp [F]
  have L' : w ∈ F := by simp [F]
  have fY : f (y i) = x i := H.pin 1 (by decide) B'
  have U : PosCopy b q F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have O := response_bot hreg T'.2 H (show o ∈ F by simp [F])
  have Z' := M _ _ H (fun _ p => by simp [F,p])
  have A' := P (fun _ p => by simp [F,p]) U O Z'
  have E' : Reach (f w) (f t) := H.keep _ _ _ R (fun _ _ => ⟨L',by simp [F]⟩)
  rw [ft] at E'
  have c := le_of_not_gt fun k => k.not_ge (A' (E'.lower k.le (reach_le R)))
  rcases W.eq_or_lt with z|z
  · exact (l.not_ge (z.ge.trans (c.trans_eq ((congrArg f z).trans fY)))).elim
  exact c.trans_lt ((H.mono _ L' _ B' z).trans_eq fY)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.next_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.high_split
