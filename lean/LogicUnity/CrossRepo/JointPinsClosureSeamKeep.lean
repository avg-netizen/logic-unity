import LogicUnity.CrossRepo.JointPinsClosureSeamRow
import LogicUnity.CrossRepo.JointPinsClosureEdgeFlat

/-!
# Restoring every row at a noncofinal child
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
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild

/-- The packet only needs the exceptional origin for each supported row.
The parent condition places every such origin, except the impossible
cofinal self, in the part already fixed by the response. -/
theorem parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t δ l)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (P : PosCopy a p F f) (fix : ∀ z ∈ F, z ≤ p → f z = z)
    (B : b ∈ F) (A : a ∈ F) (dF : d ∈ F)
    (pb : p ≤ b) (L : b < a) (Z : b ≤ f b)
    (I : ∀ z ∈ F, z < a → z ≤ b)
    (e : E n x y) (m : On F n x y) (yl : y n ≤ l)
    (Cat : ∀ c, LeastUnmarkedAncestor d a (n,x,y) c → c ∈ F) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have T := G.bound
  have V := (yl.trans T).trans_lt U.base.bound
  have da := D.low.trans_lt G.parent.lt
  rcases lt_or_ge (y n) a with h|h
  · have Y (w) (v : w ≤ n) : y w < a := v.eq_or_lt.elim
      (fun z => (congrArg y z).trans_lt h) (fun z => (e.shape.right _ _ z le_rfl).trans h)
    exact e.congr
      (fun _ v => (show restoreThrough b f _ = _ from if_pos
        (I _ (m _ v).1 ((e.shape.le _ v).trans_lt (Y _ v)))).symm)
      (fun _ v => (show restoreThrough b f _ = _ from if_pos (I _ (m _ v).2 (Y _ v))).symm)
  by_cases J : ∃ i < n, a ≤ y i
  · obtain ⟨i,s,g⟩ := J
    have Y := (e.shape.right _ _ s le_rfl).le.trans yl
    have R := (show Reach a l from G.top.1).lower g Y
    have W := L.trans_le g
    have Dn := (m n le_rfl).2
    have Di := (m i s.le).2
    by_cases M : AnyMotion (o) d a
    · by_cases Md : Marked (Response n x y E E) (y n) d d
      · have SB : SourceRowsBefore (o) d a t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
        rcases split_with_least_ancestor_from_rows hreg U M G.row SB e V s R (Y.trans T) Md with
          ⟨Marks,Eq⟩|⟨c,H,Cof,_,Pin,X,Least⟩
        · exact marked_parent_restore hreg U D G Rows M e m P B L Z yl s R Md Marks Eq
        have Pc := H.resolve_left (fun r => G.parent.no_cofinal (r ▸ Cof))
        have cF := Cat c Least
        have Cp := origin_before_parent G.parent Pc
        have E := fix c cF Cp
        have A' := Pin.map P cF Di Dn
        have Cy := P.mono _ cF _ Di X.motion.1
        rw [E] at A' Cy
        have Mc := Pc.above hreg M
        have Rc := Rows _ Pc.lt (no_step_of_reach Pc.reach Pc.lt) Mc
        have H' := source_row_forces_pin_step hreg U A' Mc.choose_spec.1.le Cy
          ((P.bound _ Dn).le.trans (G.longer.le.trans T)) Rc
        exact X.restore s e m P.mono B Z (Cp.trans pb) W H' A'
      have X := QuietObstruction.exceptional hreg U e V s (da.le.trans g) (Y.trans T) Md
      have Pin := QuietObstruction.direct hreg U X.motion (yl.trans T)
      have A' := Pin.map P dF Di Dn
      have Dy := P.mono _ dF _ Di X.motion.1
      rw [fix _ dF D.low] at A' Dy
      have H' := U.immediate hreg (A'.motion ((botElem_le hreg _).trans_lt U.limit.1) Dy)
      exact X.restore s e m P.mono B Z (D.low.trans pb) W H' A'
    have Ctl := (G.row.ordinary hreg M da).control hreg U da M G.top.1 T
    exact Ctl.lower_high hreg e m P B L Z yl (g.trans_lt (e.shape.right _ _ s le_rfl)) s g
  push Not at J
  exact lower_flat e m P B A pb L Z G.flat G.parent.reach
    ((show Reach a l from G.top.1).lower h yl) h (P.bound _ (m _ le_rfl).2) I J

#print axioms parent_restore

end LogicUnity.CrossRepo.JointPinsClosure
