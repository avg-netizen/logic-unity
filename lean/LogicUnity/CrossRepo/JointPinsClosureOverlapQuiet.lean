import LogicUnity.CrossRepo.JointPinsClosureOverlap

/-!
# Full quiet through the successor and isolation of the overlapping pair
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

theorem Overlap.quiet (e : E n x y) (s : w < y n) (t' : y n ≤ v)
    (h : i < n) (g : d ≤ x i) (k : x i ≤ w) : x i = y i := by
  classical
  let F := insert d (insert u (insert w (insert v (rowSupport n x y))))
  have A : v ∈ F := by simp [F]
  have X : d ∈ F := by simp [F]
  have Z : u ∈ F := by simp [F]
  have W : w ∈ F := by simp [F]
  have R : On F n x y := fun _ j =>
    ⟨by simp [F,mem_rowSupport_left j],by simp [F,mem_rowSupport_right j]⟩
  obtain ⟨_,f,P,_,fv,_,_,_,uw,_,_,_,T,_,_,_⟩ :=
    D.reflect hreg D.stuck.limit.1 (F:=F) (by
      intro z m
      simp only [F,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|rfl|m
      exacts [D.high.1.le,D.lt.le,(D.room hreg).le,le_rfl,
        le_of_not_gt fun h => (lt_irrefl z (rowSupport_lt_of_roof_lt e (t'.trans_lt h) _ m))])
  have L := P.keep _ _ _ e R
  have U := P.mono _ W _ (R _ le_rfl).2 s
  have V : f (y n) ≤ d := t'.eq_or_lt.elim (fun z => ((congrArg f z).trans fv).le)
    fun z => ((P.mono _ (R _ le_rfl).2 _ A z).trans_eq fv).le
  have Y := V.trans_lt (D.stuck.lt.trans D.stuck.base.bound)
  have B := (R _ h.le).1
  have H : f d ≤ f (x i) := g.eq_or_lt.elim (fun E => (congrArg f E).le)
    fun t => (P.mono _ X _ B t).le
  have K : f (x i) ≤ f w := k.eq_or_lt.elim (fun E => (congrArg f E).le)
    fun t => (P.mono _ B _ W t).le
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right ?_
  intro f'
  have M := P.mono _ B _ (R _ h.le).2 f'
  rcases lt_or_ge (f (x i)) (f u) with m|m
  · exact M.ne (T.quiet _ _ _ L U Y _ h H m)
  rcases m.eq_or_lt with z|z
  · exact (T.restart.over L Y h (z.trans_lt M)
      ((L.shape.right _ _ h le_rfl).trans_le (V.trans D.stuck.lt.le)).le U).ne z
  exact M.ne (T.restart.quiet _ _ _ (descend hreg L (JointPinsCoreHardWalls.reach_refl _)
    h (L.shape.right _ _ h le_rfl) M).2 U Y 1 (by decide) z K)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.quiet
