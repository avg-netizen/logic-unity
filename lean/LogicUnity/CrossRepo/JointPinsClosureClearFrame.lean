import LogicUnity.CrossRepo.JointPinsClosureClearTail
import LogicUnity.CrossRepo.JointPinsClosureTwinThreshold

/-!
# Closure of all earlier input families below a guarded cut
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

theorem input_limit_top (N : ¬LastAt b c) : ∃ j ≤ c, InputLimit b j ∧
      ∀ w k, b < w → w < c → DirectPin b w k → w < j := by
  classical
  let S' := {x | ∀ w k, b < w → w < c → DirectPin b w k → w < x}
  have C₁ : c ∈ S' := fun _ _ _ h _ => h
  obtain ⟨j,H,M⟩ := (@wellFounded_lt Ω _ _).has_min S' ⟨c,C₁⟩
  have B := le_of_not_gt (M c C₁)
  unfold LastAt at N
  push Not at N
  obtain ⟨w,k,g,v,Y,F⟩ := N
  refine ⟨_,B,⟨g.trans (H _ _ g v Y),?_⟩,H⟩
  intro x a
  have L : ¬∀ u l, b < u → u < c → DirectPin b u l → u < x := fun r => M x r a
  push Not at L
  obtain ⟨u,l,h,r,T,X⟩ := L
  obtain ⟨q,p,A,K,Z,U⟩ := F _ _ h r T
  exact ⟨q,p,X.trans_lt U,H _ _ A K Z,A,Z⟩

theorem EarlierSourceTests.quiet (U : QuietObstruction q d t δ)
    (D : EarlierSourceTests (o) d c t δ) (B : c ≤ t)
    (T : InputLimit b j) (M : AnyMotion (o) d b) (K : j < c) : QuietRoof q j := by
  have B := K.le.trans B
  by_cases Q : ReachCofinal j j
  · intro n x y e V i s g
    refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
    obtain ⟨a,r,k,R⟩ := Q _ (max_lt T.lt ((e.shape.right _ _ s le_rfl).trans_eq V))
    have P := T.predecessor hreg M ((le_max_left _ _).trans r.le) k R
    have X := U.quiet_at hreg P.choose_spec (k.le.trans B)
    have Y := descend hreg e (show Reach a (y n) from V.symm ▸ R) s
      ((le_max_right _ _).trans_lt r) h
    exact h.ne (X _ _ _ Y.2 rfl 1 (by decide) g)
  obtain ⟨a,r,A⟩ := reach_parent_of_gap hreg T.reach T.lt Q
  have P := T.predecessor hreg M r A.lt A.reach
  obtain ⟨_,Y⟩ := D _ K T.no_step _ (.inr P) A
  exact Y.flat.quiet hreg A.reach (U.quiet_at hreg P.choose_spec (A.lt.le.trans B))

structure ClearFrame (z d j t δ : Ω) : Prop where
  clear : ClearLimits z d j
  earlier : EarlierSourceTests z d j t δ
  bound : j ≤ t

variable (U : QuietObstruction q d t δ) (D : ClearFrame (botElem hreg) d j t δ)
include hreg U D

theorem ClearFrame.limits : GoodLimits (o) d j t δ :=
  D.clear.limits hreg U (D.earlier.plain hreg) D.bound

theorem ClearFrame.close (M : AnyMotion (o) d b) (T : InputLimit b v) (K : v < j) :
    PinnedFrom d b v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder v
  have L := U.limit.flat (K.le.trans D.bound) U.base.bound
    (D.earlier.quiet hreg U D.bound T M K)
  have g := M.choose_spec.1
  exact ⟨g,T.lt,_,T.pin (fun _ _ _ e X Y _ i a => L _ _ _ e X Y _ i (g.le.trans a)) W⟩

theorem ClearFrame.last (M : AnyMotion (o) d b) (B : c ≤ j) (N : ¬InputLimit b c) :
    LastAt b c := by
  by_contra Z
  obtain ⟨u,h,T,Y⟩ := input_limit_top Z
  have k := h.lt_of_ne fun e => N (e ▸ T)
  have V := D.close hreg U M T (k.trans_le B)
  exact lt_irrefl _ (Y _ _ T.lt k V.pin.choose_spec)

theorem ClearFrame.last_succ (M : AnyMotion (o) d b) (K : v ⋖ c) (B : c ≤ j) :
    LastAt b c := D.last hreg U M B fun T => T.no_step ⟨_,K⟩

theorem ClearFrame.last_plain (M : AnyMotion (o) d b) (B : c < j) (N : ¬IncomingPin d c) :
    LastAt b c := D.last hreg U M B.le fun T => N ⟨_,D.close hreg U M T B⟩

theorem ClearFrame.twin (M : AnyMotion (o) d b) (T : InputLimit b v)
    (K : v < j) (W : v ⋖ k) :
    ∃ l, IsGreatest {w | Reach v w} l ∧ TwinGuard (o) d b v k l t δ := by
  have P := D.close hreg U M T K
  have A := P.active hreg M
  have X : ¬ReachCofinal v v := fun Q => D.clear _ K A Q ⟨_,P⟩
  obtain ⟨a,g,V⟩ := reach_parent_of_gap hreg T.reach T.lt X
  have Y := T.predecessor hreg M g V.lt V.reach
  obtain ⟨l,S'⟩ := D.earlier _ K T.no_step _ (.inr Y) V
  have H := D.limits hreg U _ (T.lt.trans K) M P.cofinal
  exact ⟨l,S'.top,S'.row.twin hreg U M P W (le_of_not_gt (W.2 S'.longer))
    S'.top.1 S'.bound H (D.clear.lower K.le) X⟩

#print axioms input_limit_top
#print axioms EarlierSourceTests.quiet
#print axioms ClearFrame.close
#print axioms ClearFrame.last
#print axioms ClearFrame.twin

end LogicUnity.CrossRepo.JointPinsClosure
