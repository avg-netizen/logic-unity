import LogicUnity.CrossRepo.JointPinsClosureRootCross

/-!
# Lifting an outside start from cofinal endpoint tests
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
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
variable (A : EarlierRoots hreg q d a p c t δ b r u w v j)
include D A

theorem EarlierRoots.lift (Z : FreeStart u j) (V : j ≤ v)
    (g : u < j) (N : ¬Step j) : LiftableRoof u j := by
  classical
  have L (z) (p : z < j) : ∃ x, z < x ∧ x < j := by
    by_contra! Q
    exact N ⟨_,p,fun _ t b => b.not_ge (Q _ t)⟩
  obtain ⟨_,p,t'⟩ := L _ g
  have z' := (le_of_not_gt (D.step.2 p)).trans_lt t'
  refine ⟨g,?_,Z⟩
  intro n x y e Y i s h
  have v' := Y.le.trans V
  have b := v'.trans_lt (D.bound hreg)
  have J (i) (s : i < n) := e.shape.right _ _ s le_rfl
  have H (i) (s : i < n) := (J _ s).le.trans (v'.trans (D.upper hreg))
  have P (i) (s : i < n) (m : d ≤ y i) := D.stuck.limit.floor e b s m (H _ s)
  have W := D.motion.1.le.trans h
  have R := row_system hreg e s D.first.lo ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    (P _ s W) ((e.shape.le _ s.le).trans (H _ s)))
  have M := (R.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
    D.stuck.base.bound)).resolve_right (fun Q => N ⟨_,Y ▸ Q.1⟩)
  have low (m) (r : m < n) (w : d ≤ y m) (q : x m < u) : x m = y m := by
    obtain ⟨_,K,_,h',B,_⟩ := D.shields _ q
    exact (B.hold e ((h'.trans g).trans_eq Y.symm) b r (P _ r w) K M).1
  have X := le_of_not_gt fun m => m.not_ge (h.trans_eq (low _ s W m).symm)
  have U := z'.trans_eq Y.symm
  have I (m) (r : m < n) := (e.shape.le _ r.le).trans_lt (J _ r)
  have T (m) (r : m < n) :=
    D.guarded_before hreg U v' (fun z h _ => Y.symm ▸ L z (h.trans_eq Y)) (I _ r)
  intro m r
  rcases r.eq_or_lt with rfl|r
  · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
    intro q'
    obtain ⟨l,F,B,⟨K,Q⟩,_⟩ := A.cover hreg D Z V
      (X.trans (e.shape.left _ _ s le_rfl).le) (q'.trans_eq Y)
    obtain ⟨f,H',R',fd,fu⟩ := A.reply hreg D Z V e b Y.ge (.inr N) U s
      ((J _ s).le.trans v') X ((I _ s).trans_eq Y) (T _ s) M (F:=insert l K) (by
      intro z p
      rcases Finset.mem_insert.mp p with rfl|p
      exacts [F.trans_eq Y.symm,(Q.1 _ p).trans_lt (F.trans_eq Y.symm)])
    exact (B.trans (Q.2 _ (Finset.subset_insert _ _) _ _ R' fd fu)).not_gt
      (H'.bound _ (Finset.mem_insert_self _ _))
  rcases lt_or_ge (y m) d with h'|h'
  · have s' : m < i := by
      by_contra! m'
      rcases m'.eq_or_lt with rfl|m'
      exacts [h'.not_ge W,h'.not_ge (W.trans (e.shape.right _ _ m' r.le).le)]
    exact D.stuck.limit.prior e b s W (H _ s) s' h'
  rcases lt_or_ge (x m) u with p|p
  · exact low _ r h' p
  exact A.fixed hreg D Z V e b Y.ge (.inr N) U r ((J _ r).le.trans v')
    p ((I _ r).trans_eq Y) (T _ r) M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.lift
