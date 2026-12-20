import LogicUnity.CrossRepo.JointPinsClosureRootGuardKeep

/-!
# Restoring the interval on all marked rows carrying a pin inside it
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
variable (U : QuietObstruction q d t δ) (D : RootGuard (botElem hreg) d j k l)
include U D

theorem RootGuard.fix_with (B : l ≤ t)
    (e : E n x y) (h : k < y n) (L : ∀ z < y n, z ≤ l)
    (V : y n < δ) (s : i < n) (g : j ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j j)
    (Z : ∀ m ≤ n, x m ≤ k → x m = y m)
    (A : RootPin d k n x) (T : RootFixBelow d j k (y n)) : FixThrough k n x y := by
  classical
  obtain ⟨r,p,a,b⟩ := A
  obtain ⟨C',N,M'⟩ := Y
  have W := lt_of_not_ge fun p => h.not_ge ((Z _ le_rfl p).symm.le.trans p)
  intro F low
  let G := {o,d,j,k,y r} ∪ (C' ∪ F)
  have J : j ∈ G := by simp [G]
  have K : k ∈ G := by simp [G]
  have A : d ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have b' := D.low.trans_lt (D.finite.le.trans_lt h)
  have Y' : y r ∈ G := by simp [G]
  have X (z) (m : z ∈ G) : z < y n := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [(botElem_le hreg _).trans_lt b',b',D.finite.le.trans_lt h,h,
      e.shape.right _ _ p le_rfl,N _ m,low _ m]
  obtain ⟨f,P,Q,_⟩ := U.local_respond e V s (D.low.trans g)
    ((L _ (e.shape.right _ _ s le_rfl)).trans B) M G X
  have Y := M' _ _ P (fun _ m => by simp [G,m])
  have R := D.raise P.mono J K Y
  have H : f d ≤ k := by
    have m' := (P.pin _ p.le Y').le.trans b
    exact (a.trans (e.shape.le _ p.le)).eq_or_lt.elim
      (fun r => (congrArg f r).le.trans m') (fun r => (P.mono _ A _ Y' r).le.trans m')
  refine ⟨restoreThrough k f,⟨fun _ m _ p => restore_order P.mono K R _ (I m) _ (I p),
    ?_,?_,?_,?_⟩,fun _ _ v => if_pos v⟩
  · intro z m p
    by_cases X : z ≤ k
    · exact if_pos X
    exact (show restoreThrough k f z = f z from if_neg X).trans (P.fix _ (I m) p)
  · intro z a p
    by_cases X : y z ≤ k
    · have c := Z _ a ((e.shape.le _ a).trans X)
      exact (show restoreThrough k f (y z) = y z from if_pos X).trans c.symm
    exact (show restoreThrough k f (y z) = f (y z) from if_neg X).trans (P.pin _ a (I p))
  · intro z m
    rcases le_or_gt z k with X|X
    · exact (show restoreThrough k f z = z from if_pos X).trans_lt (X.trans_lt W)
    exact (show restoreThrough k f z = f z from if_neg X.not_ge).trans_lt (P.bound _ (I m))
  intro m x' y' E a
  have q' := I (a _ le_rfl).2
  have b'' := (P.bound _ q').trans_le (e.shape.le _ le_rfl)
  exact D.keep hreg U B E (fun _ r => ⟨I (a _ r).1,I (a _ r).2⟩) Q
    (by simp [G]) A J K Y H (L _ (X _ q')) (L _ b'') (X _ q') T

theorem RootGuard.fix_below (B : l ≤ t) (c : Ω) (L : ∀ z < c, z ≤ l) :
    RootFixBelow d j k c := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro n x y i e h v s g M A
    have V := L _ v
    obtain ⟨Y,Z⟩ := D.row e h V s g M
    have R (z) (p : z < y n) := p.le.trans V
    exact D.fix_with hreg U B e h R ((V.trans B).trans_lt U.base.bound) s g M Y Z A
      (ih _ v R)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.fix_with
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.fix_below
