import LogicUnity.CrossRepo.JointPinsClosureInnerRigid

/-!
# A second motion at the first cofinal point would reflect to a controlled interior point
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
variable (D : InnerCluster hreg q d a p c t δ b r u w v j l)
include D

theorem InnerCluster.protect {α : Ω} (M : Motion z' s' l y') (R : Reach l s')
    (P : PosCopy k α F f) (B : z' ∈ F) (L : l ∈ F) (I : y' ∈ F) (K : s' ∈ F)
    (g : j < f l) : l ≤ f l := by
  have T : Reach (f l) (f s') := P.keep _ _ _ R (fun _ _ => ⟨L,K⟩)
  exact le_of_not_gt fun h =>
    (D.inner_before hreg g h).no_move T (M.map P B L I K) le_rfl

theorem InnerCluster.test (M : Motion z' s' l y') (R : Reach l s') : RelativeBlock j l s' := by
  classical
  refine ⟨{j,z',l,y',s'},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    have U := M.1.trans M.hi
    exacts [(D.lt.trans U).le,(M.lo.trans (M.1.trans M.hi)).le,(M.1.trans M.hi).le,
      M.hi.le,le_rfl]
  intro F I k a f P Z
  exact D.protect hreg M R P (I (by simp)) (I (by simp)) (I (by simp)) (I (by simp))
    (Z.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) D.lt))

theorem InnerCluster.mark (e : E n x y) (s : i < n) (h : l ≤ x i)
    (V : Reach l (y i)) (M : Motion z' s' l y') (R : Reach l s') (W : s' < y n) :
    Marked (Response n x y E E) (y n) l l := by
  classical
  obtain ⟨k,_,g,m,T,_⟩ := D.unbounded hreg D.lt
  obtain ⟨A,B,J⟩ := D.mark_below hreg e s h V g m T
  let G := {k,z',l,y',s'} ∪ A
  refine ⟨G,?_,?_⟩
  · intro z t
    have U := M.1.trans (M.hi.trans W)
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with (rfl|rfl|rfl|rfl|rfl)|t
    exacts [m.trans U,M.lo.trans U,U,M.hi.trans W,W,B _ t]
  intro F f H I
  have L : l ∈ F := I (by simp [G])
  have Z := J _ _ H (fun _ a => I (by simp [G,a]))
  have P : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  exact D.protect hreg M R P (I (by simp [G])) L (I (by simp [G])) (I (by simp [G]))
    (g.trans (Z.trans_lt (P.mono _ (I (by simp [G])) _ L m)))

theorem InnerCluster.single {α β : Ω} (M : Motion z' s' l y') (N : Motion α k l β)
    (R : Reach l s') (T : Reach l β) (V : s' < k) : False := by
  have D' := D.mark hreg N.2 (i:=1) (by decide) le_rfl T M R V
  exact N.1.ne (marked_finite N.2 D' (i:=1) (by decide) (FiniteLayer.base _))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.protect
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.single
