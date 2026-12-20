import LogicUnity.CrossRepo.JointPinsClosureRootCover

/-!
# Fixation of all earlier outputs, including those crossing the tested endpoint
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

theorem EarlierRoots.reply (Z : FreeStart u j) (V : j ≤ v) (e : E n x y)
    (B : y n < δ) (h : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (W : w < y n) (s : i < n) (Y : y i ≤ v) (g : u ≤ x i) (p' : x i < j)
    (T : ∃ r, r < y n ∧ InputGuard d a u r (x i))
    (M : Marked (Response n x y E E) (y n) d d) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧ u ≤ f u :=
  D.control_test hreg e W B Y T (A.stop hreg D Z V g p' h N) s g M low

theorem EarlierRoots.fixed (Z : FreeStart u j) (V : j ≤ v) (e : E n x y)
    (B : y n < δ) (h : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (W : w < y n) (s : i < n) (Y : y i ≤ v) (g : u ≤ x i) (p' : x i < j)
    (T : ∃ r, r < y n ∧ InputGuard d a u r (x i))
    (M : Marked (Response n x y E E) (y n) d d) : x i = y i := by
  classical
  obtain ⟨l,L,C'⟩ := A.cover hreg D Z V g p'
  rcases le_or_gt (y i) l with t|t
  · exact C'.2.2 e s le_rfl t (L.trans_le h)
  obtain ⟨X,U,K⟩ := C'.2.1
  let G := {l,y i} ∪ X
  have I : y i ∈ G := by simp [G]
  have J : l ∈ G := by simp [G]
  obtain ⟨f,P,Q,m,b⟩ := A.reply hreg D Z V e B h N W s Y g p' T M (F:=G) (by
    intro z r
    simp only [G,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at r
    rcases r with (rfl|rfl)|r
    exacts [L.trans_le h,e.shape.right _ _ s le_rfl,(U _ r).trans_lt (L.trans_le h)])
  have R := K _ (fun _ a => by simp [G,a]) _ _ Q m b
  exact (C'.1.not_gt (R.trans_lt ((P.mono _ J _ I t).trans_eq (P.pin _ s.le I)))).elim

theorem EarlierRoots.bound (Z : FreeStart u j) (V : j ≤ v)
    (g : u ≤ k) (h : k < j) : ∃ y, k ≤ y ∧ y < j ∧ BlockThrough d u y j := by
  obtain ⟨_,L,C'⟩ := A.cover hreg D Z V g h
  have T : BlockThrough d u _ _ := C'.2.1
  exact ⟨_,C'.1,L,T.enlarge L.le⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.reply
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.bound
