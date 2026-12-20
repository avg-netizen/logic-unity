import LogicUnity.CrossRepo.JointPinsClosureFloorImmediate

/-!
# Finite floor rigidity

A lower bound on motion outputs for inputs in a finite layer implies
that *every* motion with output in that layer has an immediate roof.
The proof descends through the exact images of uncompressed rows.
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


variable {i : ℕ}

include hreg in
theorem FiniteFloor.immediate (D : FiniteFloor (o) q)
    (U : FiniteLayer q b) (M : Motion (o) c b t) : t ⋖ c := by
  induction b using WellFoundedLT.induction generalizing c t with
  | ind b ih =>
    rcases U.compress_or_exact (i:=1) M.2 (by decide) M.1 with V|⟨z,v,h,k,L,K,T⟩
    · exact D.compress_immediate hreg (i:=1) U M.2 (by decide) (U.le.trans_lt M.1) V
    have N := T.motion hreg M.2 (K.trans_le h) (k.trans M.hi)
    exact ((ih v K (U.lower L K.le) N).2 k M.hi).elim

include hreg in
theorem FiniteFloor.moving (D : FiniteFloor (o) q)
    (U : FiniteLayer q (x i)) (e : E n x y) (j : i < n) (k : x i < y i) :
    y i ⋖ y n ∧ Motion (o) (y n) q (y i) ∧
      Compresses (Response n x y E E) (y n) q (y i) ∧
      ∀ s < i, x s < q := by
  have h := e.shape.right _ _ j le_rfl
  have l := U.le.trans_lt k
  have V := (U.compress_or_exact e j.le k).resolve_right (by
    rintro ⟨z,v,g,r,L,K,T⟩
    have N := T.motion hreg e (K.trans_le g) (r.trans h)
    exact (D.immediate hreg (U.lower L K.le) N).2 r h)
  have w := D.compress_immediate hreg U e j l V
  refine ⟨w,U.motion_of_compress hreg e j l w V,V,?_⟩
  intro s r
  have t := e.shape.right _ _ r j.le
  obtain ⟨B,f,H,Y,L⟩ := V {y s} (by simpa using t.trans h)
  have m := Finset.mem_singleton_self (y s)
  exact (H.pin _ (r.le.trans j.le) (Y m)).symm.trans_lt (L _ m t)

include hreg in
theorem FiniteFloor.terminal (D : FiniteFloor (o) q)
    (U : FiniteLayer q (x n)) (e : E n x y) (k : x n < y n) :
    Compresses (Response n x y E E) (y n) q (y n) ∨
    ∃ z v, x n ≤ z ∧ z ⋖ y n ∧ q ≤ v ∧ v < x n ∧ ExactImage n x y v z := by
  rcases U.compress_or_exact e le_rfl k with V|⟨z,v,h,l,L,K,T⟩
  · exact .inl V
  exact .inr ⟨z,v,h,D.immediate hreg (U.lower L K.le)
    (T.motion hreg e (K.trans_le h) l),L,K,T⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.terminal
