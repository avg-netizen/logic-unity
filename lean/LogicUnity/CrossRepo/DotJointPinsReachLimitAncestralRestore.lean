import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitRestoreOrigin DotJointPinsReachLimitAncestralCase
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ u k l : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}

/-- An exceptional row at any ancestor is restored by the actual pin
that transports that ancestor. No bound on the number of ancestors
enters this rewrite. -/
theorem restore_ancestral_exception (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (S : OriginOrSelf d u a)
    (K : u ⋖ k) (e : E n x y) (m : On F n x y) (iN : i < n)
    (Y : u ≤ y i) (K' : k < y n) (V : y n ≤ t) (V' : f (y n) ≤ t)
    (Imm : y i ⋖ y n) (T : DirectPin a (y i) (y n)) (X : RootException d a n x y i)
    (P : PosCopy s' d F f) (aF : a ∈ F) (kF : k ∈ F)
    (R : k ≤ f k) (B : a ≤ f a)
    (Rise : a < f a → PinnedFrom d a (f a))
    (Rows : SourceRow (o) d (f a) t δ) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have Act := S.elim (fun e => e.symm ▸ M) (fun P => P.above hreg M)
  have ak := (S.elim (fun e => e.le) (fun P => P.lt.le)).trans K.le
  have A := T.map P aF (m _ iN.le).2 (m _ le_rfl).2
  have fY := P.mono _ aF _ (m _ iN.le).2 X.motion.1
  have H := source_row_forces_pin_step hreg U A (Act.choose_spec.1.le.trans B) fY V' Rows
  have new : DirectPin a (f (y i)) (f (y n)) := by
    rcases B.eq_or_lt with e|e
    · exact e.symm ▸ A
    exact direct_pin_trans (Rise e).pin.choose_spec A H e fY
  have wk := (Imm.le_of_lt K').lt_of_ne fun e =>
    QuietObstruction.safe_succ hreg U M K (K'.le.trans V)
      (e ▸ T.active hreg Act X.motion.1)
  exact X.restore iN e m P.mono kF R ak wk H new

/-- If the marked branch of an actual source row is used, its
agreement extends through the immediate successor of the source. -/
theorem source_agrees_through_next (K : u ⋖ k) (e : E n x y)
    (M : SourceMark d u n x y)
    (A : ∀ i ≤ n, x i ≤ u → x i = y i) :
    ∀ i ≤ n, x i ≤ k → x i = y i := by
  intro i hi L
  rcases le_or_gt (x i) u with x|x
  · exact A _ hi x
  exact marked_finite e M.here hi (((FiniteLayer.base u).next K).lower x.le L)

#print axioms restore_ancestral_exception
#print axioms source_agrees_through_next
end LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
