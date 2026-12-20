import LogicUnity.CrossRepo.JointPinsClosureClusterReset

/-!
# Finite lower bounds and truncation at an earlier region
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

include hreg in
theorem Region.marker (D : Region a t δ) (nz : o < a)
    (e : E n x y) (V : y n < δ) (s : i < n) (g : a ≤ y i) (h : y i ≤ t) :
    Marked (Response n x y E E) (y n) a a := by
  have X := D.fixed _ _ _ e V _ s g h
  have L := le_of_not_gt fun p => p.not_ge (g.trans_eq (X.lock e s p.le).symm)
  have G := row_system hreg e s nz (Reach.lower D.top.1 L ((e.shape.le _ s.le).trans h))
  refine (G.dichotomy hreg (D.rigid_input hreg)).resolve_right fun H => ?_
  exact H.2.1.ne ((D.fixed _ _ _ H.2.2 V 1 (by decide) g h).lock H.2.2
    (i:=1) (by decide) le_rfl)

include hreg in
theorem Region.control (D : Region a t δ) (nz : o < a) : RootControl a a t := by
  refine ⟨Or.inl rfl,D.top.1,?_⟩
  intro n x y i e _ h s g
  have V := h.trans_lt D.bound
  have w := (e.shape.right _ _ s le_rfl).le.trans h
  have X := D.fixed _ _ _ e V _ s g w
  refine ⟨D.marker hreg nz e V s g w,?_⟩
  intro r m z
  rcases m.eq_or_lt with rfl|m
  · have b := (e.shape.left _ _ s le_rfl).trans_le z
    exact (b.not_ge (g.trans_eq (X.lock e s b.le).symm)).elim
  exact X.lock e m z

include hreg in
theorem Region.reset_before (D : Region a t δ) (nz : o < a)
    (P : PosCopy s' b F f) (A : a ∈ F) (H : a ≤ f a)
    (W : ∀ z ∈ F, z ≤ t) (Y : ∀ z ∈ F, f z ≤ t)
    (L : ∀ z ∈ F, z < d → z ≤ a) :
    PosCopy s' d F (restoreThrough a f) := by
  refine ⟨restore_order P.mono A H,fun _ m h => if_pos (L _ m h),?_,?_⟩
  · intro z m
    rcases le_or_gt z a with g|g
    · exact (show restoreThrough a f z = z from if_pos g).trans_lt
        (g.trans_lt (H.trans_lt (P.bound _ A)))
    exact (show restoreThrough a f z = f z from if_neg g.not_ge).trans_lt (P.bound _ m)
  intro n x y e m
  have b' := (m _ le_rfl).2
  have R := D.control hreg nz
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨_,B⟩ := exists_covBy_of_noMaxOrder t
  exact R.keep e m P A A H (W _ b') (Y _ b') ((Y _ b').trans_lt B.lt)
    (fun {_ _ _ _} e l v s g => R.fix e l (B.le_of_lt v) s g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.marker
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.control
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.reset_before
