import LogicUnity.CrossRepo.JointPinsClosurePathLimit
import LogicUnity.CrossRepo.JointPinsClosurePathTest

/-!
# High motion is internal to a single interval of rigid starts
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem MinimalMixed.top_rigid (K : MinimalMixed t δ) (T : Mixed q t δ) :
    InputRigid (o) t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder t
  have h := room_of_move T.2 le_rfl w
  intro b a M
  have E := (M.trim w).2
  have A : q < a := T.1.over E h (i:=1) (by decide) T.1.lt le_rfl
  exact (lt_irrefl t) (K.local_lower hreg T.1 E w.lt h (i:=1) (by decide) A M.1 le_rfl).1

/-- Both coordinates of a moved high pair lie strictly between two
consecutive path-rigid starts, even when the intervening path is infinite. -/
theorem MinimalMixed.path_interval (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (l : x i < y i) (m : y i ≤ t) :
    ∃ d a w, q ≤ d ∧ PathBlock (o) d a t ∧ a < w ∧ Reach w t ∧ PathRigid (o) w ∧
      (∀ z, a < z → z < w → ¬Reach z w) ∧ d < x i ∧ y i < w := by
  have W : Mixed q t δ := ⟨T,fun B => l.ne (B _ _ _ e h v _ s g (l.le.trans m))⟩
  obtain ⟨d,N,B,p⟩ := K.local_restart hreg T.restart e h v s g l m
  have Z := (botElem_le hreg q).trans_lt N.low
  have Y := (K.local_lower hreg T e h v s g l m).1
  obtain ⟨u,_,⟨L,R,I⟩,G⟩ := greatest_path_rigid hreg (show Reach d t from B.top.1)
    (B.rigid_input hreg).path p.le (l.le.trans m)
  have j := G (show d ∈ {z | z ≤ x i ∧ Reach z t ∧ PathRigid (o) z}
    from ⟨p.le,B.top.1,(B.rigid_input hreg).path⟩)
  have nz := Z.trans_le j
  have A := (I.mark hreg nz e s L (R.lower (L.trans l.le) m)).resolve_right fun Q =>
    Q.1.2 Y (h.trans_le (e.shape.le _ le_rfl))
  have P := L.lt_of_ne fun H => l.ne (marked_finite e A s.le
    (show FiniteLayer u (x i) by rw [H]; exact .base _))
  obtain ⟨a,M⟩ := moving_maximum hreg nz R
  have D : PathBlock (o) u a t := ⟨I,R,M⟩
  have X := (reach_le M.reaches).lt_of_ne fun z =>
    (K.top_rigid hreg W).path R (z ▸ M.moves (P.trans ((l.trans Y).trans_eq z.symm)))
  obtain ⟨w,b,Q,C',U⟩ := D.next hreg X
  have J := D.high_split hreg b Q U nz K T e h v s g l m L
  exact ⟨_,_,_,N.low.le.trans j,D,b,Q,C',U,P,J.resolve_right fun r =>
    (M.lower.trans_lt b).not_ge
      (G (show w ∈ {z | z ≤ x i ∧ Reach z t ∧ PathRigid (o) z} from ⟨r.le,Q,C'⟩))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.top_rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.path_interval
