import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
import LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakBaseKeep
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitAncestorCatalog
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitAncestralRestore
open DotJointPinsReachLimitRowsOnlyLeastCase
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ u k l c : Ω} {n : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}

/-- Arbitrary ancestry is now handled in the exceptional branch.
Only the all-marked branch is delegated to a well-founded
restoration step at smaller roofs. -/
theorem keep_with_lowered_base_from_rows (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (R : SourceRow (o) d u t δ)
    (A : SourceRowsBefore (o) d u t δ)
    (K : u ⋖ k) (ReachL : Reach u l) (T : l ≤ t)
    (P : PosCopy s' d F f) (qF : q ∈ F) (dF : d ∈ F) (uF : u ∈ F) (kF : k ∈ F)
    (Fd : f d ≤ d) (Fu : u ≤ f u)
    (e : E n x y) (m : On F n x y) (Y : y n ≤ l) (V : f (y n) ≤ l)
    (Anc : ∀ a, ReachCofinal a a → LeastUnmarkedAncestor d u (n,x,y) a →
        a ∈ F ∧ a ≤ f a ∧ (a < f a → PinnedFrom d a (f a)) ∧ SourceRow (o) d (f a) t δ)
    (Fixed : ∀ i, i < n → u ≤ y i → k < y n →
      Marked (Response n x y E E) (y n) d d → SourceMark d u n x y → (∀ i ≤ n, x i ≤ k → x i = y i) →
      E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y)) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  classical
  have FK := le_of_not_gt (K.2 (Fu.trans_lt (P.mono _ uF _ kF K.lt)))
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  by_cases G : ∃ i < n, u ≤ y i
  · obtain ⟨i,s,g⟩ := G
    have yT := Y.trans T
    have yi := (e.shape.right _ _ s le_rfl).le.trans Y
    have eps := yT.trans_lt U.base.bound
    have fT := V.trans T
    have Ri := ReachL.lower g yi
    by_cases Md : Marked (Response n x y E E) (y n) d d
    · rcases split_with_least_ancestor_from_rows hreg U M R A e eps s Ri (yi.trans T) Md
        with ⟨Marks,Eq⟩|⟨a,Origin,Q,Imm,Pin,Root,No⟩
      · exact Fixed _ s g h Md Marks (source_agrees_through_next K e Marks Eq)
      obtain ⟨aF,Fa,Rise,Row⟩ := Anc _ Q No
      exact restore_ancestral_exception hreg U M Origin K e m s g h yT fT Imm Pin Root P aF kF FK Fa Rise Row
    have X := QuietObstruction.exceptional hreg U e eps s (M.choose_spec.1.le.trans g)
      (yi.trans T) Md
    have H := U.immediate hreg X.motion
    have Pin := (QuietObstruction.direct hreg U X.motion yT).map P dF (m _ s.le).2 (m _ le_rfl).2
    have Fd' : f d = d := Fd.eq_or_lt.resolve_right (by
      intro Low
      have QF : q < f d := (P.fix _ qF U.limit.1).symm.trans_lt (P.mono _ qF _ dF U.limit.1)
      have Fyi : u ≤ f (y i) := Fu.trans (g.eq_or_lt.elim (fun eq => (congrArg f eq).le)
        (fun L => (P.mono _ uF _ (m _ s.le).2 L).le))
      have Dn := (M.choose_spec.1.trans_le Fyi).trans (P.mono _ (m _ s.le).2 _ (m _ le_rfl).2
        (e.shape.right _ _ s le_rfl))
      have Eq : f d = f (y i) := U.quiet 1 _ _ Pin Dn.le (fT.trans_lt U.base.bound)
        0 (by decide) QF.le Low
      exact (P.mono _ dF _ (m _ s.le).2 X.motion.1).ne Eq)
    rw [Fd'] at Pin
    have fd := Fd'.symm.trans_lt (P.mono _ dF _ (m _ s.le).2 X.motion.1)
    have Imm := U.immediate hreg (Pin.motion ((botElem_le hreg _).trans_lt U.limit.1) fd)
    have Safe := QuietObstruction.safe_succ hreg U M K (h.le.trans yT)
    have wk := (H.le_of_lt h).lt_of_ne fun e => Safe ⟨_,e ▸ X.motion⟩
    exact X.restore s e m P.mono kF FK (M.choose_spec.1.le.trans K.le) wk Imm Pin
  push Not at G
  have H := FK.trans_lt (P.mono _ kF _ (m _ le_rfl).2 h)
  exact restore_lower ((FiniteLayer.base u).next K) e m h G
    (ReachL.lower (K.le.trans h.le) Y) (ReachL.lower (K.le.trans H.le) V) H
    (restore_order P.mono kF FK) (P.keep _ _ _ e m) kF FK P.mono

#print axioms keep_with_lowered_base_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakBaseKeep
