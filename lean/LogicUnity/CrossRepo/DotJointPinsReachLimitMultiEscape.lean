import LogicUnity.CrossRepo.DotJointPinsReachLimitMultiSource

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitMultiEscape
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d j q t δ : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- At a cofinal start the least unmarked ancestor gives a genuinely
normalized short exception, even if the ancestor set is infinite. -/
theorem least_unmarked_exception (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (Q : ReachCofinal a a) (R : SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : Reach a (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (N : ¬Marked (Response n x y E E) (y n) a a)
    (L : ∀ b, PinnedFrom d b a → Marked (Response n x y E E) (y n) b b) :
    y i ⋖ y n ∧ DirectPin a (y i) (y n) ∧ RootException d a n x y i := by
  classical
  have exit {r} (S : r < n) (Y' : Reach a (y r)) (B' : y r ≤ t) :
      y r ⋖ y n ∧ PinnedFrom d a (y r) := by
    obtain ⟨K,H,b,g,P,X⟩ := (R e V S (reach_le Y') B' Y' Md).resolve_left
      (fun T => N T.1.here)
    rcases g.eq_or_lt with rfl|g
    · exact ⟨K,P⟩
    exact (X (L _ (P.trim hreg g Y'))).elim
  obtain ⟨K,P⟩ := exit s Y B
  have Pin := P.pin.choose_spec.pull (reach_refl _) P.lt K
  have Agree (r) (S : r ≤ n) (H : x r < a) : x r = y r := by
    obtain ⟨w,g,j,T⟩ := Q _ (max_lt M.choose_spec.1 H)
    obtain ⟨v,A,Rv,Lv⟩ := Q.next_parent T j
    have dv := (le_max_left _ _).trans_lt g
    have Mw := ChainActive.before hreg (.inr M) T dv.le
    obtain ⟨_,C⟩ := Earlier _ Lv (no_step_of_reach Rv Lv) _ Mw A
    obtain ⟨_,F⟩ := (C.row e V s (Lv.le.trans (reach_le Y)) B (reach_trans Rv Y) Md).resolve_right (by
      rintro ⟨_,_,b,bu,P,N⟩
      exact N (L _ (P.trim hreg (bu.trans_lt Lv) Y)))
    exact F _ S ((le_max_right _ _).trans g.le |>.trans A.lt.le)
  have floor : a ≤ x i := le_of_not_gt fun h =>
    h.not_ge ((reach_le Y).trans_eq (Agree _ s.le h).symm)
  refine ⟨K,Pin,Pin.motion P.low P.lt,?_,floor,?_⟩
  · apply le_of_not_gt
    intro h
    exact N ⟨{a},by simpa using (reach_le Y).trans_lt K.lt,
      fun _ _ T J => (T.fix _ (J (Finset.mem_singleton_self _)) h).ge⟩
  intro m r mi
  have ms := mi.lt_or_gt.resolve_right fun h =>
    K.2 (e.shape.right _ _ h r.le) (e.shape.right _ _ r le_rfl)
  have mk := e.shape.right _ _ ms s.le
  have yA : y m < a := by
    apply lt_of_not_ge
    intro p
    exact (exit r (Y.lower p mk.le) (mk.le.trans B)).1.2 mk K.lt
  exact ⟨Agree _ r.le ((e.shape.le _ r.le).trans_lt yA),yA⟩

#print axioms least_unmarked_exception
end LogicUnity.CrossRepo.DotJointPinsReachLimitMultiEscape
