import LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitRows DotJointPinsReachLimitMark
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitMultiEscape DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d j q t δ : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem all_origin_floor (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) :
    j ≤ x i ∧ ∀ m ≤ n, x m < j → x m = y m := by
  have Agree (m) (r : m ≤ n) (L : x m < j) : x m = y m := by
    obtain ⟨v,G,H,Rv,_,_⟩ := compatible_child_cofinal hreg U ((reach_le R).trans B)
      Act Q _ (max_lt L Act.choose_spec.1)
    have dv := (le_max_right _ _).trans_lt G
    have Mv := (ChainActive.before hreg (.inr Act) Rv dv.le).resolve_left dv.ne'
    have Row := Rows H Mv Rv
    obtain ⟨_,A⟩ := (Row e V s (reach_le (reach_trans Rv R)) B (reach_trans Rv R) M).resolve_right (by
      rintro ⟨_,_,a,g,P,No⟩
      exact No (N _ (P.trim hreg (g.trans_lt H) R)))
    exact A m r ((le_max_left _ _).trans G.le)
  exact ⟨le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (Agree _ s.le h).symm),Agree⟩

theorem escape_from_first_unmarked_origin (U : QuietObstruction q d t δ)
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t δ)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (H : ∃ a, PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a) :
    SourceEscape (o) d j n x y i := by
  classical
  obtain ⟨a,⟨P,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a} H
  have Ma := P.above hreg Act
  obtain ⟨K,Pin,X⟩ := least_unmarked_exception hreg U Ma P.cofinal (Rows P.lt Ma P.reach)
    (fun _ g => Earlier _ (g.trans P.lt)) e V s (reach_trans P.reach R) B M N
    (fun b A => of_not_not fun No => Min _ ⟨pinned_trans hreg A P,No⟩ A.lt)
  exact ⟨K,Pin.active hreg Ma X.motion.1,a,P.lt.le,⟨P.low,X.motion.1,_,Pin⟩,N⟩

theorem row_of_all_origin_mark (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : SourceMark d j n x y) :
    ∀ m ≤ n, x m ≤ j → x m = y m := by
  intro m hm L
  rcases L.eq_or_lt with z|z
  · exact marked_finite e N.here hm (z.symm ▸ FiniteLayer.base _)
  exact (all_origin_floor hreg Q U Act Rows e V s R B M N.prior).2 _ hm z

#print axioms all_origin_floor
#print axioms escape_from_first_unmarked_origin
#print axioms row_of_all_origin_mark
end LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
