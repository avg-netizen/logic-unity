import LogicUnity.CrossRepo.JointPinsClosureSourceBuild

/-!
# A strict stage gap requires a cut without a last input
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

theorem PinInitial.source_nodes (N : PinInitial (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) : EarlierSourceTests (o) d j t δ := by
  intro v K
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro W u L A
    have N' : PinInitial (o) d v := (N.lower K).initial
    have X : EarlierSourceTests (o) d v t δ := fun _ h => ih _ h (h.trans K)
    have T : SourceWindow (o) d u v t δ := ⟨L,A,K.le.trans B,N'.supply hreg U X (K.le.trans B),X⟩
    exact T.finish hreg U J W

theorem PinInitial.source_window (N : PinInitial (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (A : ReachParent p j) (L : ChainActive (o) d p) :
    SourceWindow (o) d p j t δ := by
  have T := N.source_nodes hreg U J B
  exact ⟨L,A,B,N.supply hreg U T B,T⟩

theorem SourceWindow.high (U : QuietObstruction q d t δ) (D : SourceWindow (o) d p j t δ)
    (J : LeastObstructionBound δ) (R : Reach p t)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P,_⟩ := (D.parent_row hreg U e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  exact le_of_not_gt fun k => m.ne ((D.before hreg U J).fixed hreg U e v Z.le
    (.inl Z) s D.active.low H.le k D.bound (R.lower (H.trans m).le b) M P)

theorem SourceWindow.strict (U : QuietObstruction q d t δ)
    (D : SourceWindow (o) d p j t δ) (J : LeastObstructionBound δ)
    (R : Reach p t) : j < t := by
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  exact (D.high hreg U J R e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)

theorem PathBlock.initial_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : PinInitial (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := PinInitial.source_window hreg N U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

theorem PathBlock.source_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : EarlierLast (o) d w) : PathStep (o) q d a w t δ :=
  D.initial_pass hreg U J A R (fun _ h M c _ => N _ h M c)

theorem no_last_input_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      EarlierLast (o) d j ∧ AnyMotion (o) d j ∧ ¬LastInput j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬EarlierLast (o) d w := fun N => X ⟨_,_,D.source_pass hreg U J A R N⟩
  unfold EarlierLast at N
  push Not at N
  obtain ⟨v,b,M,Q⟩ := N
  obtain ⟨j,H,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | AnyMotion (o) d j ∧ ¬LastInput j} ⟨v,M,Q⟩
  refine ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨M,Q⟩)).trans_lt b,?_,H⟩
  exact fun z k Y => of_not_not fun Z => T _ ⟨Y,Z⟩ k

#print axioms PinInitial.source_nodes
#print axioms PathBlock.initial_pass
#print axioms SourceWindow.strict
#print axioms PathBlock.source_pass
#print axioms no_last_input_in_gap

end LogicUnity.CrossRepo.JointPinsClosure
