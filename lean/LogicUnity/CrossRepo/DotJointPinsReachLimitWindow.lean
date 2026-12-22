import LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
import LogicUnity.CrossRepo.DotJointPinsReachLimitClosure
import LogicUnity.CrossRepo.DotJointPinsReachLimitHeight

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWindow
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitClosure DotJointPinsReachLimitHeight
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ j p v c r u a w : Ω}

def ActiveStops (z d p j : Ω) :=
  ∀ ⦃v c⦄, p ≤ v → v < j → ChainActive z d v → j ≤ c → (j < c ∨ ¬Step j) →
    ChainStop d p v c

def StrongAnchors (z d p j : Ω) :=
  ∀ ⦃c r v⦄, SourcePivot d p c r → c ≤ j → r ≤ v → v < c →
    (ChainActive z d v ∨ ∃ u, p ≤ u ∧ ChainActive z d u ∧ ReachParent u v) →
    ¬Step v → AnchoredBefore d r v j

structure WindowControls (z d p j t δ : Ω) : Prop where
  row : SourceRow z d p t δ
  markers : SourceMarkers d p j
  stops : ActiveStops z d p j
  anchors : StrongAnchors z d p j

/-- No hypothesis about the number of ancestral pins is needed for the
pivot or successor-family closure steps of this window. -/
structure PinWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  earlier : EarlierSourceTests z d j t δ
  controls : WindowControls z d p j t δ

variable (U : QuietObstruction q d t δ) (D : PinWindow (botElem hreg) d p j t δ)
include hreg D

theorem PinWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, SourceChild (o) d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

include U

theorem PinWindow.split (G : p ≤ v) (K : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := D.parent.reach.lower G K.le
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl D.active
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.active.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans G) (K.le.trans D.bound)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.active.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

theorem PinWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases D.split hreg U G K with M|⟨u,b,g,L,A,R,N⟩
  · exact D.controls.stops G K M W Z
  have H := (reach_le R).trans_lt K
  have T := D.controls.stops g (A.lt.trans H) L W Z
  by_cases X : Step b
  · have E := (reach_le R).eq_or_lt.resolve_right fun h => no_step_of_reach R h X
    subst v
    exact T.step hreg U L.low A X K D.bound W Z
  obtain ⟨l,B,V⟩ := D.node hreg X H L A g
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem PinWindow.cover (E : SourcePivot d p c r) (C₀ : c ≤ j) (J : LeastObstructionBound δ)
    (G : r ≤ v) (Y : v < c) : ChainCover d r v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have K := Y.trans_le C₀
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans Y)).next W K L
    rcases D.split hreg U (E.low.trans G) K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.controls.anchors E C₀ G Y (.inl M) X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have X : r ≤ b := by
      have S' := L.low.trans_lt A.lt
      exact le_of_not_gt fun k => N (((E.active hreg D.active).before hreg
        (R.lower k.le G) S'.le).resolve_left S'.ne')
    have T := D.controls.anchors E C₀ X ((reach_le R).trans_lt Y) (.inr ⟨u,h,L,A⟩) F
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W X V,?_⟩
    intro n x y i e s₀ s b' w k
    have Y := L.low.trans_lt A.lt
    exact (B.row.ordinary hreg N Y).quiet hreg U J Y N B.top (V.trans_le D.bound)
      e s₀ s ((reach_le R).trans b') w k

theorem PinWindow.before (J : LeastObstructionBound δ) :
    SourceBefore (o) d p j δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨D.controls.markers,D.active,?_,fun _ g k _ => D.stop hreg U g k,
    fun _ E => ⟨fun _ => D.cover hreg U E le_rfl J,fun _ g k _ l b =>
      (D.stop hreg U (E.low.trans g) k l b).raise_target E.low⟩⟩
  intro w g k
  obtain ⟨a,L⟩ := exists_covBy_of_noMaxOrder w
  have b := le_of_not_gt (L.2 k)
  obtain ⟨v,T⟩ := pivot_from_least_source hreg
    (fun _ _ M => pin_family_last_succ hreg U D.earlier D.bound M L b)
    D.active (g.trans_lt L.lt)
  have W := L.le_of_lt T.high
  exact ⟨_,_,b,T,W,D.cover hreg U T b J W L.lt⟩

theorem PinWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j) :
    ∃ l, SourceChild (o) d p j t δ l :=
  (D.before hreg U J).child hreg U D.parent D.controls.row D.bound D.active.low N

theorem PinWindow.high (J : LeastObstructionBound δ) (R : Reach p t)
    {n i : ℕ} {x y : ℕ → Ω}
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
  obtain ⟨P,_⟩ := (D.controls.row e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  exact le_of_not_gt fun k => m.ne ((D.before hreg U J).fixed hreg U e v Z.le
    (.inl Z) s D.active.low H.le k D.bound (R.lower (H.trans m).le b) M P)

omit D in
theorem pass_with_controls (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (E : EarlierSourceTests (o) d w t δ) (K : WindowControls (o) d a w t δ) :
    PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B : PinWindow (o) d a w t δ := ⟨M,A,reach_le R,E,K⟩
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  have L := (B.high hreg U J D.last.reaches e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

omit U D in
theorem first_missing_controls (gap : S < C) :
    ∃ q d t δ a w p j, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧
      j ≤ w ∧ (j = w ∨ ¬Step j) ∧ ChainActive (o) d p ∧ ReachParent p j ∧
      EarlierSourceTests (o) d j t δ ∧ ¬WindowControls (o) d p j t δ := by
  classical
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  let bad := {j | j ≤ w ∧ (j = w ∨ ¬Step j) ∧
    ∃ p, ChainActive (o) d p ∧ ReachParent p j ∧ ¬WindowControls (o) d p j t δ}
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have NE : bad.Nonempty := by
    by_cases K : WindowControls (o) d a w t δ
    · by_contra F
      have E : EarlierSourceTests (o) d w t δ := by
        intro j H
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          intro Ns p Ch A
          have K' : WindowControls (o) d p j t δ := of_not_not fun V =>
            F ⟨j,H.le,.inr Ns,p,Ch,A,V⟩
          have E' : EarlierSourceTests (o) d j t δ := fun _ y => ih _ y (y.trans H)
          have Y : PinWindow (o) d p j t δ := ⟨Ch,A,H.le.trans (reach_le R),E',K'⟩
          exact Y.finish hreg U J Ns
      exact X ⟨a,w,pass_with_controls hreg U J D A R E K⟩
    exact ⟨w,le_rfl,.inl rfl,a,M,A,K⟩
  obtain ⟨j,⟨G,W,p,Z,Q,K⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min bad NE
  have E : EarlierSourceTests (o) d j t δ := by
    intro v H
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro N p F A
      have K : WindowControls (o) d p v t δ := of_not_not fun V =>
        T v ⟨H.le.trans G,.inr N,p,F,A,V⟩ H
      have E' : EarlierSourceTests (o) d v t δ := fun _ L => ih _ L (L.trans H)
      have Y : PinWindow (o) d p v t δ :=
        ⟨F,A,H.le.trans (G.trans (reach_le R)),E',K⟩
      exact Y.finish hreg U J N
  exact ⟨q,d,t,δ,a,w,p,j,h,J,U,D,A,R,G,W,Z,Q,E,K⟩

#print axioms PinWindow.before
#print axioms pass_with_controls
#print axioms first_missing_controls

end LogicUnity.CrossRepo.DotJointPinsReachLimitWindow

