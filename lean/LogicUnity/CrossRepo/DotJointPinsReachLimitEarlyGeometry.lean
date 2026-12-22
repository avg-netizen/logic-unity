import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitGeometryWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d p q t δ c j l : Ω}

def EarlierSourceGeometry (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ∀ u, ChainActive z d u → ReachParent u v →
    ∃ l, SourceGeometry z d u v t δ l

include hreg in
theorem geometry_from_existing_children
    (H : EarlierSourceTests (o) d j t δ) : EarlierSourceGeometry (o) d j t δ := by
  intro v V N u M A
  obtain ⟨l,T⟩ := H _ V N _ M A
  exact ⟨l,T.parent,T.nonstep,T.row,T.flat,T.longer,T.top,T.bound⟩

include hreg in
theorem SourceGeometry.relative (U : QuietObstruction q d t δ)
    (D : SourceGeometry (o) d p j t δ l) (G : d ≤ p)
    (N : ¬AnyMotion (o) d j) : RelativeBlock j l l := by
  have h := G.trans_lt D.parent.lt
  have T := D.row.ordinary hreg N h
  exact (T.control hreg U h N D.top.1 D.bound).last_test hreg
    ((botElem_le hreg _).trans_lt h) D.longer.le D.top

include hreg in
theorem EarlierSourceGeometry.plain (D : EarlierSourceGeometry (o) d j t δ) :
    PlainChildren (o) d j t δ := by
  intro v k X b M A N
  obtain ⟨_,T⟩ := D _ k X _ M A
  exact T.row.plain hreg N A.no_cofinal

include hreg in
theorem EarlierSourceGeometry.quiet (U : QuietObstruction q d t δ)
    (D : EarlierSourceGeometry (o) d c t δ) (B : c ≤ t)
    (T : InputLimit b j) (M : AnyMotion (o) d b) (K : j < c) : QuietRoof q j := by
  have B := K.le.trans B
  by_cases Q : ReachCofinal j j
  · intro n x y e V i s g
    refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
    obtain ⟨a,r,k,R⟩ := Q _ (max_lt T.lt ((e.shape.right _ _ s le_rfl).trans_eq V))
    have P := T.predecessor hreg M ((le_max_left _ _).trans r.le) k R
    have X := U.quiet_at hreg P.choose_spec (k.le.trans B)
    have Y := descend hreg e (show Reach a (y n) from V.symm ▸ R) s
      ((le_max_right _ _).trans_lt r) h
    exact h.ne (X _ _ _ Y.2 rfl 1 (by decide) g)
  obtain ⟨a,r,A⟩ := reach_parent_of_gap hreg T.reach T.lt Q
  have P := T.predecessor hreg M r A.lt A.reach
  obtain ⟨_,Y⟩ := D _ K T.no_step _ (.inr P) A
  exact Y.flat.quiet hreg A.reach (U.quiet_at hreg P.choose_spec (A.lt.le.trans B))

include hreg in
theorem pin_family_closed_geometry (U : QuietObstruction q d t δ)
    (D : EarlierSourceGeometry (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (T : InputLimit b c) (C : c < j) :
    PinnedFrom d b c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder c
  have L := U.limit.flat (C.le.trans B) U.base.bound (D.quiet hreg U B T M C)
  have g := M.choose_spec.1
  exact ⟨g,T.lt,_,T.pin (fun _ _ _ e X Y _ i a => L _ _ _ e X Y _ i (g.le.trans a)) W⟩

include hreg in
theorem pin_family_last_geometry (U : QuietObstruction q d t δ)
    (D : EarlierSourceGeometry (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (C : c ≤ j) (N : ¬InputLimit b c) :
    LastAt b c := by
  by_contra Z
  obtain ⟨u,h,T,Y⟩ := input_limit_top Z
  have k := h.lt_of_ne fun e => N (e ▸ T)
  have V := pin_family_closed_geometry hreg U D B M T (k.trans_le C)
  exact lt_irrefl _ (Y _ _ T.lt k V.pin.choose_spec)

include hreg in
theorem pin_family_last_succ_geometry (U : QuietObstruction q d t δ)
    (D : EarlierSourceGeometry (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (K : p ⋖ c) (C : c ≤ j) :
    LastAt b c :=
  pin_family_last_geometry hreg U D B M C (fun T => T.no_step ⟨_,K⟩)

include hreg in
theorem pin_family_last_plain_geometry (U : QuietObstruction q d t δ)
    (D : EarlierSourceGeometry (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (C : c < j) (N : ¬IncomingPin d c) :
    LastAt b c :=
  pin_family_last_geometry hreg U D B M C.le (fun T => N ⟨_,pin_family_closed_geometry hreg U D B M T C⟩)

#print axioms SourceGeometry.relative
#print axioms EarlierSourceGeometry.quiet
#print axioms pin_family_last_succ_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
