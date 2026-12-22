import LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPlainTail
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepStopRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitNonstepStopRepair DotJointPinsReachLimitWindow DotJointPinsReachLimitNonstepFrontier
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPlainTail DotJointPinsReachLimitOriginOrder
open DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitGeometryPlainTail
open DotJointPinsReachLimitRowsOnlyFrontier
open DotJointPinsReachLimitEarlyGeometry
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d p q t δ j a : Ω}

theorem missing_row_has_first_interior_geometry (U : QuietObstruction q d t δ)
    (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Bad : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ) :
    ∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
      ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ := by
  classical
  obtain ⟨a,⟨L,Na,M,F⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | a < j ∧ ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ} Bad
  have Rows (b) (g : b < a) (N : ¬Step b) (B : AnyMotion (o) d b) : SourceRow (o) d b t δ :=
    of_not_not fun F => Min _ ⟨g.trans L,N,B,F⟩ g
  have Early : EarlierSourceGeometry (o) d a t δ := fun _ g => Earlier _ (g.trans L)
  have AB := L.le.trans B
  by_cases Q : ReachCofinal a a
  · by_cases I : IncomingPin d a
    · obtain ⟨b,Pin⟩ := I
      rcases greatest_or_cofinal_origins hreg Pin with ⟨r,P,H⟩|Co
      · exact (F (greatest_origin_source_row_from_rows hreg P H Q U M Rows)).elim
      have W : ∃ (n : ℕ) (x y : ℕ → Ω) (i : ℕ) (w k : Ω), E n x y ∧ i < n ∧
          Reach a (y i) ∧ y i ≤ t ∧ y n < δ ∧ a < w ∧ w ≤ y i ∧ w ⋖ k ∧ k < y n ∧
          DirectPin a w k ∧ Reach a k ∧
          Marked (Response n x y E E) (y n) d d ∧
          (∀ r, PinnedFrom d r a → Marked (Response n x y E E) (y n) r r) ∧
          Marked (Response n x y E E) (y n) a w ∧
          (∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) := by
        by_contra H
        apply F
        intro n x y i e V s _ B R Md
        rcases cofinal_origin_row_or_interior_pin_from_rows hreg Co Q U M Rows e V s B R Md with E|E|E
        · exact .inl E
        · exact .inr E
        obtain ⟨w,k,G,W,K,Ky,P,Marks,Y,N⟩ := E
        exact (H ⟨n,x,y,i,w,k,e,s,R,B,V,G,W,K,Ky,P,
          quiet_outgoing_roof_reached hreg U Q M AB P G K,Md,Marks,Y,N⟩).elim
      exact ⟨a,L,M,⟨Co,Q,W⟩,Rows⟩
    have T := plain_tail_from_geometry hreg U AB M Q I Early
    exact (F (source_row_from_plain_tail hreg U T (fun _ g M R => Rows _ g (no_step_of_reach R g) M) M)).elim
  have da := M.choose_spec.1
  obtain ⟨u,Y,P⟩ := reach_parent_of_gap hreg
    ((U.limit.reach hreg U.lt.le).2.lower da.le AB) da Q
  obtain ⟨l,Child⟩ := Earlier _ L Na _ (ChainActive.before hreg (.inr M) P.reach Y) P
  exact (F Child.row).elim

#print axioms missing_row_has_first_interior_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
