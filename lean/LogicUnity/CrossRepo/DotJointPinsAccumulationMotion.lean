import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationMotion

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsReachLimitCoreReduction

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r l : Ω}

/-- The successive sealing argument exhibits a moving point strictly between
the two protected endpoints. Keep that witness rather than discarding it. -/
theorem next_protected_through_motion (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    {c : Ω} (D : ProtectedThroughAct (o) d c t δ) :
    ∃ a c', c < a ∧ AnyMotion (o) d a ∧ a < c' ∧ ProtectedThroughAct (o) d c' t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r₀, K⟩ := exists_covBy_of_noMaxOrder c
  have PB := D.to_below K
  obtain ⟨a, ra, _, M, Early, I, Rows⟩ := unpassed_path_requires_interior_from hreg U J PB No
  have ca := K.lt.trans ra
  have Cstep : ∀ z, c < z → r₀ ≤ z := fun _ cz => le_of_not_gt (K.2 cz)
  obtain ⟨w, k, c', D'⟩ :=
    InteriorE_sealed_above hreg U PB ra M D.activeLevel Cstep ca I Rows
  exact ⟨a, c', ca, M, D'.pinLt.trans (D'.first.lt.trans D'.second.lt),
    D'.protectedThroughAct_above hreg U J PB ra D.through.low D.activeLevel Cstep ca M Early Rows⟩

/-- Every maximal accumulating protected limit is itself moving, even though
it has no finite active level test at the limit. -/
theorem motion_at_maximal_protected_limit (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    (G : SourceGeometry (o) d d r t δ l)
    (Upper : ∀ c, ProtectedThroughAct (o) d c t δ → c < r)
    (Cof : ∀ x < r, ∃ c, x < c ∧ c < r ∧ ProtectedThroughAct (o) d c t δ) :
    AnyMotion (o) d r := by
  apply G.flat.motion hreg G.parent.reach ((botElem_le hreg _).trans_lt U.limit.1)
    le_rfl G.parent.lt
  intro x xr
  obtain ⟨c, xc, _, P⟩ := Cof x xr
  obtain ⟨a, c', ca, M, ac', Pc'⟩ := next_protected_through_motion hreg U J No P
  exact ⟨a, xc.trans ca, ac'.trans (Upper _ Pc'), M⟩

#print axioms next_protected_through_motion
#print axioms motion_at_maximal_protected_limit
end LogicUnity.CrossRepo.DotJointPinsAccumulationMotion
