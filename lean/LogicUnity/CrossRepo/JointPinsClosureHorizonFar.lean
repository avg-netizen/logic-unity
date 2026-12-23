import LogicUnity.CrossRepo.JointPinsClosureHorizonStop

/-!
# No finite last interval can stop the cover

The family here only requires coverage at points with cofinal reach. The two
ways of crossing an interior roof preserve this condition under arbitrary
unions. A surviving first roof must leave an infinite interval below the
boundary's greatest reach.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsFiniteGapRigidity JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
  JointPinsClosureLimitHorizon SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
  DotJointPinsReachLimitRestoreOrigin

/-- Supremum in the weaker family, retaining a single pin below the boundary. -/
structure MaxCofinalCover (z₀ d r t δ : Ω) : Prop where
  below : ProtectedBelow z₀ d r t δ
  cover : CofinalCover z₀ d r
  pin : ∃ b, b < r ∧ PinInterval d b
  bounds : ∀ j, ProtectedBelow z₀ d j t δ → CofinalCover z₀ d j → j ≤ r
  limit : ¬Step r

theorem MaxCofinalCover.exists_of_failure (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ) :
    ∃ r, MaxCofinalCover (o) d r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,X⟩ := MaxCover.exists_of_failure hreg U J No
  let S : Set Ω := {j | ProtectedBelow (o) d j t δ ∧ CofinalCover (o) d j}
  have bS : b ∈ S := ⟨X.below,X.cover.cofinal⟩
  obtain ⟨r,P,T,V⟩ := ProtectedBelow.exists_max_of_family hreg S ⟨b,bS⟩ (fun _ m => m.1)
  have C : CofinalCover (o) d r := by
    rcases V with h | ⟨_,Y⟩
    · exact h.2
    intro u du ur L
    obtain ⟨_,h,uj,_⟩ := Y _ ur
    exact h.2 _ du uj L
  obtain ⟨p,pb,Q⟩ := X.pin
  refine ⟨r,P,C,⟨p,pb.trans_le (T _ bS),Q⟩,fun _ H G => T _ ⟨H,G⟩,?_⟩
  rintro ⟨s,K⟩
  have ds := K.le_of_lt P.low
  obtain ⟨z,sz,zr,A⟩ := P.activeLevel ds K.lt
  have zs := le_antisymm (K.le_of_lt zr) sz
  subst z
  obtain ⟨a,ra,_,M,Early,I,Rows⟩ := unpassed_path_requires_interior_from hreg U J P No
  have H : ∀ u, s < u → r ≤ u := fun _ su => le_of_not_gt (K.2 su)
  obtain ⟨w,k,c,D⟩ := InteriorE_sealed_above hreg U P ra M A H (K.lt.trans ra) I Rows
  have Z := D.protectedThroughAct_above hreg U J P ra ds A H (K.lt.trans ra) M Early Rows
  obtain ⟨j,W⟩ := exists_covBy_of_noMaxOrder c
  exact (ra.trans ((reach_le D.reach).trans_lt W.lt)).not_ge
    (T _ ⟨Z.to_below W,C.extend (D.immediate_from hreg U ra Rows) Z.through.closed W⟩)

theorem MaxCofinalCover.no_seal (X : MaxCofinalCover (o) d r t δ)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : InteriorRoof (o) d r a w k c t δ) : ¬BlockThrough d d a c := by
  intro T
  have Y := D.seal T
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,br,B⟩ := X.pin
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder c
  have rc := D.above.trans D.roof_lt
  have C := X.cover.extend (Y.immediate_from hreg U D.above D.rows)
    (fun _ _ => T.isolates Y.low Y.reach) K
  have R := (U.limit.reach hreg U.lt.le).2.lower (X.below.low.trans rc).le D.bound
  have A := C.active hreg B (br.trans rc) R K.le
    (roof_blockThrough_from hreg U D.above D.active Y D.rows)
  have P := Y.protectedThroughAct_of_roof hreg U J X.below D.above A D.active D.early D.rows
  exact (rc.trans K.lt).not_ge (X.bounds _ (P.to_below K) C)

theorem MaxCofinalCover.far (X : MaxCofinalCover (o) d r t δ)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : InteriorRoof (o) d r a w k c t δ)
    (G : SourceGeometry (o) d d r t δ l) (N : ∀ z, l < z → ¬Age d r z) :
    c < l ∧ AnyMotion (o) d r ∧ ¬FiniteLayer c l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have cl : c < l := by
    by_contra! lc
    have T := blockThrough_of_protected_limit hreg X.below G.top.1 N
    exact X.no_seal hreg U J D (long_pin_block_above_of_horizon_le hreg U D.above D.active T lc
      D.rows D.longPin D.reach D.lt D.first.lt D.second.lt D.bound)
  have ra := (show Reach r l from G.top.1).lower D.above.le (D.roof_lt.trans cl).le
  have M := (ChainActive.before hreg (.inr D.active) ra X.below.low.le).resolve_left X.below.low.ne'
  refine ⟨cl,M,fun F => ?_⟩
  have B : NestedRoof (o) d r a w k c l t δ :=
    ⟨⟨X.below,X.cover,X.pin,D,G.top.1,G.bound,cl,F,M⟩,G,N⟩
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder l
  exact (G.longer.trans K.lt).not_ge
    (X.bounds j ((B.through hreg U J).to_below K) (B.cover_next hreg U K))

theorem gap_far_roof (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxCofinalCover (o) d r t δ ∧ SourceGeometry (o) d d r t δ l ∧
      (∀ z, l < z → ¬Age d r z) ∧ InteriorRoof (o) d r a w k c t δ ∧
      c < l ∧ AnyMotion (o) d r ∧ ¬FiniteLayer c l := by
  obtain ⟨q,d,t,δ,S,J,U,_,P,No⟩ := first_path_in_gap hreg Gap
  obtain ⟨r,X⟩ := MaxCofinalCover.exists_of_failure hreg U J No
  obtain ⟨l,G,N⟩ := X.below.at_limit_geometry hreg U J X.limit
  obtain ⟨a,w,k,c,D⟩ := X.below.interiorRoof hreg U J No
  exact ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,X.far hreg U J D G N⟩

#print axioms MaxCofinalCover.exists_of_failure
#print axioms MaxCofinalCover.far
#print axioms gap_far_roof

end LogicUnity.CrossRepo.JointPinsClosure
