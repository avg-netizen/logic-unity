import LogicUnity.CrossRepo.JointPinsClosureBlockThrough
import LogicUnity.CrossRepo.JointPinsClosureHorizonCover

/-!
# An exact bound on the remaining horizon

When a covered limit reaches above the first long pin, the image of that pin
already exhausts its covering interval. No point strictly between the roof and
the horizon can be included in the same finite response.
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

theorem InteriorRoof.roof_lt (D : InteriorRoof z₀ d r a w k c t δ) : a < c :=
  D.lt.trans (D.first.lt.trans D.second.lt)

theorem InteriorRoof.base_pin (D : InteriorRoof (o) d r a w k c t δ)
    (U : QuietObstruction q d t δ) : ∃ p, p ≤ c ∧ DirectPin d a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,K⟩ := exists_covBy_of_noMaxOrder a
  have pc := le_of_not_gt (K.2 D.roof_lt)
  exact ⟨p,pc,QuietObstruction.direct hreg U (D.active.choose_spec.trim K) (pc.trans D.bound)⟩

theorem IntervalCover.exact (C : IntervalCover (o) d r)
    (U : QuietObstruction q d t δ) (dr : d < r)
    (D : InteriorRoof (o) d r a w k c t δ)
    (R : Reach r l) (cl : c < l) : c ⋖ l := by
  classical
  refine ⟨cl, ?_⟩
  intro j cj jl
  obtain ⟨p,pc,Q⟩ := D.base_pin hreg U
  have al := D.roof_lt.trans cl
  have rl := D.above.trans al
  let A : Finset Ω := {d,r,a,p,w,k,c,j}
  obtain ⟨f,T⟩ := R.respond A (by
    intro z m
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [dr.trans rl, rl, al, pc.trans_lt cl, D.first.lt.trans (D.second.lt.trans cl),
      D.second.lt.trans cl, cl, jl])
  have P : PosCopy r r A f := ⟨T.mono,T.fix,T.bound,T.keep⟩
  have dA : d ∈ A := by simp [A]
  have rA : r ∈ A := by simp [A]
  have aA : a ∈ A := by simp [A]
  have wA : w ∈ A := by simp [A]
  have kA : k ∈ A := by simp [A]
  have cA : c ∈ A := by simp [A]
  have jA : j ∈ A := by simp [A]
  have fd := P.fix _ dA dr
  have df := fd.symm.trans_lt (P.mono _ dA _ rA dr)
  obtain ⟨b,u,br,ru,I,Z⟩ := C _ df (P.bound _ rA)
  have Rj : Reach (f r) (f j) :=
    P.keep 0 _ _ (R.lower ((D.above.trans D.roof_lt).trans cj).le jl.le) (fun _ _ => ⟨rA,jA⟩)
  have Y := (P.mono _ cA _ jA cj).trans_le (Z df ru Rj)
  have ga := P.mono _ rA _ aA D.above
  have A' := Q.map P dA aA (by simp [A])
  rw [fd] at A'
  have M : AnyMotion (o) d (f a) :=
    ⟨_, A'.motion ((botElem_le hreg _).trans_lt U.limit.1) (df.trans ga)⟩
  have V : Reach (f a) (f w) :=
    P.keep 0 _ _ (D.reach.lower D.lt.le (D.first.le.trans D.second.le)) (fun _ _ => ⟨aA,wA⟩)
  have W := (D.longPin.map P aA wA cA).motion
    ((botElem_le hreg _).trans_lt (df.trans ga)) (P.mono _ aA _ wA D.lt)
  have K := I (br.trans ga.le) M V W Y
  exact K.2 (P.mono _ wA _ kA D.first.lt) (P.mono _ kA _ cA D.second.lt)


/-- Holding the limit above its original value suffices to protect the first
interior root. This test fits under the roof even in the nested case. -/
theorem InteriorRoof.relative (D : InteriorRoof (o) d r a w k c t δ)
    (U : QuietObstruction q d t δ) (dr : d < r) : BlockThrough d r a c := by
  classical
  obtain ⟨p,pc,Q⟩ := D.base_pin hreg U
  let A : Finset Ω := {d,r,a,p,w,k,c}
  have da := dr.trans D.above
  refine ⟨A,?_,?_⟩
  · intro z m
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(da.trans D.roof_lt).le,(D.above.trans D.roof_lt).le,D.roof_lt.le,pc,
      D.first.le.trans D.second.le,D.second.le,le_rfl]
  intro F S s f P fd fr
  have dF : d ∈ F := S (by simp [A])
  have rF : r ∈ F := S (by simp [A])
  have aF : a ∈ F := S (by simp [A])
  have wF : w ∈ F := S (by simp [A])
  have kF : k ∈ F := S (by simp [A])
  have cF : c ∈ F := S (by simp [A])
  have rfa := fr.trans_lt (P.mono _ rF _ aF D.above)
  have df := dr.trans rfa
  have Z := Q.map P dF aF (S (by simp [A]))
  rw [fd] at Z
  have M : AnyMotion (o) d (f a) := ⟨_, Z.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  by_contra! fa
  have Y : Reach (f a) (f c) := P.keep 0 _ _ D.reach (fun _ _ => ⟨aF,cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (D.roof_lt.le.trans D.bound))) Y)
  have X := D.longPin.map P aF wF cF
  have W := P.mono _ aF _ wF D.lt
  have H := source_row_forces_pin_step hreg U X df.le W V
    (D.rows _ rfa.le fa (no_step_of_reach X.reach W) M)
  exact H.2 (P.mono _ wF _ kF D.first.lt) (P.mono _ kF _ cF D.second.lt)

/-- Within the interval the limit is the only possible source reaching past
the roof. -/
theorem InteriorRoof.local_seal (D : InteriorRoof (o) d r a w k c t δ)
    (U : QuietObstruction q d t δ) (dr : d < r) : SealedInterior r a w k c t := by
  classical
  refine ⟨D.above,D.lt,D.first,D.second,D.pin,D.longPin,D.reach,D.bound,?_,?_⟩
  · obtain ⟨A,L,T⟩ := D.relative hreg U dr
    refine ⟨insert d A,?_,?_⟩
    · intro z m
      rcases Finset.mem_insert.mp m with rfl | m
      exacts [(dr.trans (D.above.trans D.roof_lt)).le, L _ m]
    intro F S s f P fr _
    have P' : PosCopy s d F f := ⟨P.mono,fun _ m h => P.fix _ m (h.trans dr),P.bound,P.keep⟩
    exact T _ ((Finset.subset_insert _ _).trans S) _ _ P' (P.fix _ (S (by simp)) dr) fr.ge
  intro z za
  obtain ⟨b,h,B⟩ := D.interior.origins _ (max_lt za D.above)
  exact ⟨b,(le_max_left _ _).trans_lt h,(le_max_right _ _).trans_lt h,B.lt,B.pin⟩

theorem InteriorRoof.immediate (D : InteriorRoof (o) d r a w k c t δ)
    (U : QuietObstruction q d t δ) (dr : d < r) : ImmediateBetween (o) d r c :=
  immediate_from_seal hreg U D.above D.rows D.active.choose_spec.1 (D.local_seal hreg U dr)

/-- A single additional relative test also protects the roof itself. -/
theorem InteriorRoof.relative_roof (D : InteriorRoof (o) d r a w k c t δ)
    (U : QuietObstruction q d t δ) (dr : d < r) : BlockThrough d r c c := by
  classical
  obtain ⟨p,pc,Q⟩ := D.base_pin hreg U
  obtain ⟨A,L,T⟩ := D.relative hreg U dr
  let B : Finset Ω := {d,a,p,w,k,c}
  have da := dr.trans D.above
  refine ⟨B ∪ A,?_,?_⟩
  · intro z m
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m
    exacts [(da.trans D.roof_lt).le,D.roof_lt.le,pc,D.first.le.trans D.second.le,D.second.le,
      le_rfl,L _ m]
  intro F S s f P fd fr
  have dF : d ∈ F := S (by simp [B])
  have aF : a ∈ F := S (by simp [B])
  have wF : w ∈ F := S (by simp [B])
  have kF : k ∈ F := S (by simp [B])
  have cF : c ∈ F := S (by simp [B])
  have fa := T _ (Finset.subset_union_right.trans S) _ _ P fd fr
  have Z := Q.map P dF aF (S (by simp [B]))
  rw [fd] at Z
  have M : AnyMotion (o) d (f a) :=
    ⟨_, Z.motion ((botElem_le hreg _).trans_lt U.limit.1) (da.trans_le fa)⟩
  by_contra! fc
  have H := D.longPin.map P aF wF cF
  have W := H.motion ((botElem_le hreg _).trans_lt (da.trans_le fa)) (P.mono _ aF _ wF D.lt)
  have I := D.immediate hreg U dr (D.above.le.trans fa) M H.reach W fc
  exact I.2 (P.mono _ wF _ kF D.first.lt) (P.mono _ kF _ cF D.second.lt)


theorem BlockThrough.compose (H : BlockThrough d r j l) (G : BlockThrough d v r l) :
    BlockThrough d v j l := by
  classical
  obtain ⟨A,L,X⟩ := H
  obtain ⟨B,M,Y⟩ := G
  refine ⟨A ∪ B,fun _ m => (Finset.mem_union.mp m).elim (L _) (M _),?_⟩
  intro F I s f P fd fv
  exact X _ (Finset.subset_union_left.trans I) _ _ P fd
    (Y _ (Finset.subset_union_right.trans I) _ _ P fd fv)

/-- All the assumptions used in the finite extension. A cofinal cover is
enough once the finite distance is known. -/
structure RoofBand (z₀ d r a w k c l t δ : Ω) : Prop where
  below : ProtectedBelow z₀ d r t δ
  cofinal : CofinalCover z₀ d r
  pin : ∃ b, b < r ∧ PinInterval d b
  roof : InteriorRoof z₀ d r a w k c t δ
  reach : Reach r l
  bound : l ≤ t
  past : c < l
  tail : FiniteLayer c l
  active : AnyMotion z₀ d r

theorem RoofBand.longer (B : RoofBand z₀ d r a w k c l t δ) : r < l :=
  B.roof.above.trans (B.roof.roof_lt.trans B.past)

structure NestedRoof (z₀ d r a w k c l t δ : Ω) : Prop extends RoofBand z₀ d r a w k c l t δ where
  top : SourceGeometry z₀ d d r t δ l
  noAge : ∀ z, l < z → ¬Age d r z

theorem gap_nested_roof (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxCover (o) d r t δ ∧ c ⋖ l ∧ NestedRoof (o) d r a w k c l t δ := by
  obtain ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,cl,M,_⟩ := gap_nested_interior hreg Gap
  have K := X.cover.exact hreg U X.below.low D G.top.1 cl
  exact ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,K,⟨X.below,X.cover.cofinal,X.pin,D,G.top.1,G.bound,
    cl,(FiniteLayer.base _).next K,M⟩,G,N⟩

namespace RoofBand
variable (B : RoofBand (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ)
include B

theorem before_tail (vl : v ≤ l) (H : ReachCofinal v v) : v ≤ c := by
  by_contra! cv
  obtain ⟨n,Z⟩ := B.tail.lower cv.le vl
  cases n with
  | zero => exact cv.ne (iterSucc_zero.mp Z)
  | succ n =>
    obtain ⟨u,_,K⟩ := Z
    exact H.no_step ⟨u,K⟩

include U
theorem local_closed (rv : r < v) (vc : v ≤ c) (R : Reach v j) : j ≤ c := by
  have T := B.roof.local_seal hreg U B.below.low
  exact T.test.isolates T.low T.reach rv vc R

theorem cover : CofinalCover (o) d l := by
  intro v dv vl L
  rcases lt_trichotomy v r with vr | rfl | rv
  · exact B.cofinal _ dv vr L
  · exact (B.below.no_cofinal L).elim
  exact ⟨r,c,rv.le,B.roof.immediate hreg U B.below.low,
    fun _ => B.local_closed hreg U rv (B.before_tail hreg vl.le L)⟩

theorem cover_next (K : l ⋖ j) : CofinalCover (o) d j := by
  intro u du uj H
  exact B.cover hreg U _ du ((B.before_tail hreg (K.le_of_lt uj) H).trans_lt B.past) H

theorem parent (K : c ⋖ j) (jl : j ≤ l) : ReachParent r j := by
  have rj := B.roof.above.trans (B.roof.roof_lt.trans K.lt)
  exact ⟨rj, B.reach.lower rj.le jl, fun _ rv vj R =>
    K.lt.not_ge (B.local_closed hreg U rv (K.le_of_lt vj) R)⟩

end RoofBand

namespace NestedRoof
variable (B : NestedRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ)
include B

theorem closed (dv : d < v) (vl : v ≤ l) (R : Reach v j) : j ≤ l := by
  rcases lt_or_ge v r with vr | rv
  · exact (B.below.closed dv vr R).le.trans B.top.longer.le
  exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower rv vl) R)

include U
theorem roof_test : BlockThrough d d c l :=
  ((B.roof.relative_roof hreg U B.below.low).enlarge B.past.le).compose
    (blockThrough_of_protected_limit hreg B.below B.top.top.1 B.noAge)

theorem level : ActiveLevel (o) d l := by
  obtain ⟨b,br,Q⟩ := B.pin
  have R := (U.limit.reach hreg U.lt.le).2.lower
    (B.below.low.trans B.top.longer).le B.top.bound
  exact (B.cover hreg U).active hreg Q (br.trans B.top.longer) R le_rfl
    ((B.roof_test hreg U).finite B.tail le_rfl)

end NestedRoof

#print axioms gap_nested_roof
#print axioms InteriorRoof.local_seal
#print axioms NestedRoof.level
#print axioms RoofBand.cover_next

end LogicUnity.CrossRepo.JointPinsClosure
