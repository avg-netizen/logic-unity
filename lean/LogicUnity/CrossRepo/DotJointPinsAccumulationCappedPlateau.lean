import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateau

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationCappedPlateauTransfer DotJointPinsAccumulationCappedWindowBad
open DotJointPinsAccumulationCappedWindow DotJointPinsAccumulationCappedLimit
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
include hreg
variable {q d t δ r a h c v w : Ω}



/-- A same-horizon chain cannot disappear into its horizon. Its accumulation
point retains every earlier plain row and has no proper incoming pin. This
describes the actual limit case that a transfinite argument would need. -/
theorem capped_frame_limit (da : d < a) (gd : o < d) (ah : a ≤ h)
    (C : ∀ z < a, ∃ r, z < r ∧ r < a ∧
      IsGreatest {v | Reach r v} h ∧ AnyMotion (o) d r ∧
      CappedAncestor d r c t δ ∧ CappedPrior d r c t δ) :
    a < h ∧ IsGreatest {v | Reach a v} h ∧ ReachCofinal a a ∧
      AnyMotion (o) d a ∧ CappedPrior d a c t δ ∧ ¬IncomingPin d a := by
  have CF : ReachCofinal a h := fun z hz => by
    obtain ⟨r, Z, A, T, _⟩ := C z hz
    exact ⟨r,Z,A,T.1⟩
  have CA : ReachCofinal a a := fun z hz => by
    obtain ⟨r, Z, A, T⟩ := CF z hz
    exact ⟨r,Z,A,T.lower A.le ah⟩
  obtain ⟨r, _, ra, T, _⟩ := C d da
  have Rra : Reach r a := (show Reach r h from T.1).lower ra.le ah
  have Top : IsGreatest {v | Reach a v} h :=
    ⟨CF.closed hreg da ah, fun _ R => T.2 (reach_trans Rra R)⟩
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have M : AnyMotion (o) d a := ⟨k,motion_at_sup hreg gd da K (fun z hz => by
    obtain ⟨v,Z,A,Q,Mv,_⟩ := C z hz
    exact ⟨v,Z,(show Reach v h from Q.1).lower A.le ah,Mv⟩)⟩
  refine ⟨CA.below_max hreg ra Rra T,Top,CA,M,?_,?_⟩
  · intro b db ba R
    obtain ⟨v,B,A,TopV,_,_,Pr⟩ := C b ba
    exact Pr _ db B (R.lower B.le A.le)
  · rintro ⟨b,P⟩
    obtain ⟨v,B,A,TopV,_,An,_⟩ := C b P.lt
    exact An.no_incoming ⟨_,P.trim hreg B ((show Reach v h from TopV.1).lower A.le ah)⟩

/-- A bad shell cannot continue forever by merely changing its ordinary
root. At the least remaining horizon the full set of covered continuations
has a supremum, where there must be a real outgoing pin. -/
theorem bad_capped_window_forces_pin (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    {r₀ h₀ : Ω} (F : BadCappedWindow hreg q d t δ r₀ h₀ c) :
    ∃ r a h w k, h ≤ h₀ ∧ d < r ∧ r < a ∧ a < w ∧ w < h ∧
      w ⋖ k ∧ k < δ ∧ DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ CappedPrior d a c t δ ∧ ¬IncomingPin d a ∧
      CappedBefore d a c δ ∧ CappedOutside d a h c δ ∧ CappedSegments d r a h c δ ∧ BadCappedWindow hreg q d t δ r h c := by
  classical
  let Horizons := {h | ∃ r, BadCappedWindow hreg q d t δ r h c}
  obtain ⟨h,⟨r,R⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min Horizons ⟨h₀,r₀,F⟩
  have hh := le_of_not_gt (Min h₀ ⟨r₀,F⟩)
  let Path := {u | r ≤ u ∧ BadCappedWindow hreg q d t δ u h c ∧ CappedSegments d r u h c δ}
  have Base : r ∈ Path :=
    ⟨le_rfl,R,fun _ rv vr => (vr.not_ge rv).elim⟩
  have Next (u : Ω) (A : u ∈ Path) : ∃ s, u < s ∧ s ∈ Path ∧ ¬ReachCofinal s s := by
    obtain ⟨s,l,us,lh,S,P,NC⟩ := bad_capped_window_next hreg U J A.2.1
    have E := lh.eq_or_lt.resolve_right (Min _ ⟨s,S⟩)
    subst l
    refine ⟨s,us,⟨A.1.trans us.le,S,?_⟩,NC⟩
    intro v rv vs
    rcases lt_or_ge v u with vu | uv
    · obtain ⟨b,c,bv,vc,cu,Pc,Tc⟩ := A.2.2 v rv vu
      exact ⟨b,c,bv,vc,cu.trans us.le,Pc,Tc⟩
    exact ⟨u,s,uv,vs,le_rfl,P,A.2.1.shell.top⟩
  obtain ⟨a,Upper,Least⟩ := (@wellFounded_lt Ω _ _).has_min
    {b | ∀ u ∈ Path, u ≤ b} ⟨h,fun u H => H.2.1.shell.longer.le⟩
  have ah : a ≤ h := le_of_not_gt (Least h (fun u H => H.2.1.shell.longer.le))
  have Below (u : Ω) (H : u ∈ Path) : u < a := by
    obtain ⟨s,us,S,_⟩ := Next u H
    exact us.trans_le (Upper s S)
  have ra := Below r Base
  have da := R.low.trans ra
  have Later (z : Ω) (za : z < a) : ∃ s, z < s ∧ s ∈ Path := by
    by_contra! N
    exact Least z (fun s S => le_of_not_gt (fun L => N s L S)) za
  have Cof (z : Ω) (za : z < a) : ∃ s, z < s ∧ s < a ∧ s ∈ Path ∧ ¬ReachCofinal s s := by
    obtain ⟨u,zu,U'⟩ := Later z za
    obtain ⟨s,us,S,NC⟩ := Next u U'
    exact ⟨s,zu.trans us,Below s S,S,NC⟩
  have C (z : Ω) (za : z < a) : ∃ s, z < s ∧ s < a ∧
      IsGreatest {v | Reach s v} h ∧ AnyMotion (o) d s ∧
      CappedAncestor d s c t δ ∧ CappedPrior d s c t δ := by
    obtain ⟨s,zs,sa,F',_⟩ := Cof z za
    have FS := F'.2.1
    exact ⟨s,zs,sa,FS.shell.top,FS.moves,FS.anchor,FS.prior⟩
  have gd := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨AH,Top,CA,M,Pr,NP⟩ := capped_frame_limit hreg da gd ah C
  have ht := R.shell.bound
  have B : CappedBefore d a c δ := by
    intro n i x y e V ay Md si dx xa yc
    obtain ⟨s,xs,sa,F',_⟩ := Cof (x i) xa
    exact F'.2.1.before e V (sa.trans ay) Md si dx xs yc
  have O : CappedOutside d a h c δ := by
    intro n i x y e V si ax xh hy yc Md Fix
    exact R.outside e V si (ra.le.trans ax) xh hy yc Md Fix
  have Seg : CappedSegments d r a h c δ := by
    intro v rv va
    obtain ⟨s,vs,sa,F',_⟩ := Cof v va
    obtain ⟨b,c,bv,vc,cs,P,T⟩ := F'.2.2 v rv vs
    exact ⟨b,c,bv,vc,cs.trans sa.le,P,T⟩
  have Good (z : Ω) (za : z < a) : ∃ b, z < b ∧ b < a ∧ Reach b a ∧
      ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
    obtain ⟨s,zs,sa,F',N⟩ := Cof z za
    have FS := F'.2.1
    exact ⟨s,zs,sa,(show Reach s h from FS.shell.top.1).lower sa.le ah,N,FS.anchor.no_incoming⟩
  have Pin : ∃ w k, a < w ∧ w < h ∧ w ⋖ k ∧ k < δ ∧ DirectPin a w k := by
    by_contra N
    have Row := (capped_cofinal_row_iff hreg U Top R.cap R.ambient CA M Pr NP Good).mpr N
    have A : CappedAncestor d a c t δ := ⟨Row,NP⟩
    have NoExact (k : Ω) (ak : a < k) : NoLift d a k := by
      obtain ⟨s,rs,sa,F',_⟩ := Cof r ra
      exact no_exact_capped_plateau_lift hreg U rs sa ak (AH.le.trans R.cap.le) R.ambient Pr
        R.moves F'.2.1.moves
    have Bad : ¬CappedShield d a h c t δ :=
      fun G => R.shield_bad (capped_plateau_shield_transfer hreg U R.moves ra AH R.cap R.ambient
        Top Pr NoExact B Seg G)
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
    have Seed := capped_cofinal_seed hreg U AH R.cap R.ambient Top.1 Pr O
      (fun z za => by
        obtain ⟨s,zs,sa,F',_⟩ := Cof z za
        exact ⟨s,zs,sa,F'.2.1.moves⟩) da Row K
    have In : a ∈ Path := ⟨ra.le,⟨da,A,Pr,⟨AH,Top,ht⟩,R.cap,R.ambient,M,O,B,Bad,⟨k,Seed,le_of_not_gt (K.2 AH)⟩⟩,Seg⟩
    exact (lt_irrefl a) (Below a In)
  obtain ⟨w,k,aw,wh,K,W,P⟩ := Pin
  exact ⟨r,a,h,w,k,hh,R.low,ra,aw,wh,K,W,P,Top,CA,M,Pr,NP,B,O,Seg,R⟩


#print axioms capped_frame_limit
#print axioms bad_capped_window_forces_pin
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateau
