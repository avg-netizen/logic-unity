import LogicUnity.CrossRepo.DotJointPinsReachLimitStampWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitStrongAnchorCore
import LogicUnity.CrossRepo.DotJointPinsReachLimitSourceStamp
import LogicUnity.CrossRepo.JointPinsClosureInputTest

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitStampFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitStampWindow DotJointPinsReachLimitStrongAnchorCore
open DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitSourceStamp
open DotJointPinsReachLimitLocalCover DotJointPinsReachLimitClosure DotJointPinsReachLimitWindow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ p j b a k r : Ω}

theorem pin_stamp_as_relative (T : PinStamp b a k) : RelativeStamp b r a k := by
  obtain ⟨F,L,H⟩ := T
  exact ⟨F,L,fun {_ _ _ _} I P B _ => H I P B⟩

/-- A first missing interior row is incompatible with a fixed
stamp at even one of its cofinal proper origins. -/
theorem interior_is_bad_fixed_stamp
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ)
    (I : InteriorE d a t δ) (Pin : PinnedFrom d b a) (K : a ⋖ k) :
    ¬PinStamp b a k := by
  intro St
  obtain ⟨n,x,y,i,w,u,e,s,R,B,V,AW,W,Ku,KY,P,RK,Md,Marks,Y,N⟩ := I.witness
  have Mk := cofinal_mark_of_one_fixed_origin_stamp hreg U M I.reachLimit Pin K
    ((le_of_not_gt (K.2 AW)).trans W) St Earlier Rows e V s R B Md Marks
  exact N _ le_rfl AW Mk

/-- Only a fixed-origin stamp remains: a stage gap produces a genuine
pin, below the first quiet window, for which that test fails. -/
theorem gap_has_failed_fixed_origin_stamp (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      ∃ b a k, a < j ∧ AnyMotion (o) d b ∧ PinnedFrom d b a ∧ a ⋖ k ∧ ¬PinStamp b a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,Fail⟩ :=
    gap_interior_or_strong_anchor_or_fixed_stamp hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  by_contra No
  have St (b a k : Ω) (V : a < j) (A : AnyMotion (o) d b)
      (Pin : PinnedFrom d b a) (K : a ⋖ k) : PinStamp b a k :=
    of_not_not fun N => No ⟨b,a,k,V,A,Pin,K,N⟩
  have NoInterior :
      ¬ ∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ := by
    rintro ⟨a,V,A,I,Rows⟩
    obtain ⟨b,_,Pin⟩ := I.origins _ A.choose_spec.1
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
    exact interior_is_bad_fixed_stamp hreg U A (fun _ h => E _ (h.trans V)) Rows I Pin K
      (St _ _ _ V (Pin.above hreg A) Pin K)
  have RS (a : Ω) (V : a < j) (N : ¬Step a) (A : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => NoInterior (missing_row_has_first_interior hreg U B E ⟨a,V,N,A,F⟩)
  have Anch : StrongAnchors (o) d p j := by
    apply strong_anchors_from_fixed_stamps_and_cofinal_ancestry hreg U P M B E RS
    · intro c r v PV CJ RV VC NC A b Pin Max k K
      exact pin_stamp_as_relative (St _ _ _ (VC.trans_le CJ) (Pin.above hreg A) Pin K)
    intro c r v PV CJ RV VC A Q
    by_cases H : ∃ m < v, ∀ a, PinnedFrom d a v → a ≤ m
    · exact .inl H
    have P : IncomingPin d v := by
      by_contra F
      exact H ⟨d,A.choose_spec.1,fun a P => (F ⟨a,P⟩).elim⟩
    obtain ⟨b,Pin⟩ := P
    exact .inr ⟨b,Pin,fun k K => pin_stamp_as_relative
      (St _ _ _ (VC.trans_le CJ) (Pin.above hreg A) Pin K)⟩
  have Sup : RemoteStampSupply d p j := by
    intro c r PV CJ PR k K
    obtain ⟨b,BP,Pin⟩ := PV.site.resolve_left PR.ne'
    exact ⟨b,BP,Pin,pin_stamp_as_relative
      (St _ _ _ (PV.high.trans_le CJ) (Pin.start hreg M BP PV.low) Pin K)⟩
  exact Fail.elim NoInterior (fun R => R.elim (fun H => H Anch) (fun H => H Sup))

include hreg in
theorem fixed_stamp_from_last_and_earlier
    (K : a ⋖ k) (P : DirectPin b a k) (BA : b < a) (Last : LastAt b a)
    (Old : ∀ w l, b < w → w < a → w ⋖ l → DirectPin b w l → PinStamp b w l) :
    PinStamp b a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases N : ∃ w l, b < w ∧ w < a ∧ DirectPin b w l
  · obtain ⟨w,l,B,W,X⟩ := N
    obtain ⟨z,u,BZ,ZA,PZ,Max⟩ := Last _ _ B W X
    obtain ⟨s,Sz⟩ := exists_covBy_of_noMaxOrder z
    obtain ⟨F,FL,FT⟩ := Old _ _ BZ ZA Sz (PZ.pull (reach_refl _) BZ Sz)
    let G := {b,z,a,k} ∪ F
    refine ⟨G,?_,?_⟩
    · intro x m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [BA.le.trans K.le,ZA.le.trans K.le,K.le,le_rfl,
        (FL _ m).trans ((le_of_not_gt (Sz.2 ZA)).trans K.le)]
    intro G₀ s r f I Pos Fb
    apply le_of_not_gt
    intro Fa
    have fz := FT (Finset.subset_union_right.trans I) Pos Fb
    have bF : b ∈ G₀ := I (by simp [G])
    have aF : a ∈ G₀ := I (by simp [G])
    have Pf := P.map Pos bF aF (I (by simp [G]))
    have Bf := Fb.symm.trans_lt (Pos.mono _ bF _ aF BA)
    have GZ := fz.trans_lt (Pos.mono _ (I (by simp [G])) _ aF ZA)
    exact GZ.not_ge (Max _ _ Bf Fa (Fb ▸ Pf))
  let G : Finset Ω := {b,a,k}
  refine ⟨G,?_,?_⟩
  · intro x m
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [BA.le.trans K.le,K.le,le_rfl]
  intro G₀ s r f I Pos Fb
  apply le_of_not_gt
  intro Fa
  have bF : b ∈ G₀ := I (by simp [G])
  have aF : a ∈ G₀ := I (by simp [G])
  have Pf := P.map Pos bF aF (I (by simp [G]))
  have Bf := Fb.symm.trans_lt (Pos.mono _ bF _ aF BA)
  exact N ⟨_,_,Bf,Fa,Fb ▸ Pf⟩

/-- At the first failed fixed stamp for one live origin, the
earlier non-step input targets are genuinely cofinal. -/
theorem first_bad_fixed_stamp_has_cofinal_inputs
    (U : QuietObstruction q d t δ) (J : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (A : a < j) (Pin : PinnedFrom d b a) (K : a ⋖ k)
    (Bad : ¬PinStamp b a k)
    (Old : ∀ w l, b < w → w < a → w ⋖ l → DirectPin b w l → PinStamp b w l) :
    LimitInputs b a := by
  classical
  have P := Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K
  have T : InputLimit b a := by
    by_contra N
    exact Bad (fixed_stamp_from_last_and_earlier hreg K P Pin.lt
      (pin_family_last hreg U J B M A.le N) Old)
  by_contra N
  have Next := QuietObstruction.next hreg U (Pin.active hreg M) (A.le.trans B) T.no_step K
  exact Bad (T.stamp hreg K P Next N Old)

theorem gap_has_first_cofinal_nonstep_input_limit (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      ∃ b a k, a < j ∧ AnyMotion (o) d b ∧ PinnedFrom d b a ∧ a ⋖ k ∧
        LimitInputs b a ∧ ¬PinStamp b a k ∧
        ∀ u < a, ∀ b k, AnyMotion (o) d b → PinnedFrom d b u → u ⋖ k → PinStamp b u k := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,b,a,k,A,Mb,Pin,K,Bad⟩ :=
    gap_has_failed_fixed_origin_stamp hreg Gap
  let BadEnds := {a | a < j ∧ ∃ b k, AnyMotion (o) d b ∧ PinnedFrom d b a ∧ a ⋖ k ∧ ¬PinStamp b a k}
  obtain ⟨a,⟨A,b,k,Mb,Pin,K,Bad⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    BadEnds ⟨a,A,b,k,Mb,Pin,K,Bad⟩
  have Prior (u) (h : u < a) (b k) (M : AnyMotion (o) d b) (Pin : PinnedFrom d b u) (K : u ⋖ k) :
      PinStamp b u k :=
    of_not_not fun F => Min _ ⟨h.trans A,b,k,M,Pin,K,F⟩ h
  have Limit := first_bad_fixed_stamp_has_cofinal_inputs hreg U E B Mb A Pin K Bad
    (fun w l g h P K => Prior _ h _ _ Mb ⟨Mb.choose_spec.1,g,_,K⟩ P)
  exact ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,b,a,k,A,Mb,Pin,K,Limit,Bad,Prior⟩

#print axioms gap_has_failed_fixed_origin_stamp
#print axioms first_bad_fixed_stamp_has_cofinal_inputs
#print axioms gap_has_first_cofinal_nonstep_input_limit
end LogicUnity.CrossRepo.DotJointPinsReachLimitStampFrontier
