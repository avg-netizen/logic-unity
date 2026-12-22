import LogicUnity.CrossRepo.DotJointPinsReachLimitHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitStamp
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitRebase DotJointPinsReachLimitMark
open DotJointPinsReachLimitSource DotJointPinsReachLimitHorizon
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k l p v : Ω}

/-- Past a chosen shared-horizon start, earlier children give two
simultaneous tests: preserve v, and preserve the full horizon. -/
theorem spine_child_tests (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ)
    (B : j ≤ t) (PB : b ≤ p) (PV : p < v) (V : v < j)
    (R : Reach p j) (Rv : Reach v j)
    (Top : IsGreatest {z | Reach p z} l) (JL : Reach j l) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s b F f →
      f b = b → p ≤ f p → v ≤ f v ∧ l ≤ f l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have bv := PB.trans_lt PV
  obtain ⟨u,L,_,C⟩ := earlier_child_on_spine hreg D U J B bv V Rv
  have Rp : Reach p v := R.lower PV.le V.le
  have Eq : L = l := (Top.2 (reach_trans Rp C.top.1)).antisymm (C.top.2 (reach_trans Rv JL))
  subst L
  obtain ⟨P,_,N⟩ := D.between hreg bv V Rv
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have kj : k ≤ j := le_of_not_gt (K.2 V)
  have kl := kj.trans (reach_le JL)
  let Frame : ClearFrame (o) d j t δ := ⟨D.earlier,D.earlier.nodes hreg U J B,B⟩
  have S := Frame.stamp hreg U (D.start hreg) PB PV V P K kl
    (fun a h ha _ _ G => Top.2 (reach_trans (R.lower h.le (ha.trans V.le)) G))
  have S' := C.row.twin hreg U (D.start hreg) P K kl C.top.1 C.bound T (D.earlier.lower V.le) N
  obtain ⟨A,AL,AT⟩ := S
  obtain ⟨F,FL,FT⟩ := twin_horizon_mark hreg U S' C.top
  refine ⟨A ∪ F,fun _ m => (Finset.mem_union.mp m).elim (AL _) (FL _),?_⟩
  intro G s f I P' Fb Fp
  have Fv := AT (Finset.subset_union_left.trans I) P' Fb Fp
  exact ⟨Fv,FT (Finset.subset_union_right.trans I) P' Fb Fv⟩

/-- Every lowering at the common horizon has to land on the same
reach spine. One genuine outgoing pin makes such lowering impossible. -/
theorem outgoing_pin_gives_full_stamp (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ)
    (B : j ≤ t) (PB : b ≤ p) (PJ : p < j)
    (R : Reach p j) (Top : IsGreatest {z | Reach p z} l) (JL : Reach j l)
    (Y : DirectPin j w k) (K : w ⋖ k) (H : j < w) :
    LocalStamp b p j l := by
  classical
  have kl := Top.2 (reach_trans R (outgoing_roof_reached hreg D U B Y K H))
  obtain ⟨v,PV,V,Rv⟩ := D.cofinal _ PJ
  obtain ⟨A,AL,AT⟩ := spine_child_tests hreg D U J T B PB PV V R Rv Top JL
  let G := {v,j,l,w,k} ∪ A
  refine ⟨G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [V.le.trans (reach_le JL),reach_le JL,le_rfl,K.le.trans kl,kl,AL _ m]
  intro F s f I P Fb Fp
  obtain ⟨Fv,Fl⟩ := AT (Finset.subset_union_right.trans I) P Fb Fp
  have vf : v ∈ F := I (by simp [G])
  have jf : j ∈ F := I (by simp [G])
  have lf : l ∈ F := I (by simp [G])
  have wf : w ∈ F := I (by simp [G])
  have kf : k ∈ F := I (by simp [G])
  apply le_of_not_gt
  intro FJ
  have H₁ := (PB.trans_lt PV).trans_le Fv |>.trans (P.mono _ vf _ jf V)
  have R' : Reach (f j) (f l) := P.keep _ _ _ JL (fun _ _ => ⟨jf,lf⟩)
  have Rj := R'.lower FJ.le ((reach_le JL).trans Fl)
  have T' := (Y.map P jf wf kf).cofinal (P.mono _ jf _ wf H)
  exact (D.between hreg H₁ FJ Rj).2.2 T'

/-- This exact alternative no longer assumes clear limits after j.
With no outgoing pin, all escaping rows at j must retain the original b. -/
theorem quiet_source_or_inherited_escape (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ)
    (H : ∀ w k, j < w → w ⋖ k → ¬DirectPin j w k)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨ OriginalEscape d b n x y i := by
  rcases (pinned_limit_source_row hreg D U J T e V s (reach_le R) B R M) with Y|Y
  · exact .inl Y
  obtain ⟨a,A,P,N⟩ := Y.unmarked
  rcases A.eq_or_lt with rfl|A
  · exact (H _ (y n) P.lt Y.step (P.pin.choose_spec.pull (reach_refl _) P.lt Y.step)).elim
  have Q := P.trim hreg A R
  obtain rfl := D.earlier.unique hreg le_rfl D.active D.pin Q
  exact .inr ⟨Y.step,P,N⟩

#print axioms spine_child_tests
#print axioms outgoing_pin_gives_full_stamp
#print axioms quiet_source_or_inherited_escape

end LogicUnity.CrossRepo.DotJointPinsReachLimitStamp

