import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPinnedAnchorRepair
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitAnchorHorizon DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitPivot
open DotJointPinsReachLimitOriginOrder DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ r j b v c k l : Ω}

include hreg in
theorem pinned_anchor_from_band_repair
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t) (D : d ≤ p)
    (Pivot : SourcePivot d p c r) (CJ : c ≤ j) (RV : r < v) (VC : v < c)
    (M : AnyMotion (o) d v) (Pin : PinnedFrom d b v) (K : v ⋖ k)
    (Top : IsGreatest {z | Reach b z} l) (AncHor : AnchoredBefore d r l j)
    (Earlier : EarlierSourceTests (o) d b t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a → AnchoredBefore d r a j)
    (Stamp : RelativeStamp b r v k) :
    AnchoredBefore d r v j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vJ := VC.trans_le CJ
  have rb := pivot_later_source hreg Pivot Pin RV VC
  have dr := D.trans Pivot.low
  have bd := Pin.low
  have Mb := Pin.above hreg M
  have bl := reach_le (show Reach b l from Top.1)
  have vl := Top.2 Pin.reach
  have lj : l < j := lt_of_not_ge fun g =>
    A.gap _ (Pivot.low.trans_lt rb) (Pin.lt.trans vJ) ((show Reach b l from Top.1).lower (Pin.lt.trans vJ).le g)
  have lt := lj.le.trans B
  have Rk := quiet_outgoing_roof_reached hreg U Pin.cofinal Mb (Pin.lt.le.trans (vJ.le.trans B))
    (Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K) Pin.lt K
  have KL := Top.2 Rk
  obtain ⟨h,H⟩ := exists_covBy_of_noMaxOrder b
  have hv : h < v := (le_of_not_gt (H.2 Pin.lt)).lt_of_ne fun E =>
    QuietObstruction.safe_succ hreg U Mb H (E.le.trans (vJ.le.trans B)) (E.symm ▸ M)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨F,FL,FT⟩ := Stamp
  obtain ⟨Pack,PG⟩ := pivot_band_repair_from_rows hreg Pivot U rb (Pin.lt.trans VC) Mb H
    (hv.le.trans vl) Top.1 lt (Rows _ (Pin.lt.trans vJ) Pin.cofinal.no_step Mb)
    (fun _ h => Rows _ (h.trans (Pin.lt.trans vJ))) Earlier (c:=roof) F (fun _ m => (FL _ m).trans KL)
  let Anc := Pack.test.filter (NeedsPin d b)
  let S := insert b (Pack.guard ∪ Anc)
  have Mk (a) (m : a ∈ S) : AnchoredBefore d r a j := by
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Old _ rb Pin.lt Pin.reach Mb
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨C,A⟩ := Pack.guard_sound _ m
      exact Old _ (PG _ m) (C.le.trans_lt Pin.lt) (reach_trans C.reach Pin.reach) A
    rcases (Finset.mem_filter.mp m).2 with P|⟨rfl,_⟩
    · exact Old _ (pivot_later_source hreg Pivot P rb (Pin.lt.trans VC)) (P.lt.trans Pin.lt)
        (reach_trans P.reach Pin.reach) (P.above hreg Mb)
    exact Old _ rb Pin.lt Pin.reach Mb
  obtain ⟨J,JL,JT⟩ := simultaneous_anchors_before S Mk
  obtain ⟨a,aJ,G,BoundG,GT⟩ := AncHor
  let Test := {o,d,b,h,v,l} ∪ Pack.test
  have Tl (a) (m : a ∈ Test) : a ≤ l := by
    simp only [Test,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,bd.le.trans bl,bl,hv.le.trans vl,vl,le_rfl,
      (Pack.test_range _ m).elim (fun m => (FL _ m).trans KL) (fun L => L.trans (hv.le.trans vl))]
  let A₀ := Test ∪ (J ∪ G)
  have AJ (z) (m : z ∈ A₀) : z < j := by
    simp only [A₀,Finset.mem_union] at m
    rcases m with m|m|m
    exacts [(Tl _ m).trans_lt lj,JL _ m,(BoundG _ m).trans_lt aJ]
  have Non := show A₀.Nonempty from ⟨l,by simp [A₀,Test]⟩
  refine ⟨A₀.max' Non,AJ _ (A₀.max'_mem Non),A₀,fun _ m => A₀.le_max' _ m,?_⟩
  intro G₀ s f I Pos FD FR
  apply le_of_not_gt
  intro FV
  have TG : Test ⊆ G₀ := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ Test := Finset.subset_union_right
  have FP : F ⊆ Test := Pack.contains.trans TP
  have dT : d ∈ Test := by simp [Test]
  have bT : b ∈ Test := by simp [Test]
  have hT : h ∈ Test := by simp [Test]
  have lT : l ∈ Test := by simp [Test]
  have vT : v ∈ Test := by simp [Test]
  have Pos₀ := Pos.restrict TG
  have Mark (z) (m : z ∈ S) := JT (fun _ m => I (by simp [A₀,m])) Pos FD FR z m
  have fB := Mark b (Finset.mem_insert_self _ _)
  have fL := GT (fun _ m => I (by simp [A₀,m])) Pos FD FR
  have fbv := (Pos₀.mono _ bT _ vT Pin.lt).trans FV
  obtain ⟨fEq,Rbv,RiseB⟩ := anchored_origin_keeps_horizon hreg Pin Top Pos₀ bT lT fB fbv.le fL
  have TL (z) (m : z ∈ Test) : f z ≤ l :=
    ((Tl _ m).eq_or_lt.elim (fun e => (congrArg f e).le) (fun e => (Pos₀.mono _ m _ lT e).le)).trans_eq fEq
  have FDv := FD.trans_lt RV
  have DfL : Reach (f d) (f l) := Pos₀.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (bd.le.trans bl) lt) (fun _ _ => ⟨dT,lT⟩)
  have Def : Reach (f d) v := DfL.lower FDv.le (vl.trans_eq fEq.symm)
  obtain ⟨g,Norm,Gd,GB,Same⟩ := normalize_bottom_of_anchor_copy hreg U M vl lt Def FDv
    (fun _ L A R => Rows _ (L.trans vJ) (no_step_of_reach R L) A) Pos₀ (by simp [Test]) dT Tl TL
  have gB := fB.trans_eq (Same _ bd).symm
  have Rg : Reach (g b) v := (Same _ bd).symm ▸ Rbv
  have Rise (L : b < g b) : PinnedFrom d b (g b) :=
    (Same _ bd).symm ▸ RiseB (L.trans_eq (Same _ bd))
  have Fh := le_of_not_gt (H.2 (gB.trans_lt (Norm.mono _ bT _ hT H.lt)))
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ g z :=
    (Mark _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Same _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d b Pack.test g := by
    intro z m Need
    rcases Need with P|⟨rfl,_⟩
    · have H := (Mark _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,.inl P⟩)))).trans_eq (Same _ P.low).symm
      exact ⟨H,raised_ancestors_inherit_pin hreg P gB Rise Norm (TP m) bT⟩
    exact ⟨gB,Rise⟩
  have RI : RowsAtImages (o) d b t δ Pack.test g := by
    intro z m Need
    have dz := Need.elim (fun P => P.low) (fun E => E.1.symm ▸ Pin.low)
    have Fr : g z < v := (Need.elim
      (fun P => (Norm.mono _ (TP m) _ bT P.lt).le)
      (fun E => (congrArg g E.1).le)).trans_lt ((Same _ bd).trans_lt fbv)
    have Rr : Reach (g z) v := Need.elim
      (fun P => reach_trans (Norm.keep _ _ _ P.reach (fun _ _ => ⟨TP m,bT⟩)) Rg)
      (fun E => E.1.symm ▸ Rg)
    have Fd := dz.trans_le (OM _ m Need).1
    exact Rows _ (Fr.trans vJ) (no_step_of_reach Rr Fr)
      ((ChainActive.before hreg (.inr M) Rr Fd.le).resolve_left Fd.ne')
  let f' := restoreThrough h g
  have GPos : PosCopy s d F f' := by
    refine ⟨fun _ m _ n L => restore_order Norm.mono hT Fh _ (FP m) _ (FP n) L,
      fun _ _ L => if_pos (L.le.trans (bd.le.trans H.le)),?_,?_⟩
    · intro z m
      rcases le_or_gt z h with L|L
      · exact (show f' z = z from if_pos L).trans_lt (L.trans_lt (Fh.trans_lt (Norm.bound _ hT)))
      exact (show f' z = g z from if_neg L.not_ge).trans_lt (Norm.bound _ (FP m))
    intro n x y e On
    exact Pack.preserve (Norm.restrict TP) (fun _ m => GB _ (TP m)) Gd Guard OM RI e On
      (((FL _ (On _ le_rfl).2).trans KL).trans_lt Kroof.lt)
  have L := FT (Finset.Subset.refl _) GPos (show f' b = b from if_pos H.le)
    (show r ≤ f' r from (if_pos (rb.le.trans H.le) : f' r = r).ge)
  have E : f' v = f v := (show f' v = g v from if_neg hv.not_ge).trans (Same _ M.choose_spec.1)
  exact FV.not_ge (L.trans_eq E)

#print axioms pinned_anchor_from_band_repair
end LogicUnity.CrossRepo.DotJointPinsReachLimitPinnedAnchorRepair
