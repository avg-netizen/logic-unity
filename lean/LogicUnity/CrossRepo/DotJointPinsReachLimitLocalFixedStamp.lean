import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed
open DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitLocalOriginCap
open DotJointPinsReachLimitNormalizeStop DotJointPinsReachLimitOriginOrder
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j b r k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem normalize_equal_bottom {Q : Finset Ω} {s : Ω} {f : Ω → Ω}
    (Pos : PosCopy s d Q f) (X : f d = d) : PosCopy s d Q (restoreThrough d f) := by
  classical
  have E (z) (m : z ∈ Q) : restoreThrough d f z = f z := by
    rcases le_or_gt z d with L|L
    · rcases L.eq_or_lt with e|e
      · subst z
        exact (if_pos le_rfl).trans X.symm
      exact (if_pos e.le).trans (Pos.fix _ m e).symm
    exact if_neg L.not_ge
  exact ⟨fun _ m _ n h => (E _ m).trans_lt ((Pos.mono _ m _ n h).trans_eq (E _ n).symm),
    fun _ _ h => if_pos h.le,fun _ m => (E _ m).trans_lt (Pos.bound _ m),
    fun n x y e On => (Pos.keep _ _ _ e On).congr
      (fun _ r => (E _ (On _ r).1).symm) (fun _ r => (E _ (On _ r).2).symm)⟩

/-- The fixed-origin stamp yields the pivot test on local responders,
without any bound on the number or height of the earlier origins. -/
theorem pivot_local_marker_of_fixed_stamp
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p < r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (K : r ⋖ k) (KY : k ≤ y i) (Stamp : RelativeStamp b p r k)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    LocalMarker d r n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rJ := Rx.trans_lt Xj
  have Rpr := A.reach.lower Pr.le rJ.le
  have Mb := Pin.start hreg D BP Pr.le
  have Mr := Pin.active hreg Mb
  have dr := Pin.low.trans Pin.lt
  have Rb := reach_trans (Pin.reach.lower BP Pr.le) R
  have bY := reach_le Rb
  have dY := Pin.low.le.trans bY
  have CY := e.shape.right _ _ s le_rfl
  have DReach := (U.limit.reach hreg U.lt.le).2.lower dY Y
  have BP' : Compatible d b p := by
    rcases BP.eq_or_lt with rfl|H
    · exact Compatible.refl _ _
    exact Compatible.origin hreg (Pin.trim hreg H Rpr)
  obtain ⟨h,H⟩ := exists_covBy_of_noMaxOrder b
  have hr : h < r := (le_of_not_gt (H.2 Pin.lt)).lt_of_ne (fun z =>
    QuietObstruction.safe_succ hreg U Mb H (z.le.trans (rJ.le.trans B)) (z.symm ▸ Mr))
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder (y i)
  obtain ⟨F,FL,FT⟩ := Stamp
  obtain ⟨Pack⟩ := repair_from_nonstep_rows hreg U Mb H (hr.le.trans (K.le.trans KY)) Rb Y
    (Rows _ (Pin.lt.trans rJ) Pin.cofinal.no_step Mb)
    (fun _ h => Rows _ (h.trans (Pin.lt.trans rJ))) (fun _ h => Earlier _ (h.trans (Pin.lt.trans rJ)))
    (c:=roof) F (fun _ m => (FL _ m).trans KY)
  let S := insert b (Pack.guard ∪ Pack.test.filter (NeedsPin d b))
  have MarkS (z) (m : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    have K : Compatible d z b ∧ AnyMotion (o) d z := by
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨Compatible.refl _ _,Mb⟩
      rcases Finset.mem_union.mp m with m|m
      · exact Pack.guard_sound _ m
      rcases (Finset.mem_filter.mp m).2 with P|⟨rfl,_⟩
      · exact ⟨Compatible.origin hreg P,P.above hreg Mb⟩
      exact ⟨Compatible.refl _ _,Mb⟩
    exact compatible_control_mark hreg Rows A.lt (K.1.trans BP') K.2 e V s R Y Md Mark
  obtain ⟨Test,TL,TT⟩ := simultaneous_mark_support S MarkS
  obtain ⟨A',AL,AT⟩ := local_origin_cap hreg U A D B Earlier Rows BP Pr.le Rx Xj Pin e V s R Y C N Md Mark
  obtain ⟨D₀,DL,DT⟩ := Md
  obtain ⟨P₀,P0L,P0T⟩ := Mark.here
  let P' := {o,d,b,h,r,k,y i} ∪ Pack.test
  have PL (z) (m : z ∈ P') : z ≤ y i := by
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,dY,bY,hr.le.trans (K.le.trans KY),K.le.trans KY,KY,le_rfl,
      (Pack.test_range _ m).elim (fun L => (FL _ L).trans KY) (fun L => L.trans (hr.le.trans (K.le.trans KY)))]
  let A₀ := P' ∪ (Test ∪ (A' ∪ (D₀ ∪ P₀)))
  refine ⟨A₀,?_,?_⟩
  · intro z m
    simp only [A₀,Finset.mem_union] at m
    rcases m with m|m|m|m|m
    exacts [(PL _ m).trans_lt CY,TL _ m,AL _ m,DL _ m,P0L _ m]
  intro G f Resp Pos I
  apply le_of_not_gt
  intro Small
  have PG : P' ⊆ G := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ P' := Finset.subset_union_right
  have FP : F ⊆ P' := Pack.contains.trans TP
  have cap := AT Resp Pos (fun _ m => I (by simp [A₀,m])) Small
  have fd := DT _ _ Resp (fun _ m => I (by simp [A₀,m]))
  have Mk (z) (m : z ∈ S) : z ≤ f z := TT _ _ Resp (fun _ m => I (by simp [A₀,m])) z m
  have Pos₀ := Pos.restrict PG
  have dP : d ∈ P' := by simp [P']
  have bP : b ∈ P' := by simp [P']
  have yP : y i ∈ P' := by simp [P']
  have hP : h ∈ P' := by simp [P']
  have rP : r ∈ P' := by simp [P']
  have Fp := Resp.pin _ s.le (PG yP)
  have Bounds (z) (m : z ∈ P') : f z ≤ y i := ((PL _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun l => (Pos₀.mono _ m _ yP l).le)).trans
      (Fp.le.trans (e.shape.le _ s.le))
  have DR : Reach (f d) r := (show Reach (f d) (f (y i)) from Pos₀.keep _ _ _ DReach
    (fun _ _ => ⟨dP,yP⟩)).lower (cap.1.trans Pr.le) (Rx.trans_eq Fp.symm)
  have BR : Reach (f b) r := (show Reach (f b) (f (y i)) from Pos₀.keep _ _ _ Rb
    (fun _ _ => ⟨bP,yP⟩)).lower (cap.2.trans Pr.le) (Rx.trans_eq Fp.symm)
  let f' := restoreThrough d f
  have Norm : PosCopy (x n) d P' f' := by
    rcases fd.eq_or_lt with k|k
    · exact normalize_equal_bottom Pos₀ k.symm
    have Ld := cap.1.trans_lt Pr
    have Act := (ChainActive.before hreg (.inr Mr) DR k.le).resolve_left k.ne'
    exact normalize_stop_base hreg U DReach Y Pos₀ (by simp [P']) dP PL Bounds Act
      (Rows _ (Ld.trans rJ) (no_step_of_reach DR Ld) Act)
  have Same (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have Fb := (Mk b (Finset.mem_insert_self _ _)).trans_eq (Same _ Pin.low).symm
  have Rb' : Reach (f' b) r := (Same _ Pin.low).symm ▸ BR
  have Rise (L : b < f' b) := Pin.trim hreg L Rb'
  have Hf := le_of_not_gt (H.2 (Fb.trans_lt (Norm.mono _ bP _ hP H.lt)))
  have Bounds' (z) (m : z ∈ Pack.test) : f' z ≤ y i := by
    unfold f' restoreThrough
    split
    exacts [PL _ (TP m),Bounds _ (TP m)]
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ f' z :=
    (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Same _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d b Pack.test f' := by
    intro z m T
    rcases T with P|⟨rfl,_⟩
    · have F := (Mk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,.inl P⟩)))).trans_eq (Same _ P.low).symm
      exact ⟨F,raised_ancestors_inherit_pin hreg P Fb Rise Norm (TP m) bP⟩
    exact ⟨Fb,Rise⟩
  have RI : RowsAtImages (o) d b t δ Pack.test f' := by
    intro z m T
    have dz := T.elim (fun P => P.low) (fun E => E.1.symm ▸ Pin.low)
    have Fr : f' z < r := (T.elim
      (fun P => (Norm.mono _ (TP m) _ bP P.lt).le)
      (fun E => (congrArg f' E.1).le)).trans_lt ((Same _ Pin.low).trans_lt (cap.2.trans_lt Pr))
    have Rr : Reach (f' z) r := T.elim
      (fun P => reach_trans (Norm.keep _ _ _ P.reach (fun _ _ => ⟨TP m,bP⟩)) Rb')
      (fun E => E.1.symm ▸ Rb')
    have Fd := dz.trans_le (OM _ m T).1
    exact Rows _ (Fr.trans rJ) (no_step_of_reach Rr Fr)
      ((ChainActive.before hreg (.inr Mr) Rr Fd.le).resolve_left Fd.ne')
  let g := restoreThrough h f'
  have GPos : PosCopy (x n) d F g := by
    refine ⟨fun _ m _ n l => restore_order Norm.mono hP Hf _ (FP m) _ (FP n) l,
      fun _ _ L => if_pos (L.le.trans (Pin.low.le.trans H.le)),?_,?_⟩
    · intro z m
      rcases le_or_gt z h with L|L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Hf.trans_lt (Norm.bound _ hP)))
      exact (show g z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (FP m))
    intro n x y e On
    exact Pack.preserve (Norm.restrict TP) Bounds' (if_pos le_rfl) Guard OM RI e On
      (((FL _ (On _ le_rfl).2).trans KY).trans_lt Kroof.lt)
  have Gp : p ≤ g p := by
    rcases le_or_gt p h with L|L
    · exact (show g p = p from if_pos L).ge
    have E : g p = f p := (show g p = f' p from if_neg L.not_ge).trans (Same _ (Pin.low.trans_le BP))
    exact (P0T _ _ Resp (fun _ m => I (by simp [A₀,m]))).trans_eq E.symm
  have StampH := FT (Finset.Subset.refl _) GPos (show g b = b from if_pos H.le) Gp
  have Last := (show g r = f' r from if_neg hr.not_ge).trans (Same _ dr)
  exact Small.not_ge (StampH.trans_eq Last)

#print axioms normalize_equal_bottom
#print axioms pivot_local_marker_of_fixed_stamp
end LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
