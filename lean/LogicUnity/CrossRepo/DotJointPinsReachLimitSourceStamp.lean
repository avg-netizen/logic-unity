import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeCeiling
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSourceStamp
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitNonstepRepair
open DotJointPinsReachLimitNormalizeCeiling DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
open DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitNonstepFrontier DotJointPinsReachLimitOutgoingHorizon
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a b k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem cofinal_mark_of_one_fixed_origin_stamp
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Pin : PinnedFrom d b a) (K : a ⋖ k) (KY : k ≤ y i)
    (Stamp : PinStamp b a k)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u) :
    Marked (Response n x y E E) (y n) a a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := Pin.low.trans Pin.lt
  have Mb := Pin.above hreg M
  have AJ : SourceRowsBefore (o) d a t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
  have X := (all_origin_floor hreg Q U M AJ e V s R B Md Marks).1
  have Rb := reach_trans Pin.reach R
  obtain ⟨h,H⟩ := exists_covBy_of_noMaxOrder b
  have ha : h < a := (le_of_not_gt (H.2 Pin.lt)).lt_of_ne (fun E => Q.no_step ⟨_,E ▸ H⟩)
  obtain ⟨roof,Kroof⟩ := exists_covBy_of_noMaxOrder (y i)
  obtain ⟨F,FL,FT⟩ := Stamp
  obtain ⟨Pack⟩ := repair_from_nonstep_rows hreg U Mb H (ha.le.trans (reach_le R)) Rb B
    (Rows _ Pin.lt Pin.cofinal.no_step Mb)
    (fun _ h => Rows _ (h.trans Pin.lt)) (fun _ h => Earlier _ (h.trans Pin.lt))
    (c:=roof) F (fun _ m => (FL _ m).trans KY)
  let S := insert b (Pack.guard ∪ Pack.test.filter (NeedsPin d b))
  have BM : SourceMark d b n x y :=
    ⟨Marks _ Pin,fun a A => Marks _ (DotJointPinsReachLimitPivot.pinned_trans hreg A Pin)⟩
  have Mark (z) (m : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    rcases Finset.mem_insert.mp m with rfl|m
    · exact BM.here
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨G,A⟩ := Pack.guard_sound _ m
      rcases G.le.eq_or_lt with rfl|p
      · exact BM.here
      exact control_marked hreg G (Rows _ (p.trans Pin.lt) (no_step_of_reach G.reach p) A) e V s B Rb Md BM
    exact ((Finset.mem_filter.mp m).2).elim (BM.prior _) (fun H => H.1.symm ▸ BM.here)
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨D,DL,DT⟩ := Md
  obtain ⟨r,G,nz,rd,Lr,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s
    (da.le.trans (reach_le R)) B Pack.test
  let P' := {o,r,d,b,h,a,y i} ∪ Pack.test
  have PL (z) (m : z ∈ P') : z ≤ y i := by
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans (reach_le R)),da.le.trans (reach_le R),
      Pin.lt.le.trans (reach_le R),ha.le.trans (reach_le R),reach_le R,le_rfl,
      (Pack.test_range _ m).elim (fun m => (FL _ m).trans KY) (fun L => L.trans (ha.le.trans (reach_le R)))]
  let A₀ := P' ∪ (J ∪ (D ∪ A))
  refine ⟨A₀,?_,?_⟩
  · intro z m
    simp only [A₀,Finset.mem_union] at m
    rcases m with m|m|m|m
    exacts [(PL _ m).trans_lt (e.shape.right _ _ s le_rfl),JL _ m,DL _ m,AL _ m]
  intro G' f Resp I
  apply le_of_not_gt
  intro Fa
  have PG : P' ⊆ G' := Finset.subset_union_left.trans I
  have TP : Pack.test ⊆ P' := Finset.subset_union_right
  have FP : F ⊆ P' := Pack.contains.trans TP
  have Pos : PosCopy (x n) (x 0) P' f := (show PosCopy (x n) (x 0) G' f from
    ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict PG
  have dP : d ∈ P' := by simp [P']
  have bP : b ∈ P' := by simp [P']
  have hP : h ∈ P' := by simp [P']
  have aP : a ∈ P' := by simp [P']
  have yP : y i ∈ P' := by simp [P']
  have Fy := Resp.pin _ s.le (PG yP)
  have FL' (z) (m : z ∈ P') : f z ≤ y i := ((PL _ m).eq_or_lt.elim
    (fun h => (congrArg f h).le) (fun h => (Pos.mono _ m _ yP h).le)).trans
      (Fy.le.trans (e.shape.le _ s.le))
  have fr := AT _ _ Resp (fun _ m => I (by simp [A₀,m]))
  have fd := DT _ _ Resp (fun _ m => I (by simp [A₀,m]))
  have Mk (z) (m : z ∈ S) : z ≤ f z := JT _ _ Resp (fun _ m => I (by simp [A₀,m])) z m
  have RL (z) (m : z ∈ P') (zd : z < d) : z ≤ r := by
    simp only [P',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,Pin.low.not_gt zd |>.elim,
      (Pin.low.trans H.lt).not_gt zd |>.elim,da.not_gt zd |>.elim,
      (da.le.trans (reach_le R)).not_gt zd |>.elim,Lr _ m zd]
  let g := restoreThrough d f
  have Norm := normalize_before_ordered_ceiling hreg U da AJ M Pos (by simp [P']) dP (reach_le R) B
    PL FL' G nz rd (by simp [P']) RL fr yP (reach_le R) fd
    ((Pos.mono _ dP _ aP da).trans Fa) (X.trans_eq Fy.symm)
  have Eq (z) (L : d < z) : g z = f z := if_neg L.not_ge
  have gb := (Mk b (Finset.mem_insert_self _ _)).trans_eq (Eq _ Pin.low).symm
  have Rf : Reach (g b) a := ((show Reach (g b) (g (y i)) from Norm.keep _ _ _ Rb
    (fun _ _ => ⟨bP,yP⟩))).lower
      ((Eq _ Pin.low).trans_lt ((Pos.mono _ bP _ aP Pin.lt).trans Fa)).le
      ((X.trans_eq Fy.symm).trans_eq (Eq _ (da.trans_le (reach_le R))).symm)
  have Rise (L : b < g b) := Pin.trim hreg L Rf
  have gh := le_of_not_gt (H.2 (gb.trans_lt (Norm.mono _ bP _ hP H.lt)))
  have Gf (z) (m : z ∈ Pack.test) : g z ≤ y i := by
    unfold g restoreThrough
    split
    exacts [PL _ (TP m),FL' _ (TP m)]
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ g z :=
    (Mk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq
      (Eq _ (Pack.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d b Pack.test g := by
    intro z m Need
    rcases Need with P|⟨rfl,_⟩
    · have T := (Mk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,.inl P⟩)))).trans_eq (Eq _ P.low).symm
      exact ⟨T,raised_ancestors_inherit_pin hreg P gb Rise Norm (TP m) bP⟩
    exact ⟨gb,Rise⟩
  have RI : RowsAtImages (o) d b t δ Pack.test g := by
    intro z m Need
    have dz := Need.elim (fun P => P.low) (fun E => E.1.symm ▸ Pin.low)
    have gz : g z < a := (Need.elim
      (fun P => (Norm.mono _ (TP m) _ bP P.lt).le)
      (fun E => (congrArg g E.1).le)).trans_lt
        ((Eq _ Pin.low).trans_lt ((Pos.mono _ bP _ aP Pin.lt).trans Fa))
    have Ra : Reach (g z) a := Need.elim
      (fun P => reach_trans (Norm.keep _ _ _ P.reach (fun _ _ => ⟨TP m,bP⟩)) Rf)
      (fun E => E.1.symm ▸ Rf)
    have Dg := dz.trans_le (OM _ m Need).1
    exact AJ gz ((ChainActive.before hreg (.inr M) Ra Dg.le).resolve_left Dg.ne') Ra
  let f' := restoreThrough h g
  have GPos : PosCopy (x n) d F f' := by
    refine ⟨fun _ m _ n L => restore_order Norm.mono hP gh _ (FP m) _ (FP n) L,
      fun _ _ L => if_pos (L.le.trans (Pin.low.le.trans H.le)),?_,?_⟩
    · intro z m
      rcases le_or_gt z h with L|L
      · exact (show f' z = z from if_pos L).trans_lt (L.trans_lt (gh.trans_lt (Norm.bound _ hP)))
      exact (show f' z = g z from if_neg L.not_ge).trans_lt (Norm.bound _ (FP m))
    intro n x y e On
    exact Pack.preserve (Norm.restrict TP) Gf (if_pos le_rfl) Guard OM RI e On
      (((FL _ (On _ le_rfl).2).trans KY).trans_lt Kroof.lt)
  have L := FT (Finset.Subset.refl _) GPos (show f' b = b from if_pos H.le)
  have E : f' a = f a := (show f' a = g a from if_neg ha.not_ge).trans (Eq _ da)
  exact Fa.not_ge (L.trans_eq E)

#print axioms cofinal_mark_of_one_fixed_origin_stamp
end LogicUnity.CrossRepo.DotJointPinsReachLimitSourceStamp
