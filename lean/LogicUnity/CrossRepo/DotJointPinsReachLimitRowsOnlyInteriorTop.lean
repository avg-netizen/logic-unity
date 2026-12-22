import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorTop
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitNonstepRepair
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitSingleOrigin DotJointPinsReachLimitPivot
open DotJointPinsReachLimitNonstepFrontier DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsReachLimitRowsOnlyRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a l w : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- In a response that lowers a cofinal root, its full reach horizon
cannot move at all, if the horizon is below the row's roof. All
proper origins of the root must already be marked. -/
theorem lowering_cofinal_root_fixes_horizon_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (T : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (RY : Reach a (y i)) (By : y i ≤ t)
    (L : l < y n) (AW : a ≤ w) (WL : w ≤ l)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (Marks : ∀ z, PinnedFrom d z a → Marked (Response n x y E E) (y n) z z) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < y n) ∧
    ∀ G f, Response n x y E E G f → A ⊆ G → f a < a → f l = l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have al := reach_le (show Reach a l from T.1)
  have Room (b) (D : d < b) (B : b ≤ a) (z) (R : Reach b z) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D).le (B.trans (al.trans Lt))) R)
  obtain ⟨cut,dc,ca,Tail⟩ := final_top_class hreg T Room da
  obtain ⟨u,cu,ua,Ru,NC,Inherit⟩ := compatible_child_cofinal hreg U (al.trans Lt) M Q _ ca
  have du := dc.trans_lt cu
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  have UV := Tail _ cu Ru
  have Ul : Reach u l := UV.1
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have ka : k < a := (le_of_not_gt (K.2 ua)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ K⟩
  obtain ⟨roof,Kr⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨H,HL,HT⟩ := max_level hreg ((botElem_le hreg _).trans_lt du) UV
  obtain ⟨P⟩ := repair_from_rows_only hreg U Mu K (ka.le.trans al) Ul Lt
    (Rows _ ua (no_step_of_reach Ru ua) Mu)
    (fun _ g => Rows _ (g.trans ua)) (c:=roof) H HL
  let S := insert u (P.guard ∪ P.test.filter (NeedsPin d u))
  have Mark (z) (m : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    have C : Compatible d z u ∧ AnyMotion (o) d z := by
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨Compatible.refl _ _,Mu⟩
      rcases Finset.mem_union.mp m with m|m
      · exact P.guard_sound _ m
      rcases (Finset.mem_filter.mp m).2 with A|⟨_,E⟩
      · exact ⟨Compatible.origin hreg A,A.above hreg Mu⟩
      exact (NC E).elim
    have za := C.1.le.trans_lt ua
    have Ra := reach_trans C.1.reach Ru
    obtain ⟨Mk,_⟩ := (Rows _ za (no_step_of_reach Ra za) C.2 e V s (reach_le (reach_trans Ra RY)) By
        (reach_trans Ra RY) Md).resolve_right (by
      rintro ⟨_,_,b,g,A,N⟩
      exact N (Marks _ (A.trim hreg (g.trans_lt za) RY)))
    exact Mk.here
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨D,DL,DT⟩ := Md
  obtain ⟨W,WW,WT⟩ := Wm
  obtain ⟨r,B0,nz,rd,Qr,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s
    (da.le.trans (reach_le RY)) By P.test
  let C' := {o,r,d,u,k,a,w,l} ∪ P.test
  have CL (z) (m : z ∈ C') : z ≤ l := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans al),da.le.trans al,ua.le.trans al,
      ka.le.trans al,al,WL,le_rfl,(P.test_range _ m).elim (HL _) (fun p => p.trans (ka.le.trans al))]
  let A' := C' ∪ (A ∪ (D ∪ (W ∪ J)))
  refine ⟨A',?_,?_⟩
  · intro z m
    simp only [A',Finset.mem_union] at m
    rcases m with m|m|m|m|m
    exacts [(CL _ m).trans_lt L,AL _ m,DL _ m,WW _ m,JL _ m]
  intro G f Resp I fa
  have CG : C' ⊆ G := Finset.subset_union_left.trans I
  have PC : P.test ⊆ C' := Finset.subset_union_right
  have Pos : PosCopy (x n) (x 0) C' f := (show PosCopy (x n) (x 0) G f from
    ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict CG
  have uC : u ∈ C' := by simp [C']
  have aC : a ∈ C' := by simp [C']
  have lC : l ∈ C' := by simp [C']
  have wC : w ∈ C' := by simp [C']
  have dC : d ∈ C' := by simp [C']
  have kC : k ∈ C' := by simp [C']
  have fu := JT _ _ Resp (fun _ m => I (by simp [A',m])) u (Finset.mem_insert_self _ _)
  have fD := DT _ _ Resp (fun _ m => I (by simp [A',m]))
  have fW := WT _ _ Resp (fun _ m => I (by simp [A',m]))
  have fA := AT _ _ Resp (fun _ m => I (by simp [A',m]))
  have Fw : a ≤ f l := fW.trans (WL.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun p => (Pos.mono _ wC _ lC p).le))
  have RL : Reach (f a) (f l) := Pos.keep _ _ _ T.1 (fun _ _ => ⟨aC,lC⟩)
  have faOn := RL.lower fa.le Fw
  have Topf := Tail _ (cu.trans_le fu |>.trans (Pos.mono _ uC _ aC ua)) faOn
  have FTop := Topf.2 RL
  have FCL (z) (m : z ∈ C') : f z ≤ l := (CL _ m).eq_or_lt.elim
    (fun p => (congrArg f p).le.trans FTop)
    (fun p => (Pos.mono _ m _ lC p).le.trans FTop)
  have CR (z) (m : z ∈ C') (zd : z < d) : z ≤ r := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,du.not_gt zd |>.elim,
      ((du.trans K.lt).not_gt zd).elim,da.not_gt zd |>.elim,
      ((da.trans_le AW).not_gt zd).elim,
      (da.le.trans al).not_gt zd |>.elim,Qr _ m zd]
  have AJ : SourceRowsBefore (o) d a t δ := fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_later_origin hreg U da AJ M Pos (by simp [C']) dC T.1 Lt
    CL FCL B0 nz rd (by simp [C']) CR fA lC al fD
    ((Pos.mono _ dC _ aC da).trans fa) Fw
  let f' := restoreThrough d f
  have Eq (z) (L : d < z) : f' z = f z := if_neg L.not_ge
  have fU := fu.trans_eq (Eq _ du).symm
  have fK := le_of_not_gt (K.2 (fU.trans_lt (Norm.mono _ uC _ kC K.lt)))
  have Gm (z) (m : z ∈ P.guard) : z ≤ f' z :=
    (JT _ _ Resp (fun _ m => I (by simp [A',m])) z
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).trans_eq (Eq _ (P.guard_sound _ m).2.choose_spec.1).symm
  have Rise (z) (m : z ∈ P.test) (H : PinnedFrom d z u) :
      z ≤ f' z ∧ (z < f' z → PinnedFrom d z (f' z)) ∧ SourceRow (o) d (f' z) t δ := by
    have fZ₀ := (JT _ _ Resp (fun _ m => I (by simp [A',m])) z
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,.inl H⟩))))
    have fZ := fZ₀.trans_eq (Eq _ H.low).symm
    have fZa : f' z < a := (Eq _ H.low).trans_lt
      ((Pos.mono _ (PC m) _ aC (H.lt.trans ua)).trans fa)
    have fZl : Reach (f' z) (f' l) := Norm.keep _ _ _ (reach_trans H.reach Ul) (fun _ _ => ⟨PC m,lC⟩)
    have fZaR := fZl.lower fZa.le (Fw.trans_eq (Eq _ (da.trans_le al)).symm)
    have DZ := H.low.trans_le fZ
    exact ⟨fZ,fun h => (Inherit _ H).trim hreg h fZaR,
      Rows _ fZa (no_step_of_reach fZaR fZa)
        ((ChainActive.before hreg (.inr M) fZaR DZ.le).resolve_left DZ.ne')⟩
  have OM : OriginMoves d u P.test f' := by
    intro z m H
    rcases H with H|⟨_,H⟩
    · exact ⟨(Rise _ m H).1,(Rise _ m H).2.1⟩
    exact (NC H).elim
  have RI : RowsAtImages (o) d u t δ P.test f' := by
    intro z m H
    rcases H with H|⟨_,H⟩
    · exact (Rise _ m H).2.2
    exact (NC H).elim
  have FL' (z) (m : z ∈ P.test) : f' z ≤ l := by
    unfold f' restoreThrough
    split
    exacts [CL _ (PC m),FCL _ (PC m)]
  let g := restoreThrough k f'
  have Copy : PosCopy (x n) u H g := by
    refine ⟨fun _ m _ p => restore_order Norm.mono kC fK _ (PC (P.contains m)) _ (PC (P.contains p)),
      fun _ _ L => if_pos (L.le.trans K.le),?_,?_⟩
    · intro z m
      rcases le_or_gt z k with L|L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (fK.trans_lt (Norm.bound _ kC)))
      exact (show g z = f' z from if_neg L.not_ge).trans_lt (Norm.bound _ (PC (P.contains m)))
    intro n x y e On
    exact P.preserve (Norm.restrict PC) FL' (if_pos le_rfl) Gm OM RI e On
      ((HL _ (On _ le_rfl).2).trans_lt Kr.lt)
  have Final := HT _ (fun _ m => m) _ _ _ Copy (fun _ _ L => if_pos (L.trans K.le))
  have E : g l = f l := (show g l = f' l from if_neg (ka.trans_le al).not_ge).trans (Eq _ (da.trans_le al))
  exact FTop.antisymm (Final.trans_eq E)

theorem moving_horizon_marks_cofinal_root_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (T : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = l) (Move : x i < y i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ r, PinnedFrom d r a → Marked (Response n x y E E) (y n) r r) :
    SourceMark d a n x y ∧ ∀ m ≤ n, x m ≤ a → x m = y m := by
  classical
  have R : Reach a (y i) := Y.symm ▸ T.1
  have B : y i ≤ t := Y ▸ Lt
  have AJ : SourceRowsBefore (o) d a t δ := fun _ h M R => Rows _ h (no_step_of_reach R h) M
  have X := (DotJointPinsReachLimitAllOriginFloor.all_origin_floor hreg Q U M AJ e V s R B Md Marks).1
  have Wm : Marked (Response n x y E E) (y n) a l := by
    refine ⟨{l},by simpa [←Y] using e.shape.right _ _ s le_rfl,?_⟩
    intro G f P I
    have GY : y i ∈ G := Y ▸ I (Finset.mem_singleton_self _)
    exact X.trans_eq ((P.pin _ s.le GY).symm.trans (congrArg f Y))
  obtain ⟨A,AL,AT⟩ := lowering_cofinal_root_fixes_horizon_from_rows hreg U M Q T Lt Rows e V s R B
    (Y ▸ e.shape.right _ _ s le_rfl) (reach_le (show Reach a l from T.1)) le_rfl Md Wm Marks
  have Mk : Marked (Response n x y E E) (y n) a a := by
    refine ⟨insert l A,?_,?_⟩
    · intro z m
      exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt (Y ▸ e.shape.right _ _ s le_rfl)) (AL _)
    intro G f P I
    apply le_of_not_gt
    intro L
    have F := AT _ _ P (Finset.subset_insert _ _ |>.trans I) L
    have Pin := P.pin _ s.le (Y ▸ I (Finset.mem_insert_self _ _))
    exact Move.ne (Pin.symm.trans ((congrArg f Y).trans (F.trans Y.symm)))
  exact ⟨⟨Mk,Marks⟩,DotJointPinsReachLimitAllOriginFloor.row_of_all_origin_mark hreg Q U M AJ e V s R B Md ⟨Mk,Marks⟩⟩

#print axioms lowering_cofinal_root_fixes_horizon_from_rows
#print axioms moving_horizon_marks_cofinal_root_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
