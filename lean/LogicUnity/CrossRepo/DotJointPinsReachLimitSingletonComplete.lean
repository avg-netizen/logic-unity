import LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonRow
import LogicUnity.CrossRepo.DotJointPinsReachLimitChildFix

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonComplete
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitRows DotJointPinsReachLimitMark
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPlainTail DotJointPinsReachLimitSingletonRow
open DotJointPinsReachLimitChildKeep DotJointPinsReachLimitChildFix
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j w k : Ω}

/-- The outgoing pin recovery needs only singleton ancestry of the
compatible late children; earlier unrelated pinned limits are allowed. -/
theorem singleton_recover_outgoing (D : OneOrigin d b j) (Q : ReachCofinal j j)
    (U : QuietObstruction q d t δ) (T : GuardTail d b t δ) (Act : AnyMotion (o) d j)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (AB : SourceRowsBefore (o) d b t δ) (AJ : SourceRowsBefore (o) d j t δ)
    (H : Motion b k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) :
    DirectPin j w k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.1.le,le_rfl]
  intro F LF
  let A := insert b (F.filter (· < j))
  have Ne := Finset.insert_nonempty b (F.filter (· < j))
  have L : A.max' Ne < j := (Finset.mem_insert.mp (A.max'_mem Ne)).elim
    (fun e => e.trans_lt D.pin.lt) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨v,u,l,G,bv,B,Rv,Pin,C⟩ := singleton_earlier_child hreg U D Q ((reach_le R).trans V) Act Earlier L
  have NC := C.parent.no_cofinal
  obtain ⟨p,W⟩ := exists_covBy_of_noMaxOrder v
  have pj : p < j := (le_of_not_gt (W.2 B)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ W⟩
  have Rw := reach_trans Rv R
  have wl := C.top.2 Rw
  have AV : SourceRowsBefore (o) d v t δ := fun _ L M R => AJ (L.trans B) M (reach_trans R Rv)
  have kδ := U.room V K
  have BD := QuietObstruction.anchored hreg U D.pin.low.le H kδ V
  have BM := motion_mark_anchor H le_rfl
  obtain ⟨LV,_⟩ := singleton_child_agreement hreg Pin NC W C.row H.2 kδ (i:=1)
    (by decide) Rw V BD BM
  obtain ⟨I,IL,IT⟩ := LV
  let G' := {d,b,v,p,w} ∪ F
  have LG (a) (m : a ∈ G') : a ≤ w := by
    simp only [G',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [(D.pin.low.trans (D.pin.lt.trans H.1)).le,(D.pin.lt.trans H.1).le,
      (B.trans H.1).le,(pj.trans H.1).le,le_rfl,K.le_of_lt (LF _ m)]
  let T' := G' ∪ I
  have QG : G' ⊆ T' := Finset.subset_union_left
  have FQ : F ⊆ T' := (show F ⊆ G' from Finset.subset_union_right).trans QG
  obtain ⟨f,Cp⟩ := H.2.respond T' (fun a m => (Finset.mem_union.mp m).elim
    (fun m => (LG _ m).trans_lt K.lt) (IL _))
  have fv := IT _ _ Cp Finset.subset_union_right
  have vp : v ∈ T' := QG (by simp [G'])
  have pp : p ∈ T' := QG (by simp [G'])
  have wp : w ∈ T' := QG (by simp [G'])
  have bp : b ∈ T' := QG (by simp [G'])
  have dp : d ∈ T' := QG (by simp [G'])
  have Fp : p ≤ f p := le_of_not_gt (W.2 (fv.trans_lt (Cp.mono _ vp _ pp W.lt)))
  have Fw : f w = j := Cp.pin 1 (by decide) wp
  have Fb : f b = b := Cp.pin 0 (by decide) bp
  have Pos : PosCopy k b T' f := ⟨Cp.mono,Cp.fix,Cp.bound,Cp.keep⟩
  have Ql (a) (m : a ∈ T') : a ≤ l := ((Finset.mem_union.mp m).elim (LG _) (fun h =>
    K.le_of_lt (IL _ h))).trans wl
  have fQl (a) (m : a ∈ T') : f a ≤ l := (K.le_of_lt (Cp.bound _ m)).trans wl
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have Fix := singleton_child_fix hreg U T AB AV (D.pin.above hreg Act) Pin NC C.row
    W C.top C.bound (fun _ L => Cc.le_of_lt L)
  let g := restoreThrough p f
  refine ⟨g,fun _ a _ m => restore_order Cp.mono pp Fp _ (FQ a) _ (FQ m),?_,?_,?_,?_⟩
  · intro z m zL
    exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m,zL⟩))).trans (G.le.trans W.le))
  · intro i r m
    interval_cases i
    · exact (show g w = f w from if_neg (pj.trans H.1).not_ge).trans Fw
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    unfold g restoreThrough
    split
    · exact LF _ m
    exact Cp.bound _ (FQ m)
  intro n x y e m
  exact singleton_child_keep hreg U T AB (D.pin.above hreg Act) Pin NC C.row W C.top.1 C.bound
    Pos dp bp pp vp Fb fv e (fun _ r => ⟨FQ (m _ r).1,FQ (m _ r).2⟩)
    (Ql _ (FQ (m _ le_rfl).2)) (fQl _ (FQ (m _ le_rfl).2))
    ((Ql _ (FQ (m _ le_rfl).2)).trans_lt Cc.lt) Fix

/-- Full SourceRow for any cofinal singleton-origin root whose
earlier rows/children are known, not only for the first pinned limit. -/
theorem singleton_cofinal_source_row (D : OneOrigin d b j) (Q : ReachCofinal j j)
    (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j) (B : j ≤ t)
    (Earlier : EarlierSourceTests (o) d j t δ) (AJ : SourceRowsBefore (o) d j t δ) :
    SourceRow (o) d j t δ := by
  have Bact := D.pin.above hreg Act
  have T := plain_tail_without_unique_sources hreg U (D.pin.lt.le.trans B) Bact
    D.pin.cofinal (D.plain_origin hreg) (fun _ g => Earlier _ (g.trans D.pin.lt))
  have AB : SourceRowsBefore (o) d b t δ :=
    fun _ g M R => AJ (g.trans D.pin.lt) M (reach_trans R D.pin.reach)
  intro n x y i e V s g B R A
  rcases singleton_origin_mark_or_escape hreg D Q U Act Earlier e V s R B A with M|E'
  · by_cases Y : Marked (Response n x y E E) (y n) j j
    · refine .inl ⟨⟨Y,?_⟩,?_⟩
      · intro a P
        obtain rfl := D.one _ P
        exact M
      intro m r L
      rcases L.eq_or_lt with h|h
      · exact marked_finite e Y r (h.symm ▸ FiniteLayer.base _)
      exact (singleton_floor hreg D Q U Act Earlier e V s R B A M).2 _ r h
    obtain ⟨K,H⟩ := (singleton_marker_dichotomy hreg D Q Act U Earlier T AB AJ e V s R B A M).resolve_left Y
    have P := singleton_recover_outgoing hreg D Q U T Act Earlier AB AJ H K B R
    have Mv := P.active hreg Act H.1
    exact .inr ⟨K,Mv,j,le_rfl,⟨D.pin.low.trans D.pin.lt,H.1,_,P⟩,Y⟩
  exact .inr ⟨E'.step,E'.pin.active hreg Bact,b,D.pin.lt.le,E'.pin,E'.bare⟩

#print axioms singleton_recover_outgoing
#print axioms singleton_cofinal_source_row

end LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonComplete

