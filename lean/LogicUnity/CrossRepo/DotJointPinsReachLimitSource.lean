import LogicUnity.CrossRepo.DotJointPinsReachLimitMark

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSource
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitRebase DotJointPinsReachLimitMark
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω}

/-- Short motion relative to b can be restored on every finite lower
support by an earlier pinned reach child. Its TwinGuard's full reach
horizon contains the whole test, including the images, not just j. -/
theorem recover_outgoing_pin (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ)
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
  obtain ⟨v,G,B,Rv⟩ := D.cofinal _ L
  have bv : b < v := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G
  obtain ⟨u,l,_,C⟩ := earlier_child_on_spine hreg D U J ((reach_le R).trans V) bv B Rv
  obtain ⟨P,M,N⟩ := D.between hreg bv B Rv
  obtain ⟨p,W⟩ := exists_covBy_of_noMaxOrder v
  have pj : p < j := (le_of_not_gt (W.2 B)).lt_of_ne fun e => D.cofinal.no_step ⟨_,e ▸ W⟩
  have Rw := reach_trans Rv R
  have wl := C.top.2 Rw
  have Twin := C.row.twin hreg U (D.start hreg) P W (pj.le.trans (H.1.le.trans wl))
    C.top.1 C.bound T (D.earlier.lower B.le) N
  have kδ := U.room V K
  have BD := QuietObstruction.anchored hreg U D.pin.low.le H kδ V
  have BM := motion_mark_anchor H le_rfl
  obtain ⟨LV,_⟩ := (C.row H.2 kδ (i:=1) (by decide) (B.le.trans H.1.le) V Rw BD).resolve_right
    (fun X => (exact_escape_origin hreg D B R X).bare BM)
  obtain ⟨I,IL,IT⟩ := LV.here
  let G' := {d,b,v,p,w} ∪ F
  have LG (a) (m : a ∈ G') : a ≤ w := by
    simp only [G',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [(D.pin.low.trans (D.pin.lt.trans H.1)).le,(D.pin.lt.trans H.1).le,
      (B.trans H.1).le,(pj.trans H.1).le,le_rfl,K.le_of_lt (LF _ m)]
  let Q := G' ∪ I
  have QG : G' ⊆ Q := Finset.subset_union_left
  have FQ : F ⊆ Q := (show F ⊆ G' from Finset.subset_union_right).trans QG
  obtain ⟨f,Cp⟩ := H.2.respond Q (fun a m => (Finset.mem_union.mp m).elim
    (fun m => (LG _ m).trans_lt K.lt) (IL _))
  have fv := IT _ _ Cp Finset.subset_union_right
  have vp : v ∈ Q := QG (by simp [G'])
  have pp : p ∈ Q := QG (by simp [G'])
  have wp : w ∈ Q := QG (by simp [G'])
  have bp : b ∈ Q := QG (by simp [G'])
  have dp : d ∈ Q := QG (by simp [G'])
  have Fp : p ≤ f p := le_of_not_gt (W.2 (fv.trans_lt (Cp.mono _ vp _ pp W.lt)))
  have Fw : f w = j := Cp.pin 1 (by decide) wp
  have Fb : f b = b := Cp.pin 0 (by decide) bp
  have Pos : PosCopy k b Q f := ⟨Cp.mono,Cp.fix,Cp.bound,Cp.keep⟩
  have Ql (a) (m : a ∈ Q) : a ≤ l := ((Finset.mem_union.mp m).elim (LG _) (fun h =>
    K.le_of_lt (IL _ h))).trans wl
  have fQl (a) (m : a ∈ Q) : f a ≤ l := (K.le_of_lt (Cp.bound _ m)).trans wl
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have Fix := Twin.fix_below hreg U c (fun _ L => Cc.le_of_lt L)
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
  exact Twin.keep hreg U e (fun _ r => ⟨FQ (m _ r).1,FQ (m _ r).2⟩) Pos dp bp Fb pp Fp
    (Ql _ (FQ (m _ le_rfl).2)) (fQl _ (FQ (m _ le_rfl).2))
    ((Ql _ (FQ (m _ le_rfl).2)).trans_lt Cc.lt) Fix

/-- The first cofinally pinned limit itself has the same SourceRow
interface as an earlier child. A short exception is an actual pin with
its origin either inherited from b or equal to the limit itself. -/
theorem pinned_limit_source_row (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ) :
    SourceRow (o) d j t δ := by
  intro n x y i e V s g B R A
  rcases origin_mark_or_escape hreg D U J e V s R B A with M|E
  · by_cases Y : Marked (Response n x y E E) (y n) j j
    · refine .inl ⟨⟨Y,?_⟩,?_⟩
      · intro a P
        obtain rfl := D.earlier.unique hreg le_rfl D.active D.pin P
        exact M
      intro m r L
      rcases L.eq_or_lt with h|h
      · exact marked_finite e Y r (h.symm ▸ FiniteLayer.base _)
      exact (pinned_limit_marked_floor hreg D U J e V s R B A (.inl M)).2 _ r h
    obtain ⟨K,H⟩ := (pinned_marker_dichotomy hreg D U J T e V s R B A M).resolve_left Y
    have P := recover_outgoing_pin hreg D U J T H K B R
    have Mv := P.active hreg D.active H.1
    exact .inr ⟨K,Mv,j,le_rfl,⟨D.pin.low.trans D.pin.lt,H.1,_,P⟩,Y⟩
  exact .inr ⟨E.step,E.pin.active hreg (D.start hreg),b,D.pin.lt.le,E.pin,E.bare⟩

#print axioms recover_outgoing_pin
#print axioms pinned_limit_source_row

end LogicUnity.CrossRepo.DotJointPinsReachLimitSource

