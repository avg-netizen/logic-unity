import LogicUnity.CrossRepo.DotJointPinsReachLimitRows

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRebase
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsFiniteGapRigidity JointPinsRoom JointPinsSlidingDichotomy DotJointPinsReachLimitRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v k a c w : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}

theorem limit_origin_fixed (D : PinnedLimit (o) d b j)
    (P : PosCopy a c F f) (B : b ∈ F) (W : v ∈ F) (K : k ∈ F)
    (Y : DirectPin b v k) (H : b < v)
    (G : b ≤ f b) (L : f b < j) (R : Reach (f b) w) (J : j ≤ w) :
    f b = b := by
  apply (G.antisymm _).symm
  apply le_of_not_gt
  intro A
  have Z := (Y.map P B W K).cofinal (P.mono _ B _ W H)
  have T := D.pin.trim hreg A (R.lower L.le J)
  exact D.earlier _ L (T.active hreg (D.start hreg)) Z ⟨_,T⟩

theorem origin_mark_or_escape (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) b b ∨ OriginalEscape d b n x y i := by
  obtain ⟨v,G,W,T⟩ := D.cofinal _ D.pin.lt
  obtain ⟨_,_,_,C⟩ := earlier_child_on_spine hreg D U J ((reach_le R).trans B) G W T
  have A := (D.between hreg G W T).1
  rcases C.row e V s (W.le.trans (reach_le R)) B (reach_trans T R) M with ⟨L,_⟩|X
  · exact .inl (L.prior _ A)
  exact .inr (exact_escape_origin hreg D W R X)

/-- The first accumulator does not permit the already marked origin to rise
in a lowering response. Rebase the copy at that fixed origin. -/
theorem pinned_compress (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (T : GuardTail d b t δ)
    (e : E n x y) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i)
    (M : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (L : ∀ z ∈ F, z ≤ w) :
    ∃ f, PosCopy (x n) b F f ∧ f b = b ∧ j ≤ f w ∧ f w ≤ x i ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert j (F.filter (· < w))
  have Ne := Finset.insert_nonempty j (F.filter (· < w))
  let z := A.max' Ne
  have jz : j ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (A.max'_mem Ne)).elim
    (fun e => e.trans_lt h) (fun g => (Finset.mem_filter.mp g).2)
  obtain ⟨v,vb,vj,Rv⟩ := D.cofinal _ D.pin.lt
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have kw : k ≤ w := le_of_not_gt (K.2 (D.pin.lt.trans h))
  have uw : u ≤ w := le_of_not_gt (Uu.2 (vj.trans h))
  have P0 := D.pin.pin.choose_spec.pull Rv vb Uu
  let C := {d,b,k,v,u,z,w} ∪ F
  have Cw (a) (aC : a ∈ C) : a ≤ w := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at aC
    rcases aC with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|aC
    exacts [D.pin.low.le.trans (D.pin.lt.trans h).le,(D.pin.lt.trans h).le,kw,
      (vj.trans h).le,uw,zw.le,le_rfl,L _ aC]
  obtain ⟨I,IL,IT⟩ := M
  obtain ⟨Q,QL,QT⟩ := Y
  have X := N z jz zw
  unfold Marked at X
  push Not at X
  let H := insert (y i) (C ∪ (I ∪ Q))
  have Yhigh := e.shape.right _ _ s le_rfl
  obtain ⟨G,f,P,HG,fz⟩ := X H (by
    intro a aH
    simp only [H,Finset.mem_union,Finset.mem_insert] at aH
    rcases aH with rfl|aH|aH|aH
    exacts [Yhigh,(Cw _ aH).trans_lt (W.trans_lt Yhigh),IL _ aH,QL _ aH])
  have CG : C ⊆ G := fun _ m => HG (by simp [H,m])
  have FG : F ⊆ C := Finset.subset_union_right
  have Xb := IT _ _ P (fun _ m => HG (by simp [H,m]))
  have Xw := QT _ _ P (fun _ m => HG (by simp [H,m]))
  have Bw : Reach b w := reach_trans D.pin.reach (R.lower h.le W)
  have fBw : Reach (f b) (f w) := P.keep _ _ _ Bw (fun _ _ =>
    ⟨CG (by simp [C]),CG (by simp [C])⟩)
  have lb : f b < j :=
    (P.mono _ (CG (by simp [C])) _ (CG (by simp [C])) (D.pin.lt.trans_le jz)).trans fz
  let P' : PosCopy (x n) (x 0) C f := ⟨fun _ m _ l => P.mono _ (CG m) _ (CG l),
    fun _ m => P.fix _ (CG m), fun _ m => P.bound _ (CG m),
    fun _ _ _ e r => P.keep _ _ _ e (fun _ l => ⟨CG (r _ l).1,CG (r _ l).2⟩)⟩
  have fb := limit_origin_fixed hreg D P' (by simp [C]) (by simp [C]) (by simp [C]) P0 vb Xb lb fBw Xw
  have Bound (u) (R : Reach b u) : u ≤ t := U.base.top.2 (reach_trans
    (Reach.lower U.base.top.1 (U.limit.1.trans D.pin.low).le T.bound) R)
  obtain ⟨l,Top⟩ := bounded_reach_top Bound
  obtain ⟨g,Pg,Same⟩ := T.rebase hreg U (D.start hreg) Top (Bound _ Top.1) P'
    (by simp [C]) (by simp [C]) fb K (by simp [C])
    (fun _ m => (Cw _ m).trans (Top.2 Bw))
  have XY := P.pin _ s.le (HG (by simp [H]))
  have imageW : f w ≤ x i := W.eq_or_lt.elim (fun t => (congrArg f t).le.trans XY.le)
    (fun t => (P.mono _ (CG (by simp [C])) _ (HG (by simp [H])) t).le.trans XY.le)
  refine ⟨g,Pg.restrict FG,(Same _ le_rfl).trans fb,Xw.trans_eq (Same _ (D.pin.lt.trans h).le).symm,
    (Same _ (D.pin.lt.trans h).le).le.trans imageW,?_⟩
  intro a aF H
  rcases lt_or_ge a b with ab|ab
  · exact (Pg.fix _ (FG aF) ab).trans_lt (ab.trans D.pin.lt)
  have az : a ≤ z := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨aF,H⟩))
  have Fz : f a < j := az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun l => (P.mono _ (CG (FG aF)) _ (CG (by simp [C])) l).trans fz)
  exact (Same _ ab).trans_lt Fz

#print axioms limit_origin_fixed
#print axioms origin_mark_or_escape
#print axioms pinned_compress

end LogicUnity.CrossRepo.DotJointPinsReachLimitRebase

