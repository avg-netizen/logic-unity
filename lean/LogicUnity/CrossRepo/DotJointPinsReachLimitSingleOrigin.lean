import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPlainTail
open DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k l r : Ω} {s' : Ω} {F : Finset Ω} {f : Ω → Ω}
variable {n i : ℕ} {x y : ℕ → Ω}


theorem normalize_before_later_origin
    (U : QuietObstruction q d t δ) (dj : d < j)
    (A' : SourceRowsBefore (o) d j t δ) (Act : AnyMotion (o) d j)
    (P : PosCopy s' b F f) (O : o ∈ F) (A : d ∈ F)
    (R' : Reach j l) (b' : l ≤ t) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (B : Region r t δ) (nz : o < r) (h : r < d)
    (C' : r ∈ F) (L : ∀ z ∈ F, z < d → z ≤ r) (H : r ≤ f r)
    (Y : w ∈ F) (G : j ≤ w) (X : d ≤ f d) (K : f d < j) (W : j ≤ f w) :
    PosCopy s' d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R : Reach (f d) (f w) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans G) ((T _ Y).trans b'))
    (fun _ _ => ⟨A,Y⟩)
  have Q := B.reset_before hreg nz P C' H (fun _ m => (T _ m).trans b')
    (fun _ m => (V _ m).trans b') L
  let g := restoreThrough r f
  have M : g d = f d := if_neg h.not_ge
  have V' (z) (m : z ∈ F) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [T _ m,V _ m]
  have N : ¬AnyMotion (o) d d := fun p => lt_irrefl _ p.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans (reach_le R')) b')
    (b'.trans_lt U.base.bound) b' (.inl rfl) N
  have X' := X.trans_eq M.symm
  have Z : PosCopy s' d F (restoreThrough d g) := by
    rcases X.eq_or_lt with E|E
    · exact J.reset hreg U b' Q O A A A X'
        (by rw [M,←E]; exact (RowGuard.base U).lower b') T V'
    have Kj := R.lower K.le W
    have NA := (ChainActive.before hreg (.inr Act) Kj E.le).resolve_left E.ne'
    have S := A' K NA Kj
    obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
    have Fix := J.fix_below hreg U b' c (fun _ L => Cc.le_of_lt L)
    refine ⟨restore_order Q.mono A X',fun _ _ p => if_pos p.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z d with L|L
      · exact (show restoreThrough d g z = z from if_pos L).trans_lt
          (L.trans_lt (X'.trans_lt (Q.bound _ A)))
      exact (show restoreThrough d g z = g z from if_neg L.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have M' := (m _ le_rfl).2
    exact keep_at_plain_root hreg U J b' e m Q O A A A X'
      (M.symm ▸ NA) (M.symm ▸ S) (T _ M') (V' _ M') ((T _ M').trans_lt Cc.lt) Fix
  have E : restoreThrough d g = restoreThrough d f := by
    funext z
    by_cases p : z ≤ d
    · simp [g,restoreThrough,p]
    have m := mt (fun v : z ≤ r => v.trans h.le) p
    simp [g,restoreThrough,p,m]
  rwa [E] at Z




theorem singleton_origin_compress
    (U : QuietObstruction q d t δ) (Pin : PinnedFrom d b j)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (D : GuardTail d b t δ) (AB : SourceRowsBefore (o) d b t δ)
    (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (MB : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (L : ∀ z ∈ F, z ≤ w) :
    ∃ f, PosCopy (x n) b F f ∧ f b = b ∧ j ≤ f w ∧ f w ≤ x i ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dj := Pin.low.trans Pin.lt
  let H := insert j (F.filter (· < w))
  have NE := Finset.insert_nonempty j (F.filter (· < w))
  let z := H.max' NE
  have jz : j ≤ z := H.le_max' _ (Finset.mem_insert_self _ _)
  have zw : z < w := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun e => e.trans_lt h) (fun g => (Finset.mem_filter.mp g).2)
  have bjw := Pin.lt.trans h
  have Bact := Pin.above hreg Act
  obtain ⟨r,B0,nz,p,Lr,E,EL,EM⟩ := QuietObstruction.earlier_test hreg U e V s
    ((dj.trans h).le.trans W) B F
  let G := insert d (F.filter (· < b))
  have GE := Finset.insert_nonempty d (F.filter (· < b))
  have Gt : G.max' GE < b := (Finset.mem_insert.mp (G.max'_mem GE)).elim
    (fun e => e.trans_lt Pin.low) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨v,aV,vb,Rv,RG⟩ := D.tail _ Gt
  have dv : d < v := (G.le_max' _ (Finset.mem_insert_self _ _)).trans_lt aV
  have Mv := (ChainActive.before hreg (.inr Bact) Rv dv.le).resolve_left dv.ne'
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder v
  have kj : k < j :=
    (le_of_not_gt (K.2 Pin.lt)).lt_of_ne fun a => Q.no_step ⟨_,a ▸ K⟩
  have ub : u < b :=
    (le_of_not_gt (Uu.2 vb)).lt_of_ne fun a => D.cofinal.no_step ⟨_,a ▸ Uu⟩
  have Rby := reach_trans Pin.reach R
  have Rbw := Rby.lower bjw.le W
  have Rvy := reach_trans Rv Rby
  obtain ⟨VI,VIL,VIT⟩ := (RG e V s (reach_le Rvy) B Rvy M).1
  obtain ⟨DI,DIL,DIT⟩ := M
  obtain ⟨BI,BIL,BIT⟩ := MB
  obtain ⟨WI,WIL,WIT⟩ := Y
  have X := N z jz zw
  unfold Marked at X
  push Not at X
  let C := {o,r,d,b,k,v,u,z,w} ∪ F
  have Cw (a) (aC : a ∈ C) : a ≤ w := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at aC
    rcases aC with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|aC
    exacts [botElem_le hreg _,p.le.trans (dj.trans h).le,(dj.trans h).le,bjw.le,
      (kj.trans h).le,(vb.trans bjw).le,(ub.trans bjw).le,zw.le,le_rfl,L _ aC]
  let All := insert (y i) (C ∪ (E ∪ (VI ∪ (DI ∪ (BI ∪ WI)))))
  have yh := e.shape.right _ _ s le_rfl
  obtain ⟨A,f,P,AI,fz⟩ := X All (by
    intro a m
    simp only [All,Finset.mem_union,Finset.mem_insert] at m
    rcases m with rfl|m|m|m|m|m|m
    exacts [yh,(Cw _ m).trans_lt (W.trans_lt yh),EL _ m,VIL _ m,DIL _ m,BIL _ m,WIL _ m])
  have CA : C ⊆ A := fun _ m => AI (by simp [All,m])
  have FC : F ⊆ C := Finset.subset_union_right
  have dC : d ∈ C := by simp [C]
  have rC : r ∈ C := by simp [C]
  have oC : o ∈ C := by simp [C]
  have bC : b ∈ C := by simp [C]
  have kC : k ∈ C := by simp [C]
  have vC : v ∈ C := by simp [C]
  have uC : u ∈ C := by simp [C]
  have wC : w ∈ C := by simp [C]
  have zC : z ∈ C := by simp [C]
  have fr := EM _ _ P (fun _ m => AI (by simp [All,m]))
  have fd := DIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fb := BIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fv := VIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fw := WIT _ _ P (fun _ m => AI (by simp [All,m]))
  have fy := P.pin _ s.le (AI (by simp [All]))
  have fW (z) (m : z ∈ C) : f z ≤ x i := ((Cw _ m).trans W).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fy.le)
    (fun l => (P.mono _ (CA m) _ (AI (by simp [All])) l).le.trans fy.le)
  have fK := (P.mono _ (CA dC) _ (CA zC) (dj.trans_le jz)).trans fz
  have fbK := (P.mono _ (CA bC) _ (CA zC) (Pin.lt.trans_le jz)).trans fz
  have Pos : PosCopy (x n) (x 0) C f := ⟨fun _ m _ n => P.mono _ (CA m) _ (CA n),
    fun _ m => P.fix _ (CA m),fun _ m => P.bound _ (CA m),
    fun _ _ _ e m => P.keep _ _ _ e (fun _ i => ⟨CA (m _ i).1,CA (m _ i).2⟩)⟩
  have Bound (a) (H : Reach b a) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Pin.low).le D.bound) H)
  obtain ⟨l,Top⟩ := bounded_reach_top Bound
  have yl := Top.2 Rby
  have lb := Bound _ Top.1
  have CL (a) (m : a ∈ C) := (Cw _ m).trans (W.trans yl)
  have FL (a) (m : a ∈ C) := (fW _ m).trans ((e.shape.le _ s.le).trans yl)
  have CR (a) (m : a ∈ C) (ad : a < d) : a ≤ r := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ ad).elim,(Pin.low.not_gt ad).elim,
      ((Pin.low.trans K.lt).not_gt ad).elim,(dv.not_gt ad).elim,((dv.trans Uu.lt).not_gt ad).elim,
      ((dj.trans_le jz).not_gt ad).elim,((dj.trans h).not_gt ad).elim,Lr _ m ad]
  have Norm := normalize_before_later_origin hreg U dj AJ Act Pos oC dC R B (fun _ m => (Cw _ m).trans W) (fun _ m => (fW _ m).trans (e.shape.le _ s.le))
    B0 nz p rC CR fr wC h.le fd fK fw
  let f' := restoreThrough d f
  have Fd : f' d = d := if_pos le_rfl
  have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
  have fb0 := fb.trans_eq (same _ Pin.low).symm
  have fB' := (same _ Pin.low).trans_lt fbK
  have Fbv : Reach (f b) (f w) := Pos.keep _ _ _ Rbw (fun _ _ => ⟨bC,wC⟩)
  have jb' := Fbv.lower fbK.le fw
  have jr' : Reach (f' b) j := (same _ Pin.low).symm ▸ jb'
  have RowB : SourceRow (o) d (f' b) t δ := AJ fB'
    ((ChainActive.before hreg (.inr Act) jr' (Pin.low.le.trans fb0)).resolve_left
      (Pin.low.trans_le fb0).ne') jr'
  have Rise (S : b < f' b) : PinnedFrom d b (f' b) := Pin.trim hreg S jr'
  have RG' := RG.restrict dv.le (reach_trans Rv Top.1) (lb.trans_lt U.base.bound) lb (.inr Uu)
    (QuietObstruction.safe_succ hreg U Mv Uu (ub.le.trans D.bound))
  have Low (a) (m : a ∈ C) (H : a < b) : a ≤ u := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,(p.le.trans dv.le).trans Uu.le,dv.le.trans Uu.le,(lt_irrefl _ H).elim,
      (K.lt.not_ge H.le).elim,Uu.le,le_rfl,(Pin.lt.trans_le jz).not_gt H |>.elim,
      bjw.not_gt (by assumption) |>.elim,
      ((G.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,H⟩))).trans aV.le).trans Uu.le]
  have fCL (a) (m : a ∈ C) : f' a ≤ l := by
    unfold f' restoreThrough
    split
    exacts [CL _ m,FL _ m]
  have Reset := restore_through_origin_next hreg U D AB Bact K Top lb RG' ub Norm
    oC dC bC kC vC uC Fd fb0 (fv.trans_eq (same _ dv).symm) RowB Rise CL fCL Low
  let g := restoreThrough k f'
  have WB : g w = f w := (show g w = f' w from if_neg (kj.trans h).not_ge).trans (same _ (dj.trans h))
  refine ⟨g,⟨(Reset.restrict FC).mono,fun _ m a => if_pos (a.le.trans K.le),
    (Reset.restrict FC).bound,(Reset.restrict FC).keep⟩,
    if_pos K.le,fw.trans_eq WB.symm,WB.le.trans (fW _ wC),?_⟩
  intro a m aw
  rcases le_or_gt a k with aK|aK
  · exact (show g a = a from if_pos aK).trans_lt (aK.trans_lt kj)
  have az : a ≤ z := H.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,aw⟩))
  have Ef : g a = f a := (show g a = f' a from if_neg aK.not_ge).trans
    (same _ ((Pin.low.trans K.lt).trans aK))
  exact Ef.trans_lt (az.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fz)
    (fun L => (P.mono _ (CA (FC m)) _ (CA zC) L).trans fz))

#print axioms normalize_before_later_origin
#print axioms singleton_origin_compress

end LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin

