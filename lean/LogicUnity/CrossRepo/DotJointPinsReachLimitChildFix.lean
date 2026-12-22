import LogicUnity.CrossRepo.DotJointPinsReachLimitChildKeep
import LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitChildFix
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginReset
open DotJointPinsReachLimitSingleOrigin DotJointPinsReachLimitChildKeep
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ v l k c : Ω}

theorem singleton_child_fix (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (AB : SourceRowsBefore (o) d b t δ) (AV : SourceRowsBefore (o) d v t δ)
    (Act : AnyMotion (o) d b) (Pin : OneOrigin d b v)
    (NC : ¬ReachCofinal v v) (RS : SourceRow (o) d v t δ)
    (K : v ⋖ k) (Top : IsGreatest {z | Reach v z} l) (B : l ≤ t)
    (Bound : ∀ z < c, z ≤ l) : TwinFix d b v k c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Mv := Pin.pin.active hreg Act
  have dv := Pin.pin.low.trans Pin.pin.lt
  have vl := reach_le (show Reach v l from Top.1)
  let Mbounds (w) (R : Reach b w) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Pin.pin.low).le D.bound) R)
  obtain ⟨bl,BTop⟩ := bounded_reach_top Mbounds
  have lbl := BTop.2 (reach_trans Pin.pin.reach Top.1)
  have blt := Mbounds _ BTop.1
  obtain ⟨bk,BK⟩ := exists_covBy_of_noMaxOrder b
  have bkv := (le_of_not_gt (BK.2 Pin.pin.lt)).lt_of_ne fun e =>
    QuietObstruction.safe_succ hreg U Act BK (e.le.trans (vl.trans B)) (e.symm ▸ Mv)
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro n x y i e h roofLt s gv Md Mb Root
    have Y := Bound _ roofLt
    have eps := (Y.trans B).trans_lt U.base.bound
    have yr := (e.shape.right _ _ s le_rfl).le.trans Y
    have Rvy := Reach.lower Top.1 gv yr
    obtain ⟨VM,Same⟩ := singleton_child_agreement hreg Pin NC K RS e eps s Rvy (yr.trans B) Md Mb
    obtain ⟨i₀,s₀,lo,hi⟩ := Root
    have readEq := Same _ s₀.le hi
    intro F LF
    obtain ⟨r,B0,nz,rd,Flo,C,CL,CM⟩ := QuietObstruction.earlier_test hreg U e eps s
      (dv.le.trans gv) (yr.trans B) F
    let S := insert d (F.filter (· < b))
    have SE := Finset.insert_nonempty d (F.filter (· < b))
    have SB : S.max' SE < b := (Finset.mem_insert.mp (S.max'_mem SE)).elim
      (fun e => e.trans_lt Pin.pin.low) (fun e => (Finset.mem_filter.mp e).2)
    obtain ⟨u,SU,ub,Ru,RowU⟩ := D.tail _ SB
    have du := (S.le_max' _ (Finset.mem_insert_self _ _)).trans_lt SU
    have Au := (ChainActive.before hreg (.inr Act) Ru du.le).resolve_left du.ne'
    obtain ⟨uk,UK⟩ := exists_covBy_of_noMaxOrder u
    have ukb := (le_of_not_gt (UK.2 ub)).lt_of_ne fun e => D.cofinal.no_step ⟨_,e ▸ UK⟩
    have Ruy := reach_trans Ru (reach_trans Pin.pin.reach Rvy)
    obtain ⟨M₁,L₁,T₁⟩ := (RowU e eps s (reach_le Ruy) (yr.trans B) Ruy Md).1
    obtain ⟨M₂,L₂,T₂⟩ := Md
    obtain ⟨M₃,L₃,T₃⟩ := Mb
    obtain ⟨M₄,L₄,T₄⟩ := VM
    let G := {o,r,d,u,uk,b,bk,v,k,y i₀,y i} ∪ F
    let H := G ∪ (C ∪ (M₁ ∪ (M₂ ∪ (M₃ ∪ M₄))))
    have GH : G ⊆ H := Finset.subset_union_left
    have FG : F ⊆ G := Finset.subset_union_right
    have FH := FG.trans GH
    have Gf (z) (m : z ∈ G) : z < y n := by
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [botElem_le hreg _ |>.trans_lt (dv.trans (K.lt.trans h)),
        rd.le.trans_lt (dv.trans (K.lt.trans h)),dv.trans (K.lt.trans h),
        ub.trans (Pin.pin.lt.trans (K.lt.trans h)),ukb.trans (Pin.pin.lt.trans (K.lt.trans h)),
        Pin.pin.lt.trans (K.lt.trans h),bkv.trans (K.lt.trans h),K.lt.trans h,h,
        e.shape.right _ _ s₀ le_rfl,e.shape.right _ _ s le_rfl,LF _ m]
    obtain ⟨f,P⟩ := e.respond H (by
      intro z m
      simp only [H,Finset.mem_union] at m
      rcases m with m|m|m|m|m|m
      exacts [Gf _ m,CL _ m,L₁ _ m,L₂ _ m,L₃ _ m,L₄ _ m])
    have fr := CM _ _ P (fun _ m => by simp [H,m])
    have fu := T₁ _ _ P (fun _ m => by simp [H,m])
    have fd := T₂ _ _ P (fun _ m => by simp [H,m])
    have fb := T₃ _ _ P (fun _ m => by simp [H,m])
    have fv := T₄ _ _ P (fun _ m => by simp [H,m])
    have dG : d ∈ G := by simp [G]
    have rG : r ∈ G := by simp [G]
    have oG : o ∈ G := by simp [G]
    have bG : b ∈ G := by simp [G]
    have bkG : bk ∈ G := by simp [G]
    have vG : v ∈ G := by simp [G]
    have kG : k ∈ G := by simp [G]
    have uG : u ∈ G := by simp [G]
    have ukG : uk ∈ G := by simp [G]
    have yG : y i₀ ∈ G := by simp [G]
    have pG := P.pin _ s₀.le (GH yG)
    have fbk : f b ≤ k := (lo.trans (e.shape.le _ s₀.le)).eq_or_lt.elim
      (fun E => (congrArg f E).le.trans (pG.le.trans hi))
      (fun L => (P.mono _ (GH bG) _ (GH yG) L).le.trans (pG.le.trans hi))
    let Pos : PosCopy (x n) (x 0) G f := ⟨fun _ m _ p => P.mono _ (GH m) _ (GH p),
      fun _ m => P.fix _ (GH m),fun _ m => P.bound _ (GH m),
      fun _ _ _ e m => P.keep _ _ _ e (fun _ r => ⟨GH (m _ r).1,GH (m _ r).2⟩)⟩
    have P0 := Pin.pin.pin.choose_spec.pull (reach_refl _) Pin.pin.lt K
    have P1 := P0.map Pos bG vG kG
    have Cf := P1.cofinal (Pos.mono _ bG _ vG Pin.pin.lt)
    have fbv : f b < v := by
      apply lt_of_not_ge
      intro a
      rcases a.eq_or_lt with e|e
      · exact NC (e.symm ▸ Cf)
      exact Cf.no_step ⟨_,((le_of_not_gt (K.2 e)).antisymm fbk) ▸ K⟩
    have fdv := (Pos.mono _ dG _ bG Pin.pin.low).trans fbv
    have LG (z) (m : z ∈ G) := (Gf _ m).le.trans Y
    have fL (z) (m : z ∈ G) := (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans Y)
    have CR (z) (m : z ∈ G) (zd : z < d) : z ≤ r := by
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,(du.not_gt zd).elim,
        ((du.trans UK.lt).not_gt zd).elim,(Pin.pin.low.not_gt zd).elim,
        ((Pin.pin.low.trans BK.lt).not_gt zd).elim,(dv.not_gt zd).elim,
        ((dv.trans K.lt).not_gt zd).elim,((Pin.pin.low.le.trans (lo.trans (e.shape.le _ s₀.le))).not_gt zd).elim,
        ((dv.le.trans gv).not_gt zd).elim,Flo _ m zd]
    have Nv := normalize_before_later_origin hreg U dv AV Mv Pos oG dG Top.1 B LG fL
      B0 nz rd rG CR fr vG le_rfl fd fdv fv
    let f' := restoreThrough d f
    have f'd : f' d = d := if_pos le_rfl
    have same (a) (m : d < a) : f' a = f a := if_neg m.not_ge
    have BR : Reach (f' b) v := (same _ Pin.pin.low).symm ▸ P1.reach.lower fbv.le fv
    have bup := fb.trans_eq (same _ Pin.pin.low).symm
    have Active' := (ChainActive.before hreg (.inr Mv) BR
      (Pin.pin.low.le.trans bup)).resolve_left (Pin.pin.low.trans_le bup).ne'
    have Srow := AV ((same _ Pin.pin.low).trans_lt fbv) Active' BR
    have Rise (e : b < f' b) := Pin.pin.trim hreg e BR
    have RG := RowU.restrict du.le (reach_trans Ru BTop.1) (blt.trans_lt U.base.bound) blt (.inr UK)
      (QuietObstruction.safe_succ hreg U Au UK (ukb.le.trans D.bound))
    have LoG (z) (m : z ∈ G) (zb : z < b) : z ≤ uk := by
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [botElem_le hreg _,(rd.le.trans du.le).trans UK.le,du.le.trans UK.le,UK.le,le_rfl,
        (lt_irrefl _ zb).elim,(BK.lt.not_ge zb.le).elim,(Pin.pin.lt.not_ge zb.le).elim,
        ((Pin.pin.lt.trans K.lt).not_ge zb.le).elim,
        ((lo.trans (e.shape.le _ s₀.le)).not_gt zb).elim,((Pin.pin.lt.le.trans gv).not_gt zb).elim,
        ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,zb⟩))).trans SU.le).trans UK.le]
    have imgL (z) (h : z ∈ G) : f' z ≤ bl := by
      unfold f' restoreThrough
      split
      exacts [(LG _ h).trans lbl,(fL _ h).trans lbl]
    have Re := restore_through_origin_next hreg U D AB Act BK BTop blt RG ukb Nv
      oG dG bG bkG uG ukG f'd bup (fu.trans_eq (same _ du).symm) Srow Rise
      (fun _ h => (LG _ h).trans lbl) imgL LoG
    let g := restoreThrough bk f'
    have eqhigh (a) (L : bk < a) : g a = f a :=
      (show g a = f' a from if_neg L.not_ge).trans (same _ ((Pin.pin.low.trans BK.lt).trans L))
    have Re' : PosCopy (x n) b G g := ⟨Re.mono,fun _ _ h => if_pos (h.le.trans BK.le),Re.bound,Re.keep⟩
    have gb : g b = b := if_pos BK.le
    have gv := fv.trans_eq (eqhigh _ bkv).symm
    have gk := le_of_not_gt (K.2 (gv.trans_lt (Re'.mono _ vG _ kG K.lt)))
    have xnK := lt_of_not_ge fun r => h.not_ge ((Same _ le_rfl r).symm.le.trans r)
    have x0 := (Nat.zero_le i₀).eq_or_lt.elim
      (fun e => (congrArg x e).le.trans hi) (fun a => (e.shape.left _ _ a s₀.le).le.trans hi)
    let out := restoreThrough k g
    refine ⟨out,⟨fun _ m _ p => restore_order Re'.mono kG gk _ (FG m) _ (FG p),
      fun _ _ a => if_pos (a.le.trans x0),?_,?_,?_⟩,fun _ _ h => if_pos h⟩
    · intro a r m
      by_cases L : y a ≤ k
      · exact (show out (y a) = y a from if_pos L).trans (Same _ r ((e.shape.le _ r).trans L)).symm
      have K' := lt_of_not_ge L
      exact (show out (y a) = g (y a) from if_neg L).trans
        ((eqhigh _ (bkv.trans (K.lt.trans K'))).trans (P.pin _ r (FH m)))
    · intro z m
      rcases le_or_gt z k with a|a
      · exact (show out z = z from if_pos a).trans_lt (a.trans_lt xnK)
      exact (show out z = g z from if_neg a.not_ge).trans_lt (Re'.bound _ (FG m))
    intro n' x' y' e' a
    have m := FG (a _ le_rfl).2
    exact singleton_child_keep hreg U D AB Act Pin NC RS K Top.1 B Re' dG bG kG vG gb gv e'
      (fun _ r => ⟨FG (a _ r).1,FG (a _ r).2⟩) (LG _ m)
      ((Re'.bound _ m).le.trans ((e.shape.le _ le_rfl).trans Y)) (Gf _ m)
      (ih _ roofLt (fun _ L => L.le.trans Y))

#print axioms singleton_child_fix

end LogicUnity.CrossRepo.DotJointPinsReachLimitChildFix

