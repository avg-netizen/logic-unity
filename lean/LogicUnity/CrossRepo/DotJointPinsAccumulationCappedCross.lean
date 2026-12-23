import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedMax
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark
import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCross
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationInactiveComponent
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l w : Ω}

open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedMax DotJointPinsAccumulationPlateauDoubleMark
open DotJointPinsAccumulationEndpointTest
/-- Restore through the safe successor of the enclosing root, not just
through the moving root. This handles the short pin at the root while
preserving every tested positive row. -/
theorem capped_fixed_crossing_impossible (U : QuietObstruction q d t δ)
    (dr : d < r) (B : RowBelowCap d r w t δ)
    (R : Reach r h) (hw : h < w) (ht : h ≤ t)
    (Mr : AnyMotion (o) d r) (rl : r < l) (lh : l ≤ h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (rx : x i ≥ r) (xl : x i ≤ l) (ly : l < y i) (yh : y i ≤ h)
    (Md : Marked (Response n x y E E) (y n) d d) (Fix : FixThrough d n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Row : RowGuard d r h δ := fun {_ _ _ _} e V si rx yh R Md =>
    B e V si (yh.trans_lt hw) (yh.trans ht) R Md
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  have kl := le_of_not_gt (K.2 rl)
  have kh := kl.trans lh
  have Safe := QuietObstruction.safe_succ hreg U Mr K (kh.trans ht)
  have Guard := Row.restrict dr.le R
    (ht.trans_lt U.base.bound) le_rfl (.inr K) Safe
  have Below := Guard.fix_below hreg U ht b (fun _ z => B.le_of_lt z)
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans ly
  have yY := e.shape.right _ _ si le_rfl
  have RY := (show Reach r h from R).lower ry.le yh
  obtain ⟨M, ML, MT⟩ := (Row e V si ry.le
    yh RY Md).1
  let T := {o,d,r,k,l,y i} ∪ (M ∪ A)
  have Sub : A ⊆ T := fun _ z => by simp [T,z]
  have dT : d ∈ T := by simp [T]
  have rT : r ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have yT : y i ∈ T := by simp [T]
  obtain ⟨f,P,Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [(botElem_le hreg _).trans_lt (ry.trans yY), dr.trans (ry.trans yY),
      ry.trans yY, kl.trans_lt (ly.trans yY), ly.trans yY, yY, ML _ m,
      (AL _ m).trans_lt (ly.trans yY)])
  have C : PosCopy (x n) d T f := ⟨P.mono, fun _ m z => Z _ m z.le, P.bound, P.keep⟩
  have Fr := MT _ _ P (fun _ z => by simp [T,z])
  have Fk := Guard.raise P.mono rT kT Fr
  have Fd : f d ≤ k := (Z _ dT le_rfl).le.trans (dr.le.trans K.le)
  have Fy := P.pin _ si.le yT
  have Fl := (C.mono _ lT _ yT ly).trans_eq Fy
  let g := restoreThrough k f
  have Q : PosCopy (x n) r A g := by
    refine ⟨fun _ z _ w u => restore_order P.mono kT Fk _ (Sub z) _ (Sub w) u,
      fun _ _ z => if_pos (z.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (C.bound _ kT)))
      exact (show g z = f z from if_neg L.not_ge).trans_lt (C.bound _ (Sub m))
    intro n x y e On
    have Ay := AL _ (On _ le_rfl).2
    have Fyh : f (y n) ≤ h := ((C.mono _ (Sub (On _ le_rfl).2) _ yT (Ay.trans_lt ly)).trans_eq Fy).le.trans
      (xl.trans lh)
    exact Guard.keep hreg U ht e (fun _ j => ⟨Sub (On _ j).1,Sub (On _ j).2⟩)
      C (by simp [T]) dT rT kT Fr Fd (Ay.trans lh) Fyh (Ay.trans_lt (lh.trans_lt B.lt)) Below
  have Gl := AT A (Finset.Subset.refl _) _ _ _ Q (fun _ _ z => if_pos (z.trans K.le))
  rcases kl.eq_or_lt with E | E
  · exact xl.not_gt ((E.symm.trans_le Fk).trans_lt (E.symm ▸ Fl))
  exact xl.not_gt (Gl.trans_lt ((show g l = f l from if_neg E.not_ge).trans_lt Fl))



theorem capped_extend_successor (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (Pr : PlainPrior d r t δ)
    (B : RowBelowCap d r w t δ) (Rw : Reach r w)
    (P : CappedPocket d r s w δ) (sw : s < w) (Ns : Step s)
    (Mr : AnyMotion (o) d r) (NoExact : ∀ k, r < k → NoLift d r k) :
    CappedThrough d r s w δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,C⟩ := Ns
  obtain ⟨a,ca,as',L⟩ := P.level (C.le_of_lt P.low) C.lt
  have ac := le_antisymm (C.le_of_lt as') ca
  have Lev : PrefixLevel r s := ((ac ▸ L : PrefixLevel r c).next C)
  have Stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ s → s < j → j < l → ChainStop d r v l := by
    intro v j l rv vs sj jl
    rcases vs.eq_or_lt with E | vs
    · subst v
      obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
      have kw := le_of_not_gt (K.2 sw)
      have kl := (le_of_not_gt (K.2 sj)).trans_lt jl
      refine ⟨{d,k}, ?_, ?_⟩
      · intro z m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl | rfl
        exacts [dr.trans (P.low.trans (K.lt.trans kl)),kl]
      intro F a f I Q R
      by_contra! df
      have sf := le_of_not_gt fun fs => (lt_irrefl _) (P.closed df fs R)
      have Fd := le_antisymm (reach_le R) sf
      have Dj := (U.limit.reach hreg U.lt.le).2.lower (dr.trans (P.low.trans K.lt)).le
        (kw.trans wt)
      have Rf : Reach s (f k) := Fd ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp),I (by simp)⟩)
      have H := (Q.mono _ (I (by simp)) _ (I (by simp)) (dr.trans (P.low.trans K.lt)))
      exact no_step_of_reach Rf (Fd ▸ H) ⟨c,C⟩
    exact P.stop rv vs sj.le (.inl jl)
  refine ⟨P.low, sw, Lev, ?_, Stop, ?_⟩
  · intro u z ru us R
    rcases us.eq_or_lt with E | E
    · subst u
      exact le_of_not_gt fun H => no_step_of_reach R H ⟨c,C⟩
    exact (P.closed ru E R).le
  intro n i x y e V sy Md si rx xs yw
  rcases xs.eq_or_lt with X | X
  · refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := X.symm.trans_lt M
    have yY := e.shape.right _ _ si le_rfl
    have yt := yw.le.trans wt
    have Fix : FixThrough d n x y := by
      by_contra No
      obtain ⟨A, AL, AT⟩ := Stop rx X.le Y yY
      obtain ⟨D, DL, DT⟩ := NoExact _ (P.low.trans (Y.trans yY))
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have r's := le_of_not_gt (K.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K)
        (r's.trans (sw.le.trans wt))
      let T := {d,r,r',y i} ∪ (A ∪ D)
      have Sub : A ∪ D ⊆ T := Finset.subset_union_right
      have dy := dr.trans (P.low.trans Y)
      obtain ⟨f, _, Q, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
        intro z m
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with (rfl | rfl | rfl | rfl) | m | m
        exacts [dy.trans yY,(P.low.trans Y).trans yY,r's.trans_lt (Y.trans yY),yY,AL _ m,DL _ m])
      have Fr := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
        (DT (Finset.subset_union_right.trans Sub) Q)
      have A' := Pr _ db Fr (R.lower Fr.le rx)
      have Map := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fs := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact plain_root_has_no_outpin hreg U db A' Fd (Fs.trans sw) wt Map.reach ⟨db,Fd,_,Map⟩
    exact capped_fixed_crossing_impossible hreg U dr B (Rw.lower (P.low.trans Y).le yw.le)
      yw yt Mr P.low Y.le Lev e V si rx X.le Y le_rfl Md Fix
  exact P.fixed e V sy.le Md si rx X yw

theorem capped_max_nonstep (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (Pr : PlainPrior d r t δ)
    (B : RowBelowCap d r w t δ) (Rw : Reach r w)
    (P : CappedPocket d r s w δ) (sw : s < w) (Mr : AnyMotion (o) d r)
    (NoExact : ∀ k, r < k → NoLift d r k)
    (Max : ∀ u, CappedPocket d r u w δ → u ≤ s) : ¬Step s := by
  intro N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact K.lt.not_ge (Max _ (CappedPocket.of_through
    (capped_extend_successor hreg U dr wt Pr B Rw P sw N Mr NoExact) K))

#print axioms capped_fixed_crossing_impossible
#print axioms capped_max_nonstep
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedCross
