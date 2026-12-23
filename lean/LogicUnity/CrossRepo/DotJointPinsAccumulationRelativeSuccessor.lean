import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeSuccessor
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationSafeRootRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h : Ω}

theorem extend_relative_successor (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (Ns : Step s)
    (Mr : AnyMotion (o) d r) (Outer : PrefixLevel d h) :
    PocketThrough d r s h δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,C⟩ := Ns
  obtain ⟨a, ca, as', L⟩ := P.level (C.le_of_lt P.low) C.lt
  have ac := le_antisymm (C.le_of_lt as') ca
  have Lev : PrefixLevel r s := ((ac ▸ L : PrefixLevel r c).next C)
  have Stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ s → s < j → j < l → ChainStop d r v l := by
    intro v j l rv vs sj jl
    rcases vs.eq_or_lt with E | vs
    · subst v
      obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
      have kh := le_of_not_gt (K.2 sh)
      have kl := (le_of_not_gt (K.2 sj)).trans_lt jl
      refine ⟨{d,k}, ?_, ?_⟩
      · intro z m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl | rfl
        exacts [PB.low.trans (P.low.trans (K.lt.trans kl)),kl]
      intro F a f I Q R
      by_contra! df
      have sf := le_of_not_gt fun fs => (lt_irrefl _) (P.closed df fs R)
      have Fd := le_antisymm (reach_le R) sf
      have Dj := (U.limit.reach hreg U.lt.le).2.lower (PB.low.trans (P.low.trans K.lt)).le
        (kh.trans G.bound)
      have Rf : Reach s (f k) := Fd ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp),I (by simp)⟩)
      have H := (Q.mono _ (I (by simp)) _ (I (by simp)) (PB.low.trans (P.low.trans K.lt)))
      exact no_step_of_reach Rf (Fd ▸ H) ⟨c,C⟩
    exact P.stop rv vs sj.le (.inl jl)
  refine ⟨P.low, sh, Lev, ?_, Stop, ?_⟩
  · intro u z ru us R
    rcases us.eq_or_lt with E | E
    · subst u
      exact le_of_not_gt fun H => no_step_of_reach R H ⟨c,C⟩
    exact (P.closed ru E R).le
  intro n i x y e V sy Md si rx xs
  rcases xs.eq_or_lt with X | X
  · refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := X.symm.trans_lt M
    have yY := e.shape.right _ _ si le_rfl
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx)) (X.trans_le (P.bound.trans G.bound))
    have Fix : FixThrough d n x y := by
      by_contra No
      obtain ⟨A, AL, AT⟩ := Stop rx X.le Y yY
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have r's := le_of_not_gt (K.2 P.low)
      have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (P.bound.trans G.bound))
      let T := {d,r,r',y i} ∪ A
      have dy := PB.low.trans (P.low.trans Y)
      obtain ⟨f, _, Q, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
        intro z m
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with (rfl | rfl | rfl | rfl) | m
        exacts [dy.trans yY,(P.low.trans Y).trans yY,r's.trans_lt (Y.trans yY),yY,AL _ m])
      have Fd := le_antisymm (AT Finset.subset_union_right Q R) (PB.source_above rx db R)
      have Pin : DirectPin r (f r) (f r') := Fd ▸ D.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have fr := Q.mono _ (by simp [T]) _ (by simp [T]) PB.low
      rw [Fd] at fr
      have py := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact no_pin_from_enclosing_root hreg U PB G fr (py.trans sh) ⟨PB.low,fr,_,Pin⟩
    rcases le_or_gt (y i) h with Yh | Hy
    · exact no_fixed_base_relative_cap_crossing hreg U PB G Mr P.low P.bound Lev
        e V si rx X.le Y Yh Md Fix
    obtain ⟨A, AL, AT⟩ := Outer
    let T := {h,y i} ∪ A
    obtain ⟨f,Q,Z⟩ := Fix T (by
      intro z b
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with (rfl | rfl) | b
      exacts [Hy.trans yY,yY,(AL _ b).trans_lt (Hy.trans yY)])
    have CP : PosCopy (x n) d T f := ⟨Q.mono, fun _ m z => Z _ m z.le, Q.bound, Q.keep⟩
    have Fh := AT T Finset.subset_union_right _ _ _ CP Z
    exact P.bound.not_gt (Fh.trans_lt ((Q.mono _ (by simp [T]) _ (by simp [T]) Hy).trans_eq
      ((Q.pin _ si.le (by simp [T])).trans X)))
  exact P.fixed e V sy.le Md si rx X

theorem maximal_relative_cut_nonstep (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (Mr : AnyMotion (o) d r)
    (Outer : PrefixLevel d h) (Max : ∀ u, PocketBelow d r u h δ → u ≤ s) :
    ¬Step s := by
  intro N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact K.lt.not_ge (Max _ (PocketBelow.of_through
    (extend_relative_successor hreg U PB G P sh N Mr Outer) K))

#print axioms extend_relative_successor
#print axioms maximal_relative_cut_nonstep
end LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeSuccessor
