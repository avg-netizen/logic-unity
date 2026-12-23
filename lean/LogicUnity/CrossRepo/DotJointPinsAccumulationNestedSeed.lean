import LogicUnity.CrossRepo.DotJointPinsAccumulationActiveFrontier
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationSafeRootRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

/-- The cut itself is fixed on every later marked row. This is enough
to seed the nested open interval, with no new interior hypothesis. -/
theorem relative_cut_marked_fixed (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (sh : s < h) (lh : l ≤ h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = s) (Md : Marked (Response n x y E E) (y n) d d) : x i = y i := by
  classical
  refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
  have sy := X.symm.trans_lt M
  have yY := e.shape.right _ _ si le_rfl
  have dx := (PB.low.trans P.low).le.trans_eq X.symm
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans dx) (X.trans_le (P.bound.trans G.bound))
  have Fix : FixThrough d n x y := by
    by_contra No
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨p,K⟩ := exists_covBy_of_noMaxOrder r
    have ps := le_of_not_gt (K.2 P.low)
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (ps.trans (P.bound.trans G.bound))
    let F : Finset Ω := {d,r,p,y i}
    obtain ⟨f, _, Q, df, fx, R, Fy⟩ := rising_replies hreg U e V si ((PB.low.trans P.low).trans sy)
      yt Md No F (by
        intro z m
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl | rfl | rfl | rfl
        exacts [(PB.low.trans (P.low.trans sy)).trans yY,(P.low.trans sy).trans yY,
          ps.trans_lt (sy.trans yY),yY])
    have R' : Reach (f d) s := X ▸ R
    exact (source_after_relative_cut hreg PB P le_rfl df R').elim
      (fun E => by
        have Pin : DirectPin r (f r) (f p) := E ▸ D.map Q (by simp [F]) (by simp [F]) (by simp [F])
        have fr := Q.mono _ (by simp [F]) _ (by simp [F]) PB.low
        rw [E] at fr
        have H := (Q.mono _ (by simp [F]) _ (by simp [F]) (P.low.trans sy)).trans_eq (Fy.trans X)
        exact no_pin_from_enclosing_root hreg U PB G fr (H.trans sh) ⟨PB.low,fr,_,Pin⟩)
      (fun H => (fx.trans_eq X).not_ge H)
  rcases le_or_gt (y i) l with yl | ly
  · have R := (show Reach s l from S.top.1).lower sy.le yl
    have A := (relative_cut_plain hreg U PB G P sh) e V si sy.le (yl.trans S.bound) R Md
    exact M.ne (A.2 _ si.le X.le)
  rcases le_or_gt (y i) h with yh | hy
  · exact no_fixed_base_relative_cap_crossing hreg U PB G Mr (P.low.trans S.longer) lh Lev
      e V si (P.low.le.trans_eq X.symm) (X.trans_le S.longer.le) ly yh Md Fix
  obtain ⟨A, AL, AT⟩ := Outer
  let F := {h,y i} ∪ A
  obtain ⟨f, Q, Z⟩ := Fix F (by
    intro z b
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    rcases b with (rfl | rfl) | b
    exacts [hy.trans yY,yY,(AL _ b).trans_lt (hy.trans yY)])
  have C : PosCopy (x n) d F f := ⟨Q.mono,fun _ m z => Z _ m z.le,Q.bound,Q.keep⟩
  have Fh := AT F Finset.subset_union_right _ _ _ C Z
  exact sh.le.not_gt (Fh.trans_lt ((Q.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
    ((Q.pin _ si.le (by simp [F])).trans X)))

theorem nested_seed (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (sh : s < h) (lh : l ≤ h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h) {k : Ω} (K : s ⋖ k) :
    PocketBelow d s k l δ where
  low := K.lt
  bound := le_of_not_gt (K.2 S.longer)
  closed := fun _ _ su uk _ => (su.not_ge (K.le_of_lt uk)).elim
  level := fun _ _ uk => ⟨s,K.le_of_lt uk,K.lt,PrefixLevel.base _⟩
  stop := fun _ _ _ su uk _ _ => (le_antisymm (K.le_of_lt uk) su) ▸ ChainStop.base d s _
  fixed := fun _ _ _ _ e V _ Md si sx xk =>
    relative_cut_marked_fixed hreg U PB G P S sh lh Mr Lev Outer e V si
      (le_antisymm (K.le_of_lt xk) sx) Md

#print axioms relative_cut_marked_fixed
#print axioms nested_seed
end LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed
