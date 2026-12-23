import LogicUnity.CrossRepo.DotJointPinsAccumulationPocketSeal
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPocketCover
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationInnerStops DotJointPinsAccumulationInnerMin DotJointPinsAccumulationPocketSeal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a w k c : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- A proper pocket fixes marked coordinates even when their proposed
outputs leave the enclosing component. Only the whole-component stop
still has the stronger original-base conclusion. -/
theorem pocket_marked_full (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a) (D : InnerSeal d r a w k c t) (ch : c < h)
    (Level : PrefixLevel d h) (Early : EarlierSourceGeometryFrom (o) d r a t δ)
    (Rows : RowsFrom (o) d r a t δ) (Orig : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (e : E n x y) (V : y n < δ) (C' : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (rx : r ≤ x i) (X : x i ≤ c) : x i = y i := by
  classical
  rcases le_or_gt (y i) h with yh | hy
  · exact pocket_marked_fixed hreg U J PB G Mr M D ch.le Early Rows Orig e V C' Md s rx X yh
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hc := X.trans ch.le
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans (PB.low.le.trans rx)) (X.trans D.bound)
  have yY := e.shape.right _ _ s le_rfl
  have N : ¬FixThrough d n x y := by
    intro H
    obtain ⟨A, AL, AT⟩ := Level
    let F := {h,y i} ∪ A
    obtain ⟨f, P, Z⟩ := H F (by
      intro z b
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with (rfl | rfl) | b
      exacts [hy.trans yY,yY,(AL _ b).trans_lt (hy.trans yY)])
    have Q : PosCopy (x n) d F f := ⟨P.mono,fun _ m z => Z _ m z.le,P.bound,P.keep⟩
    have Fh := AT F Finset.subset_union_right _ _ _ Q Z
    exact hc.not_gt (Fh.trans_lt ((Q.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
      (P.pin _ s.le (by simp [F]))))
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder c
  have jh := le_of_not_gt (K.2 ch)
  obtain ⟨T, TL, TT⟩ := D.stop_all hreg U J PB G Mr M Rows rx X K jh (jh.trans_lt (hy.trans yY))
  obtain ⟨A, AL, AT⟩ := inner_pin_roof_test hreg U PB.low.le D.bound (D.interval hreg U M)
    (first_inner_roof_min hreg U PB.low.le D.after D.reach D.bound Rows)
  let F := {d,r,c,y i} ∪ (T ∪ A)
  have dy := PB.low.trans (G.longer.trans hy)
  obtain ⟨f, P, Q, db, _, R, Fy⟩ := rising_replies hreg U e V s dy Y Md N F (by
    intro z m
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m | m
    exacts [dy.trans yY,G.longer.trans (hy.trans yY),ch.trans (hy.trans yY),yY,TL _ m,(AL _ m).trans_lt C'])
  have Df := le_antisymm (TT (fun _ z => by simp [F,z]) Q R) (PB.source_above rx db R)
  have Fr := Df.ge.trans (Q.mono _ (by simp [F]) _ (by simp [F]) PB.low).le
  have Fc := AT (fun _ z => by simp [F,z]) Q (.inr (Df.symm ▸ Mr)) Fr
  exact False.elim (X.not_gt (Fc.trans_lt ((Q.mono _ (by simp [F]) _ (by simp [F]) (ch.trans hy)).trans_eq Fy)))

#print axioms pocket_marked_full
end LogicUnity.CrossRepo.DotJointPinsAccumulationPocketCover
