import LogicUnity.CrossRepo.DotJointPinsAccumulationPocketCover
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeThrough
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationInnerStops DotJointPinsAccumulationInnerMin DotJointPinsAccumulationPocketCover
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a w k c : Ω}

/-- Protection relative to a single enclosing reach component. The root r
may reach beyond c, but every proper input of the pocket is capped at c. -/
structure PocketThrough (d r c h δ : Ω) : Prop where
  low : r < c
  high : c < h
  level : PrefixLevel r c
  closed : ∀ ⦃u z⦄, r < u → u ≤ c → Reach u z → z ≤ c
  stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ c → c < j → j < l → ChainStop d r v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → c < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → r ≤ x i → x i ≤ c → x i = y i

theorem proper_pocket_through (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a) (D : InnerSeal d r a w k c t) (ch : c < h)
    (L : PrefixLevel d h) (Early : EarlierSourceGeometryFrom (o) d r a t δ)
    (Rows : RowsFrom (o) d r a t δ) (Orig : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a) :
    PocketThrough d r c h δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder c
  have sh := le_of_not_gt (K.2 ch)
  refine ⟨D.after.trans_le (reach_le D.reach), ch, ?_, (fun {_ _} ru uc R => D.cap PB.low.le ru uc R), ?_, ?_⟩
  · obtain ⟨A, AL, AT⟩ := inner_pin_roof_test hreg U PB.low.le D.bound (D.interval hreg U M)
      (first_inner_roof_min hreg U PB.low.le D.after D.reach D.bound Rows)
    refine ⟨insert d (insert r A), ?_, ?_⟩
    · intro z m
      simp only [Finset.mem_insert] at m
      rcases m with rfl | rfl | m
      exacts [D.low.le.trans (reach_le D.reach), D.after.le.trans (reach_le D.reach), AL _ m]
    · intro F I _ _ f P Fix
      exact AT (fun _ m => I (by simp [m])) ⟨P.mono, fun _ m z =>
        Fix _ m (z.le.trans PB.low.le), P.bound, P.keep⟩
        (.inl (Fix _ (I (by simp)) PB.low.le)) (Fix _ (I (by simp)) le_rfl).ge
  · intro v j l rv vc cj jl
    exact D.stop_all hreg U J PB G Mr M Rows rv vc K sh ((le_of_not_gt (K.2 cj)).trans_lt jl)
  · exact fun {_ _ _ _} e V C' Md i rx X =>
      pocket_marked_full hreg U J PB G Mr M D ch L Early Rows Orig e V C' Md i rx X

#print axioms proper_pocket_through
end LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeThrough
