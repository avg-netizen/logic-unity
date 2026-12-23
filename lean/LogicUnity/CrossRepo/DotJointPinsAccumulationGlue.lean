import LogicUnity.CrossRepo.DotJointPinsAccumulationInnerCross

/-! The maximal-cut criterion isolates two interfaces across the whole reach
component. No intermediate local roof can be a larger thin cut. -/
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationGlue

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsReachLimitGeometryWindow DotJointPinsAccumulationHorizon

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h : Ω}

def HorizonStops (d r h : Ω) :=
  ∀ ⦃v j l⦄, r ≤ v → v ≤ h → h < j → j < l → ChainStop d d v l

def HorizonFixed (d r h δ : Ω) :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → h < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → r ≤ x i → x i ≤ h → x i = y i

theorem no_thin_cut_inside_horizon (P : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) {s : Ω} (rs : r < s) (sh : s ≤ h) :
    ¬ThinProtectedBelow (o) d s t δ :=
  fun Q => sh.not_gt (Q.closed P.low rs G.top.1)

theorem horizon_through (P : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (L : PrefixLevel d h) (ht : h < t)
    (Stop : HorizonStops d r h) (Fix : HorizonFixed d r h δ) :
    ProtectedThrough d h t δ := by
  refine ⟨P.low.le.trans G.longer.le, ht, L, ?_, ?_, ?_⟩
  · intro u z du uh R
    rcases lt_or_ge u r with ur | ru
    · exact (P.closed du ur R).le.trans G.longer.le
    exact G.top.2 (reach_trans ((show Reach r h from G.top.1).lower ru uh) R)
  · intro v j l dv vh hj jl
    rcases lt_or_ge v r with vr | rv
    · exact P.stop dv vr (G.longer.le.trans hj.le) (.inl jl)
    exact Stop rv vh hj jl
  · intro n i x y e V hy Md s dx xh
    rcases lt_or_ge (x i) r with xr | rx
    · exact P.fixed e V (G.longer.le.trans hy.le) Md s dx xr
    exact Fix e V hy Md s rx xh

theorem maximal_horizon_obstruction (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h)
    (Max : ∀ s, ThinProtectedBelow (o) d s t δ → s ≤ r)
    (Level : PrefixLevel d h) :
    ¬HorizonFixed d r h δ ∨ (h < t ∧ ¬HorizonStops d r h) := by
  classical
  by_cases Fix : HorizonFixed d r h δ
  · right
    have H : h < t := G.bound.lt_of_ne fun ht => by
      subst h
      obtain ⟨n, x, y, i, e, H, V, s, B, m, Y⟩ := QuietObstruction.high_witness U
      have W := H.trans_le (e.shape.le _ le_rfl)
      have L := U.limit.1.trans B
      have Z := (U.minimal.local_lower hreg U.base e H V s L m Y).1
      have Md : Marked (Response n x y E E) (y n) d d := by
        by_contra N
        exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
          (B.trans m).le Y N).motion).2 Z W
      rcases lt_or_ge (x i) r with xr | rx
      · exact m.ne (P.fixed e V (G.longer.le.trans W.le) Md s B.le xr)
      exact m.ne (Fix e V W Md s rx (m.le.trans Y))
    refine ⟨H, fun Stop => ?_⟩
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder h
    have T := ThinProtectedBelow.of_through (z₀ := o) (horizon_through hreg P G Level H Stop Fix) K
    exact (G.longer.trans K.lt).not_ge (Max _ T)
  exact .inl Fix

#print axioms no_thin_cut_inside_horizon
#print axioms horizon_through
#print axioms maximal_horizon_obstruction
end LogicUnity.CrossRepo.DotJointPinsAccumulationGlue
