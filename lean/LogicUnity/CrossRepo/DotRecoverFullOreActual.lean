import LogicUnity.CrossRepo.DotRecoverFullOreClosure
import LogicUnity.CrossRepo.DotRecoverFullRangeIntersection
import LogicUnity.CrossRepo.RoadRecoverRank
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotRecoverFullOreActual
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullOreAge DotRecoverFullOreClosure DotRecoverFullRangeIntersection
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

noncomputable def actual (z : Self ho) : Action Code (Set.Iio o) where
  act w := (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w)
  app := Code.app
  strict w := (universeAlgebra ho).act_strictMono _
  braid a b x := (universeAlgebra ho).act_app _ _ _
  range_eq a x := selfApp_range _ x

noncomputable def indexAction (H : AppDyadicCritical.Leveled) (w : Code) (n : ℕ) : ℕ :=
  RealizeQiComparison.index H (.app w (RealizeQiComparison.numeral n))

/-- Common named subaction at two unrelated ranks. -/
noncomputable def sharedNames (z : Self ho) (z' : Self ho') : Shared (actual z) (actual z') ℕ where
  map := indexAction (levelled z)
  left := gamma (universeAlgebra ho) z
  right := gamma (universeAlgebra ho') z'
  order i j := (RealizeAbstractTables.strict (universeAlgebra ho) z).lt_iff_lt.trans
    (RealizeAbstractTables.strict (universeAlgebra ho') z').lt_iff_lt.symm
  left_act a n := by
    change (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z a) (gamma (universeAlgebra ho) z n)=
      gamma (universeAlgebra ho) z (indexAction (levelled z) a n)
    exact RealizeQiUniversality.action (levelled z) z (universeLaws ho) a n
  right_act a n := by
    change (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' a) (gamma (universeAlgebra ho') z' n)=
      gamma (universeAlgebra ho') z' (indexAction (levelled z) a n)
    exact RealizeQiUniversality.action (levelled z) z' (universeLaws ho') a n
  apps := rfl

/-- Every tuple whose individual points map to named critical
points by some compiler code has rank-independent full signed
observations for ALL mixed compiler codes at once, including
arbitrary partial inverses. No common-code hypothesis is needed. -/
theorem named_localization_transfer (z : Self ho) (z' : Self ho') {ι : Type*}
    (x : ι→Set.Iio o)
    (H : ∀ i,∃ w n,(actual z).act w (x i)=gamma (universeAlgebra ho) z n) :
    ∃ y : ι→Set.Iio o',
      (∀ i,∃ w n,(actual z').act w (y i)=gamma (universeAlgebra ho') z' n) ∧
      (∀ i j,x i<x j↔y i<y j) ∧
      ∀ w i j,(actual z).act w (x i)=x j↔(actual z').act w (y i)=y j :=
  (sharedNames z z').localization_transfer x H

/-- Exact full named-localized observation class, not a
one-directional embedding, on all program codes. -/
def LocalizedObserves (z : Self ho) {ι : Type*} (W : Set Code) (P : Pattern ι) : Prop :=
  ∃ x : ι→Set.Iio o,(∀ i,∃ w n,(actual z).act w (x i)=gamma (universeAlgebra ho) z n) ∧
    Shows (universeComp ho) z W P x

theorem named_localized_iff (z : Self ho) (z' : Self ho') {ι : Type*}
    (W : Set Code) (P : Pattern ι) :
    LocalizedObserves z W P↔LocalizedObserves z' W P := by
  constructor
  · rintro ⟨x,H,S⟩
    obtain ⟨y,Y,O,E⟩:=named_localization_transfer z z' x H
    exact ⟨y,Y,fun i j=>(O i j).symm.trans (S.1 i j),fun w M i j=>(E w i j).symm.trans (S.2 w M i j)⟩
  · rintro ⟨x,H,S⟩
    obtain ⟨y,Y,O,E⟩:=named_localization_transfer z' z x H
    exact ⟨y,Y,fun i j=>(O i j).symm.trans (S.1 i j),fun w M i j=>(E w i j).symm.trans (S.2 w M i j)⟩

/-- The localization is genuinely closed under all partial
inverses within the actual ordinal rank. -/
theorem named_inverse (z : Self ho) (w : Code) {x : Set.Iio o}
    (H : ∃ a n,(actual z).act a ((actual z).act w x)=gamma (universeAlgebra ho) z n) :
    ∃ a n,(actual z).act a x=gamma (universeAlgebra ho) z n := by
  exact inverse (sharedNames z z) Code.comp (fun a b x=>(universeComp ho).act_comp _ _ _) w H

#print axioms actual
#print axioms named_localization_transfer
#print axioms named_localized_iff
#print axioms named_inverse
end LogicUnity.CrossRepo.DotRecoverFullOreActual
