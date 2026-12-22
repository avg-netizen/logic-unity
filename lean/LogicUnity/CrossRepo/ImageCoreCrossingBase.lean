import LogicUnity.CrossRepo.ImageCoreCrossingNew

/-!
# Greatest cuts and local reach with no size restriction
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

/-- The left endpoint of the interval of labels containing t. -/
structure CutBase (a t : Ω) : Prop where
  cut : Cut a
  le : a ≤ t
  greatest : ∀ p, Cut p → p ≤ t → p ≤ a

theorem cut_base (t : Ω) : ∃ a, CutBase a t := by
  let S := {a | ∀ p, Cut p → p ≤ t → p ≤ a}
  have i : t ∈ S := fun _ _ h => h
  let a := wellFounded_lt.min S ⟨_,i⟩
  have k : a ∈ S := wellFounded_lt.min_mem S _
  refine ⟨a,?_,wellFounded_lt.min_le i,k⟩
  rintro zs n h w ⟨v,j,u⟩ y m
  have l : v ∉ S := fun e => wellFounded_lt.not_lt_min S e u
  change ¬∀ p, Cut p → p ≤ t → p ≤ v at l
  push Not at l
  obtain ⟨p,c,s,b⟩ := l
  exact (c h w ⟨v,j,b⟩ _ m).trans_le (k p c s)

theorem CutBase.unique (B : CutBase a t) (J : CutBase b t) : a = b :=
  le_antisymm (J.greatest _ B.cut B.le) (B.greatest _ J.cut J.le)

include reg

theorem CutBase.confined (B : CutBase a t) (C : Cut x) (tx : t < x) : Confined a x t :=
  confined_of_connected reg C (B.le.trans_lt tx) tx
    (fun p i j k => i.not_ge (B.greatest p k j))

theorem Cut.unit_after (C : Cut a) (U : UnitLoss reg a t) (l : a ≤ t) : Cut t := by
  rintro zs n h w e y m
  by_contra! u
  obtain ⟨b,j,_,_,_,q,v,k⟩ := crossing_drop h w e m u
  have ab := le_of_not_gt fun g => (l.trans u).not_gt (C h w ⟨_,j,g⟩ _ m)
  apply U
  intro F low
  obtain ⟨f,r,s⟩ := k F (fun _ i => le_of_not_gt fun b => (cov_step reg _).2 b (low _ i))
  exact ⟨f,posCopy_mono_param ab r,fun _ i => (s _ i).trans_lt v⟩

theorem CutBase.reach (B : CutBase a t) : Reach a t := by
  refine ⟨B.le,ImageCoreCrestNextLoss.local_of_no_unitLoss reg ?_⟩
  intro p i j
  by_contra v
  have u : UnitLoss reg a p := v
  have m := cov_step reg p
  exact (i.trans_lt m.1).not_ge (B.greatest _ (Cut.unit_after reg B.cut (u.step reg)
    (i.trans m.1.le)) (le_of_not_gt (m.2 j)))

theorem CutBase.types (B : CutBase a t) (lo : ∀ z ∈ xs, z < a) :
    Fact (xs ++ [t]) l ↔ Fact (xs ++ [a]) l :=
  cut_interval B.cut (B.reach reg) le_rfl B.le lo

#print axioms cut_base
#print axioms CutBase.unique
#print axioms CutBase.confined
#print axioms Cut.unit_after
#print axioms CutBase.reach
#print axioms CutBase.types

end LogicUnity.CrossRepo.ImageCoreCofinalLift
