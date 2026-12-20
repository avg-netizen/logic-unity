import LogicUnity.CrossRepo.JointPinsCardinalRelabelExtend

/-!
# Composition and exact faithfulness of the increasing-map action

To read a composite below the nth iterate, retain the inner
prefix through n and the outer one through its value at n.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable (B : EmbeddingAlgebra.{u,v} X) (z : B.A)
local notation "κ" => kappa B z
local notation "U" => fun n => B.act (uWord B z n)

variable (d : Covers B z)

theorem walk_word (l : List ℕ) : walk B z d (strict l) = path B z l := by
  funext x
  obtain ⟨_,m⟩ := d x
  exact walk_at B z d (strict l) (fun _ _ => rfl) m

theorem walk_id : walk B z d (strictMono_id (α:=ℕ)) = id :=
  walk_word B z d []

theorem walk_omit (i : ℕ) : walk B z d (skipAt_mono i) = (U) i :=
  walk_word B z d [i]

theorem walk_eq (h : StrictMono f) (g' : StrictMono g) :
    walk B z d h = walk B z d g' ↔ f = g := by
  refine ⟨fun r => ?_,by rintro rfl; rfl⟩
  funext i
  exact (prefix_iff B z d h g' (i+1)).mp (fun _ _ => congrFun r _) _ (Nat.lt_succ_self i)

theorem walk_comp (h : StrictMono f) (k : StrictMono g) :
    walk B z d (h.comp k) = walk B z d h ∘ walk B z d k := by
  funext x
  obtain ⟨n,t⟩ := d x
  let u := word h (g n)
  let v := word k n
  have r : ∀ i < n, route (u ++ v) i = (f ∘ g) i := by
    intro i p
    rw [route_append,Function.comp_apply,Function.comp_apply]
    exact (congrArg (route u) (match_word k p.le)).trans (match_word h (k p).le)
  have b := (walk_strict B z d k t).trans_eq (walk_axis B z d k n)
  rw [walk_at B z d _ r t,path_append,Function.comp_apply,Function.comp_apply,
    walk_at B z d h (l:=u) (fun _ p => match_word h p.le) b,
    walk_at B z d k (l:=v) (fun _ p => match_word k p.le) t]

theorem walk_fix (h : StrictMono f) (r : ∀ i < n, f i = i)
    {x : X} (t : x < κ n) : walk B z d h x = x :=
  ((prefix_iff B z d h strictMono_id n).mpr r x t).trans (congrFun (walk_id B z d) _)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_omit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_fix
