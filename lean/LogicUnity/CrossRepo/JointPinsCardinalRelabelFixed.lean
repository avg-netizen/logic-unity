import LogicUnity.CrossRepo.JointPinsCardinalRelabelWalk

/-!
# Exact action on the entire carrier from a finite prefix

Factoring off a tail with high critical point reduces an
arbitrary increasing relabeling to finitely many omissions.
No separate continuity of the chart is assumed.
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

local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Realization (Chart map_word map_axis)
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable {B : EmbeddingAlgebra.{u,v} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z

variable (t : Chart L B C z a w)
include t

theorem run_fixed (h : StrictMono f) (v : ∀ i < n, f i = i)
    {x : X} (b : x < κ n) : run B w h x = x := by
  by_cases l : f = id
  · subst f
    rw [run_id]
    rfl
  rw [run_eq _ l]
  apply B.crit_fix
  rw [← t.crit]
  have e : κ₀ n ≤ cut (arrow L h l) := by
    by_contra! p
    have m := walk_fix S₀ (gen L) (covers L) h v p
    exact (first_cut (arrow L h l)).2.ne' m
  exact b.trans_le ((map_axis t n).ge.trans (t.strict.monotone e))

theorem run_at (h : StrictMono f) (v : ∀ i < n, route l i = f i)
    {x : X} (b : x < κ n) : run B w h x = path B z l x := by
  obtain ⟨r,g,k,d,rfl⟩ := split h n
  change run B w ((strict r).comp k) x = _
  rw [run_comp t (strict r) k,run_word t,Function.comp_apply,run_fixed t k d b]
  apply agree B z _ b
  intro i u
  exact ((congrArg (route r) (d i u)).symm.trans (v i u).symm)

theorem run_walk (d : Covers B z) (h : StrictMono f) :
    run B w h = walk B z d h := by
  funext x
  obtain ⟨n,b⟩ := d x
  have p (i) (l : i < n) : route (word h n) i = f i := match_word h l.le
  exact (run_at t h p b).trans (walk_at B z d h p b).symm

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_walk
