import LogicUnity.CrossRepo.JointPinsCardinalRelabelRepresent

/-!
# Control on arbitrary bounded segments of every completed model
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

variable (t₀ : Chart L B C z a w)
variable (r : RealizeClosedShifts.Closed L f) (t : RealizeClosedShifts.Closed L g)

variable (h : StrictMono f) (b : ℕ → Bool)
include t₀

theorem perform_prefix {x : X} (v : x ≤ κ (n+2)) :
    perform B w (branch_closed L h b) x = perform B w (phase_closed L h b n) x := by
  obtain ⟨g,y,s,q⟩ := factor_at L h b n
  have t : x ≤ a (κ₀ (n+2)) := v.trans_eq (map_axis t₀ _).symm
  rw [perform_congr (branch_closed L h b) ((phase_closed L h b n).comp y) q,
    perform_comp t₀ (phase_closed L h b n) y,Function.comp_apply,perform_low t₀ y s t]

theorem perform_same {x : X} (v : x ≤ κ (n+2)) (c : ℕ → Bool)
    (u : ∀ i < n, i ∈ jumps f → b i = c i) :
    perform B w (branch_closed L h b) x = perform B w (branch_closed L h c) x := by
  rw [perform_prefix t₀ h b v,perform_prefix t₀ h c v,
    perform_congr (phase_closed L h b n) (phase_closed L h c n) (prefix_same L h b c u)]

theorem perform_initial {x : X} (v : x < κ (n+2)) (u : ∀ i < n, b i = false) :
    perform B w (branch_closed L h b) x = run B w h x := by
  have y := Reindex.initial_mono h (n+2)
  rw [perform_same t₀ h b v.le (fun _ => false) (fun i r _ => u i r),
    perform_prefix t₀ h _ v.le,
    perform_congr (phase_closed L h _ n) (closed L y) (standard_prefix L h n),
    perform_run]
  have p : ∀ i < n+2, route (word h (n+2)) i = f i := fun _ l => match_word h l.le
  rw [run_at t₀ h p v,run_at t₀ y (l:=word h (n+2))
    (fun i l => (p i l).trans (Reindex.initial_on h l.le).symm) v]

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_initial
