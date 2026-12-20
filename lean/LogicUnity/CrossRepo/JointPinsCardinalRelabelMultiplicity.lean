import LogicUnity.CrossRepo.JointPinsCardinalRelabelRecover
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Continuum many completed arrows over every relabeling with infinitely many gaps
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

variable (L : Leveled)
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Full.Limit (step read_slot)

open Reindex (initial initial_on initial_after initial_mono)
local notation "H₀" => hidden S₀ (gen L)
local notation "μ" => fun n => EmbeddingAlgebra.crit S₀ (H₀ n)
local notation "Q₀" => onSlots L

variable (h : StrictMono f) (b : ℕ → Bool)

def fiber (f : ℕ → ℕ) : Set (Active L) :=
  {a | ∀ i, a.val (κ₀ i) = κ₀ (f i)}

theorem branch_ne (u : f ≠ id) : branch L h b ≠ id := by
  intro p
  apply u
  funext i
  exact (kappa_strictMono S₀ (gen L)).injective ((branch_axis L h b i).symm.trans (congrFun p _))

noncomputable def many (u : f ≠ id) : (jumps f → Bool) ↪ fiber L f where
  toFun y := ⟨⟨_,branch_closed L h (fillBits y),branch_ne L h _ u⟩,branch_axis L h _⟩
  inj' _ _ e := distinct L h (congrArg (fun a : fiber L f => a.val.val) e)

theorem bounded_size (T : Set (Active L)) : #T ≤ 𝔠 := by
  have r : #(ℕ → ℕ) = 𝔠 := by rw [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]
  exact (Cardinal.mk_le_of_injective (f:=fun x : T => x.val.val)
    (fun _ _ e => Subtype.ext (Subtype.ext e))).trans_eq r

include h in
theorem fiber_size (p : ∀ n, ¬ Reindex.Tail f n) :
    #(fiber L f) = 𝔠 := by
  have r := infinite_jumps h p
  letI : Infinite (jumps f) := r.to_subtype
  obtain ⟨n,q⟩ := r.nonempty
  have v := Cardinal.mk_le_of_injective (many L h (of_jump q)).injective
  rw [mk_arrow,mk_bool,mk_eq_aleph0 (jumps f),lift_id,lift_id,two_power_aleph0] at v
  exact le_antisymm (bounded_size L _) v

theorem only_lifted (u : f ≠ id) (a : Active L) (q : a ∈ fiber L f) :
    Lifted L a.val ↔ a = arrow L h u := by
  constructor
  · rintro ⟨g,k,r⟩
    have e : g = f := by
      funext i
      apply (kappa_strictMono S₀ (gen L)).injective
      rw [←acts L k i,r,q i]
    subst g
    exact Subtype.ext r.symm
  rintro rfl
  exact ⟨f,h,rfl⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.branch_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.many
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.bounded_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.fiber_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.only_lifted
