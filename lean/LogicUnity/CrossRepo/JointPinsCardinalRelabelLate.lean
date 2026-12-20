import LogicUnity.CrossRepo.JointPinsCardinalRelabelAgreement

/-!
# Continuum many independent modifications after an arbitrary finite prefix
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

def late (f : ℕ → ℕ) (n : ℕ) := jumps f \ Set.Iio n

noncomputable def modify (n : ℕ) (y : late f n → Bool) (i : ℕ) := by
  classical
  exact if m : i ∈ late f n then y ⟨i,m⟩ else b i

theorem modify_low (y : late f n → Bool) (s : i < n) : modify b n y i = b i :=
  dif_neg (fun p => p.2 s)

theorem modify_at (y : late f n → Bool) (i : late f n) :
    modify b n y i.val = y i := dif_pos i.property

theorem modify_size (n : ℕ) (p : ∀ n, ¬ Reindex.Tail f n) (h : StrictMono f) :
    #(late f n → Bool) = 𝔠 := by
  have r : (late f n).Infinite := (infinite_jumps h p).sdiff (Set.finite_Iio n)
  letI : Infinite (late f n) := r.to_subtype
  rw [mk_arrow,mk_bool,mk_eq_aleph0 (late f n),lift_id,lift_id,two_power_aleph0]

noncomputable def vary (u : f ≠ id) (n : ℕ) : (late f n → Bool) ↪ fiber L f where
  toFun y := ⟨⟨_,branch_closed L h (modify b n y),branch_ne L h _ u⟩,branch_axis L h _⟩
  inj' := by
    intro y v e
    have r := (branch_iff L h (modify b n y) (modify b n v)).mp
      (congrArg (fun a : fiber L f => a.val.val) e)
    funext i
    exact (modify_at b y i).symm.trans ((r _ i.property.1).trans (modify_at b v i))

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.modify_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.modify_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.modify_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.vary
