import LogicUnity.CrossRepo.JointPinsCardinalRelabelNative

/-!
# No bounded rank restriction and full orbit action isolate a gapped relabeling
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

variable {o : Ordinal.{w}} {ho : Order.IsSuccPrelimit o}
local notation "A₁" => universeAlgebra ho
local notation "C₁" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ₁" => kappa A₁ z
local notation "P" => Rank.position z.val z.prop
local notation "V" => levels o
open Rank.Completion

open RealizeDyadicSlots Proofs.III25

theorem initial_agreement (h : StrictMono f) (b : ℕ → Bool)
    (u : ∀ i < n, b i = false) (m : i < κ₀ (n+2)) :
    branch L h b i = onSlots L h i := by
  rw [branch_at L h b m.le,
    prefix_same L h b (fun _ => false) (fun i e _ => u i e),standard_prefix]
  exact (prefix_iff S₀ (gen L) (covers L) (Reindex.initial_mono h (n+2)) h _).mpr
    (fun _ d => Reindex.initial_on h d.le) i m

def boundedRank (h : StrictMono f) (n : ℕ) :=
  {b ∈ rankFiber z f | Same z n b.val.val (Reindex.extend z h)}

theorem near_rank (h : StrictMono f) (u : f ≠ id) (n : ℕ)
    (y : late f (mark n .gen) → Bool) :
    Rank.Completion.arrow z (vary L h (fun _ => false) u _ y).val ∈ boundedRank z h n := by
  refine ⟨(rank_fiber L z _).mpr (vary L h (fun _ => false) u _ y).property,?_⟩
  let j := mark n .gen
  let b := modify (fun _ => false) j y
  have t : j < κ₀ (j+2) :=
    (show j < j+2 by omega).trans_le ((kappa_strictMono S₀ (gen L)).id_le _)
  rw [←reindex L z h]
  exact same_cut z (represents z (branch_closed L h b)) (represents z (closed L h))
    (initial_agreement L h b (fun i w => modify_low _ y w) t)

theorem rank_bounded (h : StrictMono f) (p : ∀ n, ¬Reindex.Tail f n) (n : ℕ) :
    #(boundedRank z h n) = 𝔠 := by
  obtain ⟨i,q⟩ := z.val.prop.2
  let l := leveled_of_F (rank_total (ho:=ho) (Strong.embedding z.prop) ⟨V i,q⟩)
  obtain ⟨_,r⟩ := (infinite_jumps h p).nonempty
  let j := mark n .gen
  let g := vary l h (fun _ => false) (of_jump r) j
  let b : (late f j → Bool) ↪ boundedRank z h n :=
    ⟨fun y => ⟨_,near_rank l z h (of_jump r) n y⟩,fun _ _ e =>
      g.injective (Subtype.ext (arrow_injective z (congrArg Subtype.val e)))⟩
  have m := Cardinal.lift_mk_le'.mpr ⟨b⟩
  rw [modify_size j p h,lift_continuum] at m
  have y : boundedRank z h n ⊆ rankFiber z f := fun _ v => v.1
  exact le_antisymm ((Cardinal.mk_le_mk_of_subset y).trans_eq (rank_size z h p)) (by simpa using m)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.initial_agreement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.near_rank
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_bounded
