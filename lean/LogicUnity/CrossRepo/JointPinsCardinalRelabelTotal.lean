import LogicUnity.CrossRepo.JointPinsCardinalRelabelApprox

/-!
# Exact application criterion for all increasing maps

The product remains a relabeling precisely when the left operand
translates from the first index moved by the right operand. This
uses only the leveled table hypothesis.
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

open RealizeDyadicApplication (query)
open Reindex (initial initial_on initial_after initial_mono remainder remainder_mono remainder_on factor)
local notation "Q₀" => onSlots L

theorem across_all (h : StrictMono f) (k : StrictMono g)
    (p : ∀ i < n, g i = i) (t : Reindex.Tail f n) :
    Lifted L (query (Q₀ h) (Q₀ k)) := by
  have u (i) (d : n ≤ i) : f i = i + (f n - n) := by
    induction i,d using Nat.le_induction with
    | base => exact (Nat.add_sub_of_le (show n ≤ f n from h.id_le _)).symm
    | succ j b ih => rw [t j b,ih]; omega
  apply (approximate L _).mpr
  intro r
  let b := max n r
  obtain ⟨l,e⟩ := Reindex.translated (initial_mono k b) (fun _ d => initial_after g b d)
  have s : ∀ i ∈ l, n ≤ i := Reindex.low fun i d => by
    rw [e,initial_on k (d.le.trans (le_max_left ..)),p i d]
  have w : Q₀ (initial_mono k b) = path S₀ (gen L) l :=
    ((faithful L _ (strict l)).mpr e.symm).trans (walk_word S₀ (gen L) (covers L) l)
  refine ⟨l.map f,fun i d => ?_⟩
  have q : r ≤ f (b+1) := ((le_max_right n r).trans (Nat.le_succ b)).trans (h.id_le _)
  rw [truncate_right L h k (d.trans_le ((kappa_strictMono S₀ (gen L)).monotone q)),
    w,across_word L h u s]

theorem force_tail (h : StrictMono f) (k : StrictMono g)
    (m : n < g n) (t : Preserves L (query (Q₀ h) (Q₀ k))) : Reindex.Tail f n := by
  intro i d
  have b : f i + 1 ≤ f (i+1) := h (Nat.lt_succ_self i)
  by_contra e
  obtain ⟨j,r⟩ := t (f i+1)
  obtain ⟨p,q⟩ := gap L h k (RealizeRestriction.rise k m d)
    (kappa_strictMono S₀ (gen L) (Nat.lt_succ_self (f i)))
    (kappa_strictMono S₀ (gen L) (b.lt_of_ne (Ne.symm e)))
  exact ((kappa_strictMono S₀ (gen L)).lt_iff_lt.mp (p.trans_eq r)).not_ge
    (Nat.le_of_lt_succ ((kappa_strictMono S₀ (gen L)).lt_iff_lt.mp (r.symm.trans_lt q)))

theorem criterion (h : StrictMono f) (k : StrictMono g)
    (p : ∀ i < n, g i = i) (m : n < g n) :
    (Lifted L (query (Q₀ h) (Q₀ k)) ↔ Reindex.Tail f n) ∧
    (Preserves L (query (Q₀ h) (Q₀ k)) ↔ Reindex.Tail f n) :=
  ⟨⟨fun u => force_tail L h k m (lifted_preserves L u),across_all L h k p⟩,
    ⟨force_tail L h k m,fun t => lifted_preserves L (across_all L h k p t)⟩⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.across_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.force_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.criterion
