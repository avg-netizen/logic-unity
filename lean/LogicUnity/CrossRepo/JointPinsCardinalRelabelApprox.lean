import LogicUnity.CrossRepo.JointPinsCardinalRelabelAcross

/-!
# Recognizing the reindexing family by bounded omission words

It is exactly the pointwise closure of finite compositions of
omissions on slots. The characterization includes the identity.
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

def Lifted (p : ℕ → ℕ) := ∃ f, ∃ h : StrictMono f, Q₀ h = p

def FiniteApprox (p : ℕ → ℕ) :=
  ∀ n, ∃ l, ∀ i < κ₀ n, p i = path S₀ (gen L) l i

def Preserves (p : ℕ → ℕ) := ∀ i, ∃ j, p (κ₀ i) = κ₀ j

theorem finite_preserves {p : ℕ → ℕ} (m : FiniteApprox L p) : Preserves L p := by
  intro i
  obtain ⟨l,t⟩ := m (i+1)
  exact ⟨_,(t _ (kappa_lt_succ S₀ (gen L) i)).trans (path_axis S₀ (gen L) l i)⟩

theorem lifted_preserves {p : ℕ → ℕ} (t : Lifted L p) : Preserves L p := by
  obtain ⟨f,h,rfl⟩ := t
  exact fun i => ⟨_,acts L h _⟩

theorem approximate (p : ℕ → ℕ) : Lifted L p ↔ FiniteApprox L p := by
  constructor
  · rintro ⟨f,h,rfl⟩ n
    exact ⟨word h n,fun i b =>
      walk_at S₀ (gen L) (covers L) h (fun _ q => match_word h q.le) b⟩
  intro m
  choose f e using finite_preserves L m
  have h : StrictMono f := by
    intro i j t
    obtain ⟨l,q⟩ := m (j+1)
    have v := kappa_lt_succ S₀ (gen L) j
    have b := kappa_strictMono S₀ (gen L) t
    rw [←(kappa_strictMono S₀ (gen L)).lt_iff_lt,←e,←e,q _ v,q _ (b.trans v)]
    exact path_strict S₀ (gen L) l b
  refine ⟨f,h,funext fun i => ?_⟩
  obtain ⟨n,t⟩ := covers L i
  obtain ⟨l,r⟩ := m n
  have d (j) (v : j < n) : route l j = f j := by
    apply (kappa_strictMono S₀ (gen L)).injective
    exact (path_axis S₀ (gen L) l j).symm.trans
      ((r _ (kappa_strictMono S₀ (gen L) v)).symm.trans (e j))
  exact (walk_at S₀ (gen L) (covers L) h d t).trans (r _ t).symm

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.finite_preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.lifted_preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.approximate
