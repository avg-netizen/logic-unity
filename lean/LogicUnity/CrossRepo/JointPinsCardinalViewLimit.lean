import LogicUnity.CrossRepo.JointPinsCardinalViewCut

/-!
# Every pointwise slot limit has a unique rank extension

The equality on each rank cut becomes permanent as soon as
one finite coordinate stabilizes. Consequently every finite tuple
agrees eventually with the same rank word.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v w

namespace Ground
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Rank
open ZFSet Ordinal Order Horizon
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "A" => universeAlgebra ho
local notation "B" => Horizon.algebra (horizon ho)
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}

namespace Completion
open RealizeDyadicSlots RealizeDyadicApplication Filter
variable (z : (universeAlgebra ho).A)
local notation "γ" => gamma B z.val
local notation "P" => position z.val z.prop
local notation "W" => applied z.val
variable {L : Leveled} {s t : LTerm} {p q n m : ℕ}
variable {e r' : ℕ → LTerm} {f g : ℕ → ℕ} {F G : Space o → Space o}

def Uniform (e : ℕ → LTerm) (F : Space o → Space o) :=
  ∀ n, ∀ᶠ k in atTop, Same z n F (W (e k)).val

def OnObjects (e : ℕ → LTerm) (F : Space o → Space o) :=
  ∀ x, ∀ᶠ k in atTop, F x = (W (e k)).val x

theorem objects (h : Uniform z e F) : OnObjects z e F := by
  intro x
  obtain ⟨n,t⟩ := region z x
  exact (h n).mono fun _ w => w x t

theorem unique (h : OnObjects z e F) (k : OnObjects z e G) : F = G := by
  funext x
  obtain ⟨_,l,m⟩ := ((h x).and (k x)).exists
  exact l.trans m.symm

theorem value (h : Converges L e f) (x : Space o) :
    ∃ y, ∀ᶠ k in atTop, y = (W (e k)).val x := by
  obtain ⟨n,m⟩ := region z x
  obtain ⟨k,d⟩ := (h (mark n .gen)).exists
  exact ⟨_,(h (mark n .gen)).mono fun _ v => cut_of_last z (d.symm.trans v) _ m⟩

theorem limit (h : Converges L e f) : ∃ F, Uniform z e F := by
  choose F a using value z h
  refine ⟨F,fun n => ?_⟩
  filter_upwards [h (mark n .gen)] with k w
  intro x u
  obtain ⟨_,p,q⟩ := ((a x).and (h (mark n .gen))).exists
  exact p.trans (cut_of_last z (q.symm.trans w) _ u)

theorem strong (h : OnObjects z e F) : Strong F := by
  intro ι _ R t v
  have m : ∀ᶠ k in atTop, ∀ i, F (v i) = (W (e k)).val (v i) :=
    Filter.eventually_all.mpr fun i => h _
  obtain ⟨k,d⟩ := m.exists
  rw [show F ∘ v = (W (e k)).val ∘ v from funext d]
  exact Strong.term (a:=z.val) z.prop (e k) t v

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.objects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.strong
