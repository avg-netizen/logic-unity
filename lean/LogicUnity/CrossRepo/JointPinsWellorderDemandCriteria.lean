import LogicUnity.CrossRepo.JointPinsWellorderDemandIntervals

/-!
# Equivalent bounded-width tests and a sufficient test on the actual critical gaps
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled} {y : ℕ → Set.Iio o}
variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "validAt" => @CountableTest (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "γ" => RealizeAbstractTables.gamma A z

theorem width_test_iff : validAt ↔ ∃ y, WeakCopy z L y ∧ StrictMono y ∧ FiniteWidth z y := by
  constructor
  · intro h
    obtain ⟨y,t,m,p⟩ := (oneCap_test_iff z).mp h
    exact ⟨y,t,m,width_of_oneCap z p⟩
  rintro ⟨_,t,m,p⟩
  exact width_test z t m p

theorem gaps_test_iff : validAt ↔ ∃ y, WeakCopy z L y ∧ NarrowGaps z y := by
  constructor
  · intro h
    obtain ⟨y,t,m,p⟩ := (width_test_iff z).mp h
    exact ⟨y,t,width_gaps z m p⟩
  rintro ⟨_,t,p⟩
  exact gaps_test z t p

theorem separators_test_iff : validAt ↔ ∃ y, WeakCopy z L y ∧
    ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X], Separators z X y := by
  constructor
  · intro h
    obtain ⟨y,t,p⟩ := (gaps_test_iff z).mp h
    exact ⟨y,t,fun X _ _ _ => gaps_separators z p X⟩
  rintro ⟨_,t,p⟩ X _ _ _
  exact separators_wf z t (p X)

theorem critical_width :
    Critical ↔ ∃ L y, WeakCopy z L y ∧ StrictMono y ∧ FiniteWidth z y := by
  simp only [Critical,width_test_iff z]

theorem tables_gaps : Tables ↔ ∃ L y, WeakCopy z L y ∧ NarrowGaps z y := by
  rw [← critical_tables]
  simp only [Critical,gaps_test_iff z]

theorem critical_gaps (h : NarrowGaps z (γ)) : Critical ∧ Tables := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  have c : Critical := ⟨L₀,gaps_test z (weak_gamma z L₀) h⟩
  exact ⟨c,critical_tables.mp c⟩

theorem critical_labels (h : FiniteWidth z (γ)) : Critical ∧ Tables :=
  critical_gaps z (width_gaps z (RealizeAbstractTables.strict A z) h)

#print axioms width_test_iff
#print axioms gaps_test_iff
#print axioms separators_test_iff
#print axioms critical_width
#print axioms tables_gaps
#print axioms critical_gaps
#print axioms critical_labels

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
