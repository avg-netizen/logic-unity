import LogicUnity.CrossRepo.JointPinsWellorderDemandWidth

/-!
# Separators with restricted demand profiles suffice for the critical test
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

def Separators (X : Type) [LinearOrder X] (y : ℕ → O) :=
  ∃ E : Set (Height z X), Blocks z E ∧
    ∀ F : Finset X, ∀ i, ∃ a ∈ E,
      (ordinals z X).put F (y i) < a ∧ a ≤ (ordinals z X).put F (y (i+1))

def NarrowGaps (y : ℕ → O) :=
  ∃ d k, ∀ i, ∃ a, y i < a ∧ a ≤ y (i+1) ∧ Narrow z d k a

theorem successor_le (u : Falling L B W I₀) (t : WeakCopy z L y)
    (m : Monotone y) (n : ℕ) :
    (R).put (B (n+1)) (y (I₀ (n+1)+1)) ≤ (R).put (B n) (y (I₀ n)) := by
  rw [← put_word z (u.paths n)]
  exact (level_strict z _).monotone ((m (u.drops n)).trans (t.word z _ _))

theorem separators_strict (p : Separators z X y) : StrictMono y := by
  obtain ⟨_,_,v⟩ := p
  refine strictMono_nat_of_lt_succ fun i => ?_
  obtain ⟨_,_,s,t⟩ := v ∅ i
  exact (level_strict z (∅ : Finset X)).lt_iff_lt.mp (s.trans_le t)

theorem separators_wf [WellFoundedLT X] (t : WeakCopy z L y) (p : Separators z X y) :
    WellFounded labelLess := by
  by_contra l
  obtain ⟨B,W,I₀,u⟩ := falling_exists l
  have m := (separators_strict z p).monotone
  obtain ⟨E,h,g⟩ := p
  choose a b c d using fun n => g (B n) (I₀ n)
  exact (wellFounded_iff_isEmpty_descending_chain.mp (blocks_order z h).wf).false
    ⟨fun n => ⟨a n,b n⟩,fun n => ((d _).trans (successor_le z u t m n)).trans_lt (c _)⟩

theorem width_gaps (m : StrictMono y) (p : FiniteWidth z y) : NarrowGaps z y := by
  obtain ⟨d,k,l⟩ := p
  exact ⟨d,k,fun i => ⟨_,m (Nat.lt_succ_self _),le_rfl,l _⟩⟩

theorem gaps_separators (p : NarrowGaps z y) (X : Type) [LinearOrder X] :
    Separators z X y := by
  obtain ⟨d,k,l⟩ := p
  refine ⟨_,few_blocks z (X:=X) (fun _ => d) k,fun F i => ?_⟩
  obtain ⟨a,s,t,v⟩ := l i
  exact ⟨_,narrow_put z v F,level_strict z F s,(level_strict z F).monotone t⟩

theorem gaps_test (t : WeakCopy z L y) (p : NarrowGaps z y) : validAt :=
  fun X _ _ _ => separators_wf z t (gaps_separators z p X)

theorem width_test (t : WeakCopy z L y) (m : StrictMono y) (p : FiniteWidth z y) : validAt :=
  gaps_test z t (width_gaps z m p)

#print axioms successor_le
#print axioms separators_strict
#print axioms separators_wf
#print axioms width_gaps
#print axioms gaps_separators
#print axioms gaps_test
#print axioms width_test

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
