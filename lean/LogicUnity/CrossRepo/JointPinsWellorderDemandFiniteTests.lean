import LogicUnity.CrossRepo.JointPinsWellorderDemandTrap

/-!
# Avoiding late finite tests by independently chosen critical gap witnesses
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

def Tests (y : ℕ → O) :=
  ∃ d : O, ∃ k : ℕ, ∀ r : ℕ, ∃ i₀, ∀ i ≥ i₀, ∀ P : Finset ℕ, P.card ≤ r →
    ∃ a, y i ≤ a ∧ a ≤ y (i+1) ∧
      ∀ Q ⊆ P, (∀ j ∈ Q, d < demand z a j) → Q.card ≤ k

theorem tests_of_gaps (p : NarrowGaps z y) : Tests z y := by
  obtain ⟨d,k,t⟩ := p
  refine ⟨d,k,fun _ => ⟨0,fun i _ _ _ => ?_⟩⟩
  obtain ⟨a,u,v,w⟩ := t i
  exact ⟨a,u.le,v,fun Q _ => w Q⟩

theorem tests_valid (t : WeakCopy z L y) (m : StrictMono y) (p : Tests z y) : validAt := by
  intro X _ _ _
  by_contra v
  obtain ⟨B,W,I,u⟩ := falling_exists v
  obtain ⟨d,k,w⟩ := p
  obtain ⟨r,N,g⟩ := list_trap z u t m d k
  obtain ⟨i₀,b⟩ := w r
  obtain ⟨n,q⟩ := indices_escape z u t m i₀
  obtain ⟨P,l,p⟩ := g (max n N) (le_max_right ..)
  obtain ⟨a,s,e,f⟩ := b _ (q _ (le_max_left n N)).le P l
  obtain ⟨Q,h,v,j⟩ := p a s e
  exact v.not_ge (f _ h j)

theorem tests_iff : validAt ↔ ∃ y, WeakCopy z L y ∧ StrictMono y ∧ Tests z y := by
  constructor
  · intro h
    obtain ⟨y,t,m,p⟩ := (width_test_iff z).mp h
    exact ⟨y,t,m,tests_of_gaps z (width_gaps z m p)⟩
  rintro ⟨_,t,m,p⟩
  exact tests_valid z t m p

theorem tests_critical (h : Tests z (γ)) : Critical ∧ Tables := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  have c : Critical := ⟨L₀,tests_valid z (weak_gamma z L₀)
    (RealizeAbstractTables.strict A z) h⟩
  exact ⟨c,critical_tables.mp c⟩

#print axioms tests_of_gaps
#print axioms tests_valid
#print axioms tests_iff
#print axioms tests_critical

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
