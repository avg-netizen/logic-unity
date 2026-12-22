import LogicUnity.CrossRepo.JointPinsWellorderPieceChain

/-!
# One-sided comparison maps into a well-order give an exact common ranking
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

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
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀
local notation "pin" => Limit.axis («D»:=LS) gen₀

structure Comparisons (k : ℕ) (X Y : Type) [LinearOrder X] [LinearOrder Y] where
  place : ∀ m, Layer z L k m X ↪o Y
  next : ∀ m a, place (m+1) (up z L k (Nat.le_succ m) X a) ≤ place m a

variable {z L} (f : Comparisons z L k X Y)
namespace Comparisons

theorem later {m n : ℕ} (p : m ≤ n) (a : Layer z L k m X) :
    f.place n (up z L k p X a) ≤ f.place m a := by
  induction n,p using Nat.le_induction with
  | base => exact le_rfl
  | succ n p ih => exact (f.next n (up z L k p X a)).trans ih

def values (a : obj X) := {y | ∃ m, ∃ b : Layer z L k m X, b.val = a ∧ f.place m b = y}

theorem has_value (a : obj X) : (f.values a).Nonempty :=
  ⟨_,_,at_size z L k a,rfl,rfl⟩

variable [WellFoundedLT Y]

noncomputable def least (a : obj X) := wellFounded_lt.min _ (f.has_value a)

theorem least_spec (a : obj X) :
    ∃ m, ∃ b : Layer z L k m X, b.val = a ∧ f.place m b = f.least a :=
  wellFounded_lt.min_mem _ (f.has_value a)

theorem least_le {m : ℕ} (a : Layer z L k m X) : f.least a.val ≤ f.place m a :=
  wellFounded_lt.min_le (show f.place m a ∈ f.values a.val from ⟨m,a,rfl,rfl⟩)

theorem strict : StrictMono f.least := by
  intro a b l
  obtain ⟨n,b',rfl,e⟩ := f.least_spec b
  let v := at_size z L k a
  let m := (Limit.supp a).card
  have q : up z L k (le_max_left m n) X v < up z L k (le_max_right m n) X b' := l
  exact (f.least_le _).trans_lt (((f.place _).strictMono q).trans_le
    ((f.later _ b').trans_eq e))

noncomputable def combine : obj X ↪o Y := OrderEmbedding.ofStrictMono f.least f.strict

theorem dominates {m : ℕ} (a : Layer z L k m X) :
    f.combine a.val ≤ f.place m a := f.least_le a

theorem stable (a : obj X) :
    ∃ m, ∀ n ≥ m, ∃ b : Layer z L k n X, b.val = a ∧ f.place n b = f.combine a := by
  obtain ⟨m,b,rfl,q⟩ := f.least_spec a
  exact ⟨m,fun n l => ⟨up z L k l X b,rfl,((f.later l b).trans_eq q).antisymm
    (f.least_le (up z L k l X b))⟩⟩

end Comparisons

#print axioms Comparisons.later
#print axioms Comparisons.least_spec
#print axioms Comparisons.least_le
#print axioms Comparisons.strict
#print axioms Comparisons.combine
#print axioms Comparisons.dominates
#print axioms Comparisons.stable

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
