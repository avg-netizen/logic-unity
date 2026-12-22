import LogicUnity.CrossRepo.JointPinsWellorderPieceEntry
import LogicUnity.CrossRepo.JointPinsWellorderPieceTest

/-!
# A nonempty final segment determines compatible cuts at all caps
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
local notation "Ω₀" => FirstUncountable
local notation "validAt" => @Limit.CountableTest LS gen₀
local notation "Num" => number z L
local notation "inc" => step z L
variable {s : Set (Limit.Obj («D»:=RealizeQiUniversality.initial L)
  (RealizeQiUniversality.root L) FirstUncountable)}
local notation "E₀" => entry z L
variable {p : ℕ → FirstUncountable}

def Consistent (k : ℕ) (p : ℕ → Ω₀) :=
  ∀ m x, p m ≤ x ↔ p (m+1) ≤ inc k m x

def Returns (k : ℕ) (p : ℕ → Ω₀) :=
  ∀ N, ∃ m ≥ N, p (m+1) < inc k m (p m)

theorem consistent_le (h : Consistent z L k p) (m : ℕ) :
    p (m+1) ≤ inc k m (p m) := (h m _).mp le_rfl

theorem consistent_mono (h : Consistent z L k p) : Monotone p := by
  apply monotone_nat_of_le_succ
  intro m
  by_contra! t
  exact t.not_ge ((h m _).mpr ((inc k m).strictMono.id_le _))

def meeting (k m : ℕ) (s : Set (obj Ω₀)) := {x | E₀ k m x ∈ s}

theorem meets (k m : ℕ) (v : s.Nonempty) (u : IsUpperSet s) :
    (meeting z L k m s).Nonempty := by
  obtain ⟨a,t⟩ := v
  obtain ⟨x,l⟩ := entry_high z L k m a
  exact ⟨x,u l.le t⟩

noncomputable def boundary (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) :=
  wellFounded_lt.min _ (meets z L k m v u)

theorem boundary_mem (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) :
    E₀ k m (boundary z L k v u m) ∈ s :=
  wellFounded_lt.min_mem _ (meets z L k m v u)

theorem boundary_le (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) (x : Ω₀) :
    boundary z L k v u m ≤ x ↔ E₀ k m x ∈ s :=
  ⟨fun l => u ((entry_strict z L _ _).monotone l) (boundary_mem z L k v u m),
   fun w => wellFounded_lt.min_le (show x ∈ meeting z L k m s from w)⟩

theorem boundary_consistent (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) :
    Consistent z L k (boundary z L k v u) := by
  intro m x
  rw [boundary_le,boundary_le,entry_step]

#print axioms consistent_le
#print axioms consistent_mono
#print axioms meets
#print axioms boundary
#print axioms boundary_mem
#print axioms boundary_le
#print axioms boundary_consistent

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
