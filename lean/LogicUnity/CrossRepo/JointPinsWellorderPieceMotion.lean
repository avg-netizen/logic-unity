import LogicUnity.CrossRepo.JointPinsWellorderPieceSlip

/-!
# Rank stabilization and the two possible obstructions to a common ranking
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

def FixedLater (k : ℕ) := ∀ x : Ω₀, ∃ N, ∀ m ≥ N, inc k m x = x

theorem fixed_of_valid (k : ℕ) (h : validAt) : FixedLater z L k := by
  intro x
  have v := no_slip z L (k:=k) (p:=fun _ => x) h (fun m => (inc k m).strictMono.id_le x)
  unfold Returns at v
  push Not at v
  obtain ⟨N,h⟩ := v
  exact ⟨N,fun m l => (h m l).antisymm ((inc k m).strictMono.id_le x)⟩

theorem eventually_moves (h : FixedLater z L k) (u : Consistent z L k p)
    (v : Returns z L k p) (N : ℕ) : ∃ m ≥ N, p N < p m := by
  by_contra! t
  obtain ⟨M,w⟩ := h (p N)
  obtain ⟨m,a,b⟩ := v (max M N)
  have l := (le_max_right M N).trans a
  rw [(t m l).antisymm (consistent_mono z L u l),w m ((le_max_left ..).trans a)] at b
  exact b.not_ge (consistent_mono z L u (Nat.le_succ_of_le l))

def Drift (k : ℕ) :=
  ∃ p, Consistent z L k p ∧ Returns z L k p ∧ ∀ N, ∃ m ≥ N, p N < p m

theorem motion_test (k : ℕ) :
    validAt ↔ FixedLater z L k ∧ ¬ Drift z L k := by
  refine ⟨fun h => ⟨fixed_of_valid z L k h,?_⟩,?_⟩
  · rintro ⟨p,u,v,_⟩
    exact (slip_iff z L k).mpr ⟨p,u,v⟩ h
  rintro ⟨h,v⟩
  by_contra t
  obtain ⟨p,u,w⟩ := slip_of_failure z L t k
  exact v ⟨p,u,w,eventually_moves z L h u w⟩

#print axioms fixed_of_valid
#print axioms eventually_moves
#print axioms motion_test

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
