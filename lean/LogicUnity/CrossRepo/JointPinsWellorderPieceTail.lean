import LogicUnity.CrossRepo.JointPinsWellorderPieceCorner

/-!
# Every unbounded total budget approaches the same cut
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

theorem first_before (v : s.Nonempty) (u : IsUpperSet s) (l : ∀ b ∈ s, ∃ a ∈ s, a < b)
    {b : obj Ω₀} (t : b ∈ s) :
    ∃ N, ∀ m k, N ≤ m+k → first z L k v u m < b := by
  obtain ⟨a,h,w⟩ := l b t
  exact ⟨(Limit.supp a).card,fun m k p =>
    (first_min z L v u _ _ h (complete z L a p)).trans_lt w⟩

theorem often_number (v : s.Nonempty) (u : IsUpperSet s) (l : ∀ b ∈ s, ∃ a ∈ s, a < b)
    (m N : ℕ) : ∃ k ≥ N, first z L (k+1) v u m < first z L k v u m := by
  by_contra! t
  obtain ⟨n,p⟩ := first_before z L v u l (first_mem z L N v u m)
  have w (k) (h : N ≤ k) : first z L N v u m ≤ first z L k v u m := by
    induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k r ih => exact ih.trans (t _ r)
  exact (p m (N+n) (by omega)).not_ge (w _ (Nat.le_add_right ..))

theorem often_band (v : s.Nonempty) (u : IsUpperSet s) (l : ∀ b ∈ s, ∃ a ∈ s, a < b)
    (k N : ℕ) : ∃ m ≥ N, first z L k v u (m+1) < first z L k v u m := by
  obtain ⟨m,t,b⟩ := boundary_returns z L k v u l N
  exact ⟨m,t,((entry_strict z L _ _) b).trans_eq (entry_step z L k m _)⟩

#print axioms first_before
#print axioms often_number
#print axioms often_band

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
