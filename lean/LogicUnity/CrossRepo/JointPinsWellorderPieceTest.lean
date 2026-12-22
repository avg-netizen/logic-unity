import LogicUnity.CrossRepo.JointPinsWellorderPieceAssemble
import LogicUnity.CrossRepo.JointPinsWellorderPieceRank

/-!
# Both all-orders tests by one-sided inequalities on the first uncountable order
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

def Inequalities (k : ℕ) :=
  ∃ g : ℕ → (Ω₀ ↪o Ω₀), ∀ m a, g (m+1) (inc k m a) ≤ g m a

def Equations (k : ℕ) :=
  ∃ g : ℕ → (Ω₀ ↪o Ω₀), ∀ m a, g (m+1) (inc k m a) = g m a

theorem equations_of_valid (w : validAt) (k : ℕ) : Equations z L k := by
  obtain ⟨e⟩ := full_type L w
  let g := fun m => ((Num k m).symm.toOrderEmbedding.trans (forget z L (κ m) k Ω₀)).trans
    e.toOrderEmbedding
  have h (m) (a : Layer z L k m Ω₀) : g m (Num k m a) = e a.val :=
    congrArg (fun b => e (forget z L (κ m) k Ω₀ b)) ((Num k m).symm_apply_apply a)
  refine ⟨g,fun m x => ?_⟩
  obtain ⟨a,rfl⟩ := (Num k m).surjective x
  rw [step_number,h,h]
  rfl

theorem weak_of_equations (h : Equations z L k) : Inequalities z L k := by
  obtain ⟨g,w⟩ := h
  exact ⟨g,fun m a => (w m a).le⟩

theorem valid_of_inequalities (h : Inequalities z L k) : validAt := by
  obtain ⟨g,v⟩ := h
  have q (m) (a : Layer z L k m Ω₀) :
      g (m+1) (Num k (m+1) (up z L k (Nat.le_succ m) Ω₀ a)) ≤ g m (Num k m a) := by
    rw [← step_number]
    exact v m _
  let f : Comparisons z L k Ω₀ Ω₀ :=
    ⟨fun m => (Num k m).toOrderEmbedding.trans (g m),q⟩
  exact (full_omega L).mpr f.combine.strictMono.wellFoundedLT

theorem inequalities_iff (k : ℕ) : validAt ↔ Inequalities z L k :=
  ⟨fun w => weak_of_equations z L (equations_of_valid z L w k),valid_of_inequalities z L⟩

theorem equations_iff (k : ℕ) : validAt ↔ Equations z L k :=
  ⟨fun w => equations_of_valid z L w k,fun w =>
    valid_of_inequalities z L (weak_of_equations z L w)⟩

theorem critical_iff (k : ℕ) : Critical ↔ ∃ L, Inequalities z L k :=
  exists_congr fun L => inequalities_iff z L k

theorem tables_iff (k : ℕ) : Tables ↔ ∃ L, Equations z L k :=
  critical_tables.symm.trans (exists_congr fun L => equations_iff z L k)

#print axioms equations_of_valid
#print axioms weak_of_equations
#print axioms valid_of_inequalities
#print axioms inequalities_iff
#print axioms equations_iff
#print axioms critical_iff
#print axioms tables_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
