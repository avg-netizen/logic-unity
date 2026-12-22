import LogicUnity.CrossRepo.JointPinsWellorderPieceCharts
import LogicUnity.CrossRepo.JointPinsWellorderPieceSplit

/-!
# One bounded graph detects the entire support uniformly for all reindexings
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
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}
variable {r r' a₀ y₀ : Space o} {j : ℕ}
local notation "Self₁" => Self ho
local notation "J" => fun i => Subtype.val (Subtype.val (D i))
local notation "M₀" => Direct.system z X
open CardinalGap.Ground.Segment.Rank
open scoped Classical
variable {σ τ : ℕ → ℕ}
local notation "embedBy" => fun {f : ℕ → ℕ} (h : StrictMono f) => OrderEmbedding.ofStrictMono f h
local notation "seq₀" => Direct.place z
local notation "mem₀" => Stage z ℕ
variable {F₀ : Finset ℕ}
variable {I : Type}
local notation "test₀" => membership.BoundedFormula Empty
local notation "pt" => Direct.point z
variable {W₀ : Type} [LinearOrder W₀]
local notation "Ω₀" => FirstUncountable
local notation "B" => movers z
local notation "mv" => motions («B»:=universeAlgebra ho) z
local notation "C" => universeComp ho
local notation "ap" => EmbeddingAlgebra.app (universeAlgebra ho)
local notation "ac" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "ev" => fun a : Self ho => Subtype.val (Subtype.val a)
variable {g v u' : Self ho}

theorem chart_flag (u : Move z X) (n : ℕ) (x : X) :
    x ∉ depends z (chart z u n) ↔
      ∀ y, height z y < threshold z (X ×ₗ ℕ) n →
        action z (sendMove z (flat X) u) y = action z (sendMove z (flag x) u) y := by
  rw [← split_object,chart_natural,chart_natural,chart_agree]

theorem chart_mono (u : Move z X) : Monotone (fun n => depends z (chart z u n)) := by
  intro n m t x
  contrapose
  rw [chart_flag,chart_flag]
  intro h y l
  exact h y (l.trans_le ((threshold_strict z).monotone t))

theorem chart_union (u : Move z X) (x : X) :
    x ∈ positions z u ↔ ∃ n, x ∈ depends z (chart z u n) := by
  rw [← not_iff_not,← split_move,not_exists]
  constructor
  · intro h n
    rw [← split_object,chart_natural,chart_natural,h]
  intro h
  apply chart_injective z
  funext n
  rw [← chart_natural,← chart_natural,split_object]
  exact h n

theorem chart_exact (u : Move z X) :
    ∃ n, ∀ m ≥ n, depends z (chart z u m) = positions z u := by
  have h : ∀ x, ∃ n, x ∈ positions z u → x ∈ depends z (chart z u n) := by
    intro x
    by_cases t : x ∈ positions z u
    · obtain ⟨n,p⟩ := (chart_union z u _).mp t
      exact ⟨n,fun _ => p⟩
    exact ⟨0,fun p => (t p).elim⟩
  choose f w using h
  refine ⟨(positions z u).sup f,fun m l => Finset.Subset.antisymm
    (fun y s => (chart_union z u y).mpr ⟨m,s⟩) ?_⟩
  intro x t
  exact chart_mono z u ((Finset.le_sup (f:=f) t).trans l) (w x t)

theorem chart_reflect (u : Move z X) :
    ∃ n, ∀ m ≥ n, ∀ (Y : Type) [LinearOrder Y], ∀ p q : X ↪o Y,
      sendMove z p u = sendMove z q u ↔ push z p (chart z u m) = push z q (chart z u m) := by
  obtain ⟨n,t⟩ := chart_exact z u
  refine ⟨n,fun m l Y _ p q => ?_⟩
  rw [compare_moves,compare_objects,t m l]

theorem chart_detect (u : Move z X) :
    ∃ n, ∀ m ≥ n, ∀ (Y : Type) [LinearOrder Y], ∀ p : Y ↪o X,
      u ∈ Set.range (sendMove z p) ↔ chart z u m ∈ Set.range (push z p) := by
  obtain ⟨n,t⟩ := chart_exact z u
  refine ⟨n,fun m l Y _ p => ?_⟩
  rw [sendMove_range,push_member,t m l]

#print axioms chart_flag
#print axioms chart_mono
#print axioms chart_union
#print axioms chart_exact
#print axioms chart_reflect
#print axioms chart_detect

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
