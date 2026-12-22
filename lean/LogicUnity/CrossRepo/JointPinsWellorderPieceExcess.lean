import LogicUnity.CrossRepo.JointPinsWellorderPieceSupport

/-!
# The finite set of excess demands commutes with all relabelings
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

noncomputable def excess (d : O) (a : obj X) :=
  (Limit.supp a).filter (fun c => d < weight z L a c)

theorem excess_mem (d : O) (a : obj X) (x : X) :
    x ∈ excess z L d a ↔ d < weight z L a x := by
  rw [excess,Finset.mem_filter]
  exact ⟨And.right,fun t => ⟨(weight_active z L a x).mp
    ((show origin ≤ d from (show (0 : Ordinal) ≤ d.val from bot_le)).trans_lt t).ne',t⟩⟩

theorem excess_map (d : O) (e : X ↪o Y) (a : obj X) :
    excess z L d (rename₀ e a) = (excess z L d a).map e.toEmbedding := by
  ext c
  rw [excess_mem,Finset.mem_map]
  constructor
  · intro t
    have r : c ∈ Set.range e := by
      by_contra v
      rw [weight_off z L e a v] at t
      exact (show (0 : Ordinal) ≤ d.val from bot_le).not_gt t
    obtain ⟨x,rfl⟩ := r
    rw [weight_map] at t
    exact ⟨x,(excess_mem z L d a x).mpr t,rfl⟩
  rintro ⟨x,m,rfl⟩
  exact ((excess_mem z L d a x).mp m).trans_eq (weight_map z L e a x).symm

theorem excess_pin (d : O) (a : obj X) (c : Room X) :
    c ∈ (excess z L d a).map (pinAt X).toEmbedding ↔ d < need z (point z L a) c := by
  refine ⟨fun t => ?_,fun t => ?_⟩
  · obtain ⟨x,p,rfl⟩ := Finset.mem_map.mp t
    exact (excess_mem z L _ _ _).mp p
  have l := support_of_high z t
  rw [support_point] at l
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp l
  exact Finset.mem_map.mpr ⟨x,(excess_mem z L _ _ _).mpr t,rfl⟩

theorem excess_iff (d : O) (k : ℕ) (a : obj X) :
    (excess z L d a).card ≤ k ↔ Few z (fun _ => d) k (point z L a) := by
  let P := (excess z L d a).map (pinAt X).toEmbedding
  have e : P.card = (excess z L d a).card := Finset.card_map _
  constructor
  · intro h F u
    exact (Finset.card_le_card (show F ⊆ P from fun c t =>
      (excess_pin z L _ _ c).mpr (u _ t))).trans (e.trans_le h)
  intro h
  exact e.symm.trans_le (h P (fun c t => (excess_pin z L _ _ c).mp t))

theorem excess_mono {e : O} (l : d ≤ e) (a : obj X) : excess z L e a ⊆ excess z L d a :=
  fun c t => (excess_mem z L _ _ c).mpr (l.trans_lt ((excess_mem z L _ _ c).mp t))

#print axioms excess_mem
#print axioms excess_map
#print axioms excess_pin
#print axioms excess_iff
#print axioms excess_mono

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
