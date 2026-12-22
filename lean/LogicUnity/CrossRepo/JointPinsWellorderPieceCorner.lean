import LogicUnity.CrossRepo.JointPinsWellorderPieceMotion

/-!
# A new least name costs a full extra critical interval at some position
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

noncomputable def first (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) : obj Ω₀ :=
  E₀ k m (boundary z L k v u m)

theorem first_mem (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) :
    first z L k v u m ∈ s := boundary_mem z L k v u m

theorem first_fits (k : ℕ) (v : s.Nonempty) (u : IsUpperSet s) (m : ℕ) :
    (excess z L (κ m) (first z L k v u m)).card ≤ k :=
  (entry_range z L k m _).mp ⟨_,rfl⟩

theorem first_min (v : s.Nonempty) (u : IsUpperSet s) (k m : ℕ)
    {a : obj Ω₀} (h : a ∈ s) (t : (excess z L (κ m) a).card ≤ k) :
    first z L k v u m ≤ a := by
  obtain ⟨x,rfl⟩ := (entry_range z L k m _).mpr t
  exact (entry_strict z L k m).monotone ((boundary_le z L k v u m x).mpr h)

theorem first_mono (v : s.Nonempty) (u : IsUpperSet s) {m n k l : ℕ}
    (h : m ≤ n) (t : k ≤ l) :
    first z L l v u n ≤ first z L k v u m :=
  first_min z L v u _ _ (first_mem z L _ v u _)
    ((Finset.card_le_card (excess_mono z L ((kappa_strictMono A z).monotone h) _)).trans
      ((first_fits z L _ v u _).trans t))

theorem full_cost (v : s.Nonempty) (u : IsUpperSet s) {m k : ℕ}
    {a : obj Ω₀} (h : a ∈ s) (l : a < first z L k v u m) :
    k < (excess z L (κ m) a).card ∧ m+k < (Limit.supp a).card := by
  have e := lt_of_not_ge (fun t => l.not_ge (first_min z L v u _ _ h t))
  exact ⟨e,lt_of_not_ge (fun t => e.not_ge (complete z L a t))⟩

theorem exact_band (v : s.Nonempty) (u : IsUpperSet s) {m k : ℕ}
    (h : first z L k v u (m+1) < first z L k v u m) :
    ∃ c, κ m < weight z L (first z L k v u (m+1)) c ∧
      weight z L (first z L k v u (m+1)) c ≤ κ (m+1) := by
  let a := first z L k v u (m+1)
  have w := (full_cost z L v u (first_mem z L k v u _) h).1
  have t := first_fits z L k v u (m+1)
  have q : ¬excess z L (κ m) a ⊆ excess z L (κ (m+1)) a :=
    fun p => w.not_ge ((Finset.card_le_card p).trans t)
  obtain ⟨c,r,l⟩ := Finset.not_subset.mp q
  rw [excess_mem] at r l
  exact ⟨c,r,le_of_not_gt l⟩

theorem exact_number (v : s.Nonempty) (u : IsUpperSet s) {m k : ℕ}
    (h : first z L (k+1) v u m < first z L k v u m) :
    (excess z L (κ m) (first z L (k+1) v u m)).card = k+1 :=
  (first_fits z L _ v u _).antisymm (full_cost z L v u (first_mem z L _ v u _) h).1

#print axioms first
#print axioms first_mem
#print axioms first_fits
#print axioms first_min
#print axioms first_mono
#print axioms full_cost
#print axioms exact_band
#print axioms exact_number

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
