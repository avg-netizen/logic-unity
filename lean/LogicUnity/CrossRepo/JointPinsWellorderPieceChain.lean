import LogicUnity.CrossRepo.JointPinsWellorderPieceArity

/-!
# Coherent inclusions of normal fragments over a fixed exception count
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

noncomputable def enlarge {d e : O} {k l : ℕ} (h : d ≤ e) (v : k ≤ l)
    (X : Type) [LinearOrder X] : Part z L d k X ↪o Part z L e l X :=
  OrderEmbedding.ofStrictMono (fun a =>
    ⟨a.val,(Finset.card_le_card (excess_mono z L h a.val)).trans (a.prop.trans v)⟩)
    (fun _ _ q => q)

theorem enlarge_pass {d e : O} {k l : ℕ} (h : d ≤ e) (v : k ≤ l)
    (f : X ↪o Y) (a : Part z L d k X) :
    enlarge z L h v Y (pass z L d k f a) = pass z L e l f (enlarge z L h v X a) := rfl

theorem enlarge_supp {d e : O} {k l : ℕ} (h : d ≤ e) (v : k ≤ l)
    (a : Part z L d k X) :
    (pred z L e l).supp (enlarge z L h v X a) = (pred z L d k).supp a := rfl

abbrev Layer (k m : ℕ) (X : Type) [LinearOrder X] := Part z L (κ m) k X

noncomputable def up (k : ℕ) {m n : ℕ} (p : m ≤ n) (X : Type) [LinearOrder X] :
    Layer z L k m X ↪o Layer z L k n X :=
  enlarge z L ((kappa_strictMono A z).monotone p) le_rfl X

theorem up_trans {m n r : ℕ} (p : m ≤ n) (q : n ≤ r) (a : Layer z L k m X) :
    up z L k q X (up z L k p X a) = up z L k (p.trans q) X a := rfl

theorem forget_up {m n : ℕ} (p : m ≤ n) (a : Layer z L k m X) :
    forget z L (κ n) k X (up z L k p X a) = forget z L (κ m) k X a := rfl

theorem up_pass {m n : ℕ} (p : m ≤ n) (f : X ↪o Y) (a : Layer z L k m X) :
    up z L k p Y (pass z L (κ m) k f a) = pass z L (κ n) k f (up z L k p X a) := rfl

theorem up_onto [Fintype X] {m n : ℕ} (p : m ≤ n) (h : Fintype.card X ≤ m+k) :
    Function.Surjective (up z L k p X) := by
  intro a
  obtain ⟨b,l⟩ := (full_finite z L h).2 a.val
  exact ⟨b,Subtype.ext l⟩

noncomputable def at_size (k : ℕ) (a : obj X) : Layer z L k (Limit.supp a).card X :=
  ⟨a,complete z L a (Nat.le_add_right ..)⟩

#print axioms enlarge
#print axioms enlarge_pass
#print axioms enlarge_supp
#print axioms up
#print axioms up_trans
#print axioms forget_up
#print axioms up_pass
#print axioms up_onto
#print axioms at_size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
