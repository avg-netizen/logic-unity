import LogicUnity.CrossRepo.JointPinsWellorderPieceRangeAll

/-!
# The equalizer of consecutive elementary shifts on all objects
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

theorem reflect_read (g : Self₁) (r d y : Space o) :
    (∃ x, objMem x d ∧ Hierarchy.read r x = y) ↔
    (∃ x, objMem x (g.val.val d) ∧ Hierarchy.read (g.val.val r) x = g.val.val y) := by
  have t : Form (o:=o) (I:=Fin 3) («J»:=Unit)
      (fun v _ => ∃ x, objMem x (v 0) ∧ Hierarchy.read (v 1) x = v 2) := by
    apply Form.exObj
    exact Form.conj (Form.member _ _) (Form.value _ _ _)
  exact Strong.form g.prop t ![d,r,y]

theorem same_read_iff (g : Self₁) (x : Space o) :
    g.val.val x = ((A).app g g).val.val x ↔ x ∈ Set.range g.val.val := by
  constructor
  · intro e
    obtain ⟨d,h⟩ := (H).exhaustive x
    obtain ⟨c,t⟩ := Horizon.code g.val d
    have p : objMem x (g.val.val (V d)) := by
      change (H).inside x (g.val.val ((H).point d))
      rw [← point_index g.val]
      exact (H).increasing (Horizon.index_strict g.val).le_apply h
    have m := Completion.evaluate g.val t h
    obtain ⟨y,v,f⟩ := (reflect_read g c (V d) x).mpr ⟨x,p,m.trans e.symm⟩
    exact ⟨y,(t y v).symm.trans f⟩
  rintro ⟨a,rfl⟩
  exact ((represented g.val g.val).intertwine a).symm

theorem object_equalizer (i : ℕ) (a : Space o) :
    (J) i a = (J) (i+1) a ↔ a ∈ Set.range ((J) i) := by
  have h := same_read_iff (D i) a
  rw [Products.Abstract.jj z (le_refl i)] at h
  exact h

#print axioms reflect_read
#print axioms same_read_iff
#print axioms object_equalizer

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
