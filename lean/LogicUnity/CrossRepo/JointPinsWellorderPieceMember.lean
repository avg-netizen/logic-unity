import LogicUnity.CrossRepo.JointPinsWellorderPieceCartesian

/-!
# The membership iteration preserves pullbacks of input orders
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

theorem object_effective : Effective (objects z) where
  inj i := (asEmbedding ho (D i)).injective
  pull i a := (object_equalizer z i a).mp

noncomputable def depends (x : Stage z X) : Finset X := (object_effective z).supp x

theorem depends_place (F : Finset X) (a : Space o) :
    depends z (place z F a) = footprint (objects z) F a :=
  (object_effective z).supp_put _ _

theorem depends_iff (F : Finset X) (a : Space o) (i : X) :
    i ∈ depends z (place z F a) ↔
      i ∈ F ∧ (J) (pos F i) a ≠ (J) (pos F i+1) a := by
  rw [depends_place,footprint,Finset.mem_filter]
  rfl

theorem place_minimal (x : Stage z X) : ∃! a, place z (depends z x) a = x :=
  (object_effective z).unique_label x

theorem depends_push (p : X ↪o Y) (x : Stage z X) :
    depends z (push z p x) = (depends z x).map p.toEmbedding :=
  (object_effective z).supp_push _ _

theorem push_member (p : X ↪o Y) (y : Stage z Y) :
    y ∈ Set.range (push z p) ↔ ∀ i ∈ depends z y, i ∈ Set.range p :=
  (object_effective z).in_range _ _

theorem compare_objects (p q : X ↪o Y) (x : Stage z X) :
    push z p x = push z q x ↔ ∀ i ∈ depends z x, p i = q i :=
  (object_effective z).agree _ _ _

theorem rank_depends (x : Stage z X) : support z (height z x) ⊆ depends z x := by
  obtain ⟨a,v,_⟩ := place_minimal z x
  have p := support_sub z (depends z x) (ht a)
  rwa [← height_place,v] at p

theorem point_depends (i : Height z X) : depends z (Direct.point z i) = support z i := by
  apply Finset.Subset.antisymm
  · have p := depends_place z (support z i) (V (label z i))
    rw [← point_put,label_ok] at p
    rw [p]
    exact Finset.filter_subset _ _
  have p := rank_depends z (Direct.point z i)
  rwa [Direct.retract z i] at p

variable {W₀ : Type} [LinearOrder W₀]

theorem member_pullback (p : X ↪o Z) (q : Y ↪o Z) (l : W₀ ↪o X) (r : W₀ ↪o Y)
    (t : ∀ a, p (l a) = q (r a)) (d : ∀ i j, p i = q j → ∃ a, l a = i ∧ r a = j)
    {x : Stage z X} {y : Stage z Y} (e : push z p x = push z q y) :
    ∃! a, push z l a = x ∧ push z r a = y :=
  (object_effective z).pullback p q l r t d e

#print axioms object_effective
#print axioms depends_place
#print axioms depends_iff
#print axioms place_minimal
#print axioms depends_push
#print axioms push_member
#print axioms compare_objects
#print axioms rank_depends
#print axioms point_depends
#print axioms member_pullback

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
