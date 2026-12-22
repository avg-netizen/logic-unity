import LogicUnity.CrossRepo.JointPinsWellorderPieceRegions
import LogicUnity.CrossRepo.JointPinsWellorderPieceRestriction

/-!
# A faithful functor from linear orders to elementary membership structures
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
local notation "LX" => onRegion z (Set.univ : Set X)
local notation "LY" => onRegion z (Set.univ : Set Y)
local notation "LZ" => onRegion z (Set.univ : Set Z)
local notation "LN" => onRegion z (Set.univ : Set ℕ)
local notation "partOf" => onRegion z
variable {W₀ : Type} [LinearOrder W₀]

theorem sub_low (x : Stage z X) : x ∈ LX ↔ Before z x := by
  change x ∈ regionOn z Set.univ ↔ _
  rw [region_all]
  rfl

noncomputable def mapLow (p : X ↪o Y) : LX ↪ₑ[membership] LY :=
  restrictMap (push z p) (fun _ t => (sub_low z _).mpr
    ((push_before z _ _).mpr ((sub_low z _).mp t)))

theorem mapLow_apply (p : X ↪o Y) (x : LX) :
    (mapLow z p x).val = push z p x.val := rfl

theorem mapLow_id (x : LX) : mapLow z (idEmb X) x = x :=
  Subtype.ext ((objects z).push_id x.val)

theorem mapLow_comp (p : X ↪o Y) (q : Y ↪o Z) (x : LX) :
    mapLow z q (mapLow z p x) = mapLow z (p.trans q) x :=
  Subtype.ext (Direct.push_comp z p q x.val)

noncomputable def markLow (i : X) : LX :=
  ⟨pt (marker z i),(marker_in z _ _).mpr (Set.mem_univ _)⟩

theorem markLow_injective : Function.Injective (markLow z (X:=X)) := by
  intro i j e
  have t := congrArg (fun x : LX => depends z x.val) e
  change depends z (pt (marker z i)) = depends z (pt (marker z j)) at t
  rwa [marker_depends,marker_depends,Finset.singleton_inj] at t

theorem mapLow_mark (p : X ↪o Y) (i : X) : mapLow z p (markLow z i) = markLow z (p i) := by
  apply Subtype.ext
  change push z p (pt (marker z i)) = pt (marker z (p i))
  rw [marker,marker,point_put,point_put,push_place,Finset.map_singleton]
  rfl

theorem mapLow_faithful : Function.Injective (mapLow z (X:=X) (Y:=Y)) := by
  intro p q t
  ext i
  apply markLow_injective z
  rw [← mapLow_mark,← mapLow_mark,t]

theorem mapLow_equal (p q : X ↪o Y) (x : LX) :
    mapLow z p x = mapLow z q x ↔ ∀ i ∈ depends z x.val, p i = q i :=
  Subtype.ext_iff.trans (compare_objects z p q x.val)

theorem mapLow_range (p : X ↪o Y) (y : LY) :
    y ∈ Set.range (mapLow z p) ↔ ∀ i ∈ depends z y.val, i ∈ Set.range p := by
  rw [← push_member]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,mapLow_apply z p x |>.symm⟩
  rintro ⟨x,t⟩
  have l := (sub_low z _).mp y.prop
  rw [← t,push_before] at l
  exact ⟨⟨x,(sub_low z _).mpr l⟩,Subtype.ext t⟩

theorem mapLow_pullback (p : X ↪o Z) (q : Y ↪o Z) (l : W₀ ↪o X) (r : W₀ ↪o Y)
    (t : ∀ a, p (l a) = q (r a)) (d : ∀ i j, p i = q j → ∃ a, l a = i ∧ r a = j)
    {x : LX} {y : LY} (e : mapLow z p x = mapLow z q y) :
    ∃! a, mapLow z l a = x ∧ mapLow z r a = y := by
  obtain ⟨a,⟨v,u⟩,_⟩ := member_pullback z p q l r t d (x:=x.val) (y:=y.val)
    (congrArg Subtype.val e)
  have m : Before z a := (push_before z l a).mp (v.symm ▸ (sub_low z _).mp x.prop)
  refine ⟨⟨a,(sub_low z _).mpr m⟩,⟨Subtype.ext v,Subtype.ext u⟩,?_⟩
  exact fun b h => (mapLow z l).injective (h.1.trans (Subtype.ext v.symm))

#print axioms sub_low
#print axioms mapLow
#print axioms mapLow_apply
#print axioms mapLow_id
#print axioms mapLow_comp
#print axioms markLow_injective
#print axioms mapLow_mark
#print axioms mapLow_faithful
#print axioms mapLow_equal
#print axioms mapLow_range
#print axioms mapLow_pullback

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
