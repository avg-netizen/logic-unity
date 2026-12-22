import LogicUnity.CrossRepo.JointPinsWellorderPieceReflect

/-!
# The order type of a well-founded input is recovered from membership alone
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

theorem extensional_iff (u : M ↪ₑ[membership] N) : Extensional M ↔ Extensional N := by
  have h : Shared (fun _ : Empty → M => Extensional M)
      (fun _ : Empty → N => Extensional N) := by
    unfold Extensional
    apply Shared.all
    apply Shared.all
    apply Shared.imp _ (Shared.eq _ _)
    apply Shared.all
    exact Shared.iff (Shared.member _ _) (Shared.member _ _)
  exact h.transfer u Empty.elim

theorem space_extensional : Extensional (Space o) := by
  intro x y e
  apply Subtype.ext
  apply ZFSet.ext
  intro a
  constructor
  · intro t
    exact (e ⟨a,(isTransitive_vonNeumann o).subset_of_mem x.prop t⟩).mp t
  intro t
  exact (e ⟨a,(isTransitive_vonNeumann o).subset_of_mem y.prop t⟩).mpr t

theorem low_extensional : Extensional LX :=
  (extensional_iff (LX).subtype).mpr
    ((extensional_iff (place z (∅ : Finset X))).mp space_extensional)

theorem iso_predecessor (f g : M ≃[membership] N) (x : M)
    (h : ∀ y, Mem y x → f y = g y) (b : N) (l : Mem b (f x)) :
    Mem b (g x) := by
  obtain ⟨y,rfl⟩ := f.surjective b
  have p := (map_mem f.toElementaryEmbedding y x).mpr l
  rw [h y p]
  exact (map_mem g.toElementaryEmbedding _ _).mp p

theorem iso_rigid (h : WellFounded (@Mem M _)) (k : Extensional N)
    (f g : M ≃[membership] N) : f = g := by
  ext x : 1
  induction x using h.induction with
  | h a ih =>
    exact k _ _ (fun b => ⟨iso_predecessor f g a ih b,
      iso_predecessor g f a (fun y t => (ih y t).symm) b⟩)

theorem into_safe (h : Safe z Y) (p : X ↪o Y) : Safe z X :=
  safe_of_mapping z h (mapLow z p) (fun {_ _} t => (map_mem (mapLow z p) _ _).mp t)

theorem iso_compare (h : Safe z Y) :
    Nonempty (LX ≃[membership] LY) ↔ Nonempty (X ≃o Y) := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨e⟩ := (comparison_iff z h).mp ⟨u.toElementaryEmbedding⟩
    have g := into_safe z h e
    obtain ⟨f⟩ := (comparison_iff z g).mp ⟨u.symm.toElementaryEmbedding⟩
    haveI := safe_order z h
    haveI := safe_order z g
    have m : typeLT X ≤ typeLT Y := Ordinal.type_le_iff'.mpr ⟨e.ltEmbedding⟩
    have n : typeLT Y ≤ typeLT X := Ordinal.type_le_iff'.mpr ⟨f.ltEmbedding⟩
    obtain ⟨q⟩ := Ordinal.type_eq.mp (m.antisymm n)
    exact ⟨OrderIso.ofRelIsoLT q⟩
  rintro ⟨u⟩
  refine ⟨copyIso z u.toOrderEmbedding _ ?_⟩
  exact Set.range_eq_univ.mpr u.surjective

theorem unique_iso (h : Safe z Y) (f g : LX ≃[membership] LY) : f = g := by
  obtain ⟨e⟩ := (iso_compare z h).mp ⟨f⟩
  exact iso_rigid (into_safe z h e.toOrderEmbedding) (low_extensional z) f g

theorem classified (h : Safe z Y) :
    (∃! _ : LX ≃[membership] LY, True) ↔ Nonempty (X ≃o Y) := by
  rw [← iso_compare z h]
  exact ⟨fun ⟨f,_⟩ => ⟨f⟩,fun ⟨f⟩ => ⟨f,trivial,fun g _ => unique_iso z h g f⟩⟩

#print axioms extensional_iff
#print axioms space_extensional
#print axioms low_extensional
#print axioms iso_predecessor
#print axioms iso_rigid
#print axioms into_safe
#print axioms iso_compare
#print axioms unique_iso
#print axioms classified

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
