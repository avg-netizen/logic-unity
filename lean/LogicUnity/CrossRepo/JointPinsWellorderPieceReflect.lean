import LogicUnity.CrossRepo.JointPinsWellorderPieceIsomorphism

/-!
# Order comparison is equivalent to membership preservation into a well-founded stage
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

def Safe (X : Type) [LinearOrder X] := WellFounded (@Mem (onRegion z (Set.univ : Set X)) _)

theorem low_mem (x y : LX) : Mem x y ↔ Mem x.val y.val :=
  map_mem (onRegion z Set.univ).subtype x y

theorem mark_mem (i j : X) : Mem (markLow z i) (markLow z j) ↔ i < j := by
  rw [low_mem]
  change Mem (pt (marker z i)) (pt (marker z j)) ↔ _
  rw [← rank_lt_level,Direct.retract z,(marker_strict z).lt_iff_lt]

theorem safe_order (h : Safe z X) : WellFoundedLT X :=
  ⟨Subrelation.wf (fun {i j} t => (mark_mem z i j).mpr t) (InvImage.wf (markLow z) h)⟩

theorem safe_below : Safe z X ↔ WellFoundedLT (Below z X) := by
  let f : Below z X → LX := fun i =>
    ⟨pt i.val,(sub_low z _).mpr (by rw [Before,Direct.retract z]; exact i.prop)⟩
  let g : LX → Below z X := fun x => ⟨height z x.val,(sub_low z _).mp x.prop⟩
  constructor
  · intro h
    refine ⟨Subrelation.wf ?_ (InvImage.wf f h)⟩
    intro x y t
    apply (low_mem z _ _).mpr
    change Mem (pt x.val) (pt y.val)
    rw [← rank_lt_level,Direct.retract z]
    exact t
  intro h
  exact Subrelation.wf (fun {x y} t => ht_strict z ((low_mem z x y).mp t))
    (InvImage.wf g h.wf)

theorem strict_bound (p : X ↪o Y) (j : Y) (t : ∀ i, p i < j) (x : LX) :
    Mem (mapLow z p x) (markLow z j) := by
  apply (low_mem z _ _).mpr
  change Mem (push z p x.val) (pt (marker z j))
  rw [← rank_lt_level,← before_marker]
  refine ⟨(push_before z _ _).mpr ((sub_low z _).mp x.prop),?_⟩
  intro i l
  obtain ⟨a,rfl⟩ := (push_member z p _).mp ⟨_,rfl⟩ i l
  exact t a

def PreservesMem (f : M → N) := ∀ ⦃x y⦄, Mem x y → Mem (f x) (f y)

theorem no_decrease (h : WellFounded (@Mem M _)) (f : M → M) (t : PreservesMem f) (x : M) :
    ¬ Mem (f x) x :=
  h.induction x (C:=fun a => ¬ Mem (f a) a) (fun a ih l => ih (f a) l (t l))

theorem safe_of_mapping (h : Safe z Y) (f : LX → LY) (t : PreservesMem f) :
    Safe z X := Subrelation.wf (fun {_ _} l => t l) (InvImage.wf f h)

theorem reflect_order (h : Safe z Y) (f : LX → LY) (t : PreservesMem f) :
    Nonempty (X ↪o Y) := by
  haveI := safe_order z h
  haveI := safe_order z (safe_of_mapping z h f t)
  have l : typeLT X ≤ typeLT Y := by
    by_contra! d
    obtain ⟨p⟩ := Ordinal.type_lt_iff.mp d
    let q : Y ↪o X := OrderEmbedding.ofStrictMono p (fun _ _ u => p.map_rel_iff.mpr u)
    have b : ∀ i, q i < p.top := p.lt_top
    let a := f (markLow z p.top)
    have r : PreservesMem (f ∘ mapLow z q) :=
      fun {_ _} u => t ((map_mem (mapLow z q) _ _).mp u)
    exact no_decrease h _ r a (t (strict_bound z q p.top b a))
  obtain ⟨p⟩ := Ordinal.type_le_iff'.mp l
  exact ⟨OrderEmbedding.ofStrictMono p (fun _ _ u => p.map_rel_iff.mpr u)⟩

theorem comparison_iff (h : Safe z Y) :
    Nonempty (LX ↪ₑ[membership] LY) ↔ Nonempty (X ↪o Y) :=
  ⟨by rintro ⟨f⟩; exact reflect_order z h f (fun {_ _} u => (map_mem f _ _).mp u),
    fun ⟨p⟩ => ⟨mapLow z p⟩⟩

#print axioms low_mem
#print axioms mark_mem
#print axioms safe_order
#print axioms safe_below
#print axioms strict_bound
#print axioms no_decrease
#print axioms safe_of_mapping
#print axioms reflect_order
#print axioms comparison_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
