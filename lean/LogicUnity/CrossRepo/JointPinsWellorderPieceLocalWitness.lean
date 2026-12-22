import LogicUnity.CrossRepo.JointPinsWellorderPieceMemberMap
import LogicUnity.CrossRepo.JointPinsWellorderPieceWitness

/-!
# Every low formula has a low witness on the support of its parameters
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

def Before (y : Stage z X) := height z y < threshold z X 0

theorem before_place (F : Finset X) (a : Space o) :
    Before z (place z F a) ↔ ht a < κ F.card := by
  rw [Before,height_place,below_threshold]

theorem placed_iff (F : Finset X) (y : Stage z X) :
    y ∈ Set.range (place z F) ↔ depends z y ⊆ F := by
  constructor
  · rintro ⟨a,rfl⟩ i h
    exact ((depends_iff z _ _ _).mp h).1
  intro t
  obtain ⟨a,w,_⟩ := place_minimal z y
  exact ⟨_,(place_move z t a).trans w⟩

theorem placed_witness (F : Finset X) (φ : test₀ (n+1)) (x : Fin n → Stage z X)
    (a : Stage z X) (t : φ.Realize default (Fin.snoc x a : Fin (n+1) → Stage z X))
    (c : ∀ i, depends z (x i) ⊆ F) (l : ∀ i, Before z (x i)) :
    ∃ y, φ.Realize default (Fin.snoc x y : Fin (n+1) → Stage z X) ∧
      depends z y ⊆ F ∧ Before z y := by
  choose u e using fun i => (placed_iff z F (x i)).mpr (c i)
  have b : place z F ∘ u = x := funext e
  have r : ∀ i, ht (u i) < κ F.card :=
    fun i => (before_place z F _).mp ((e i).symm ▸ l i)
  subst x
  obtain ⟨y,p,q⟩ := witness_low z φ u r ((exists_test (place z F) φ u).mp ⟨a,t⟩)
  have m := (transfer_test (place z F) φ (Fin.snoc u y)).mpr q
  rw [Fin.comp_snoc] at m
  exact ⟨_,m,(placed_iff z _ _).mp ⟨_,rfl⟩,(before_place z _ _).mpr p⟩

theorem local_witness (F : Finset ℕ) (φ : test₀ (n+1)) (x : Fin n → Space o)
    (a : Space o) (t : φ.Realize default (Fin.snoc x a : Fin (n+1) → Space o))
    (c : ∀ i, anchors z (x i) ⊆ F) :
    ∃ y, φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o) ∧ anchors z y ⊆ F := by
  have m := (transfer_test (arrival z) φ (Fin.snoc x a)).mpr t
  rw [Fin.comp_snoc] at m
  obtain ⟨w,u,p,q⟩ := placed_witness z F φ _ _ m c
    (fun i => (arrive_range z _).mp ⟨x i,rfl⟩)
  obtain ⟨b,rfl⟩ := (arrive_range z w).mpr q
  refine ⟨b,(transfer_test (arrival z) φ (Fin.snoc x b)).mp ?_,p⟩
  rw [Fin.comp_snoc]
  exact u

theorem bound_witness (φ : test₀ (n+1)) (x : Fin n → Space o)
    (a : Space o) (t : φ.Realize default (Fin.snoc x a : Fin (n+1) → Space o)) :
    ∃ y, φ.Realize default (Fin.snoc x y : Fin (n+1) → Space o) ∧
      ∀ j ∈ anchors z y, ∃ i, j ∈ anchors z (x i) := by
  let F := Finset.univ.biUnion (anchors z ∘ x)
  obtain ⟨y,p,q⟩ := local_witness z F φ x a t
    (fun i => Finset.subset_biUnion_of_mem (anchors z ∘ x) (Finset.mem_univ i))
  exact ⟨y,p,fun _ v => by simpa [F] using q v⟩

#print axioms before_place
#print axioms placed_iff
#print axioms placed_witness
#print axioms local_witness
#print axioms bound_witness

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
