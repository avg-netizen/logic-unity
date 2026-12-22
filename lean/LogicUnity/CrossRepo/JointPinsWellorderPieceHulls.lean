import LogicUnity.CrossRepo.JointPinsWellorderPieceLocalWitness

/-!
# Elementary substructures on every set of positions, closed under arbitrary intersections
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

def restrictTo (S : Set M) : membership.Substructure M := ⟨S,fun f => nomatch f⟩

def ElementarySet (S : Set M) := (restrictTo S).IsElementary

theorem elementary_set (S : Set M)
    (t : ∀ n (φ : test₀ (n+1)) (x : Fin n → M) (a : M),
      (∀ i, x i ∈ S) → φ.Realize default (Fin.snoc x a : Fin (n+1) → M) →
      ∃ y, y ∈ S ∧ φ.Realize default (Fin.snoc x y : Fin (n+1) → M)) :
    ElementarySet S := by
  apply Substructure.isElementary_of_exists
  intro n φ x a e
  obtain ⟨y,h,p⟩ := t n φ _ a (fun i => (x i).prop) e
  exact ⟨⟨y,h⟩,p⟩

def hull (S : Set ℕ) : Set (Space o) := {x | ∀ i ∈ anchors z x, i ∈ S}

theorem hull_elementary (S : Set ℕ) : ElementarySet (hull z S) := by
  apply elementary_set
  intro n φ x a t e
  obtain ⟨y,h,p⟩ := bound_witness z φ x a e
  refine ⟨y,?_,h⟩
  intro j l
  obtain ⟨i,m⟩ := p j l
  exact t i j m

noncomputable def onSites (S : Set ℕ) : membership.ElementarySubstructure (Space o) :=
  ⟨restrictTo (hull z S),hull_elementary z S⟩

theorem hull_range (h : StrictMono σ) :
    hull z (Set.range σ) = Set.range (Reindex.elementary z h) :=
  Set.ext fun _ => (object_range z h _).symm

theorem hull_inter {ι : Sort*} (S : ι → Set ℕ) :
    hull z (⋂ i, S i) = ⋂ i, hull z (S i) := by
  ext a
  simp only [hull,Set.mem_setOf_eq,Set.mem_iInter]
  exact ⟨fun h i j t => h j t i,fun h j t i => h i j t⟩

theorem range_intersection {ι : Type*} (σ : ι → ℕ → ℕ) (h : ∀ i, StrictMono (σ i)) :
    ElementarySet (⋂ i, Set.range (Reindex.elementary z (h i))) := by
  simp_rw [← hull_range]
  rw [← hull_inter]
  exact hull_elementary z _

theorem hull_push (h : StrictMono σ) (S : Set ℕ) :
    Reindex.elementary z h '' hull z S = hull z (σ '' S) := by
  ext a
  constructor
  · rintro ⟨y,l,rfl⟩ i m
    rw [anchors_lift] at m
    obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp m
    exact ⟨j,l j t,rfl⟩
  intro t
  have d : ∀ i ∈ anchors z a, i ∈ Set.range σ := by
    intro i m
    obtain ⟨j,_,rfl⟩ := t i m
    exact ⟨j,rfl⟩
  obtain ⟨y,rfl⟩ := (object_range z h a).mpr d
  refine ⟨y,?_,rfl⟩
  intro j m
  have r : σ j ∈ anchors z (Reindex.elementary z h y) := by
    rw [anchors_lift]
    exact Finset.mem_image_of_mem σ m
  obtain ⟨i,b,e⟩ := t _ r
  exact h.injective e ▸ b

#print axioms elementary_set
#print axioms hull_elementary
#print axioms onSites
#print axioms hull_range
#print axioms hull_inter
#print axioms range_intersection
#print axioms hull_push

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
