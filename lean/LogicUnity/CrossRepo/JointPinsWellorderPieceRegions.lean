import LogicUnity.CrossRepo.JointPinsWellorderPieceInitial

/-!
# Elementary intersections at every stage and exact detection of initial segments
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

def regionOn (S : Set X) : Set (Stage z X) :=
  {x | Before z x ∧ ∀ i ∈ depends z x, i ∈ S}

theorem region_elementary (S : Set X) : ElementarySet (regionOn z S) := by
  apply elementary_set
  intro n φ x a t e
  let F := Finset.univ.biUnion (depends z ∘ x)
  obtain ⟨y,g,d,l⟩ := placed_witness z F φ x a e
    (fun i => Finset.subset_biUnion_of_mem (depends z ∘ x) (Finset.mem_univ i))
    (fun i => (t i).1)
  refine ⟨y,⟨l,?_⟩,g⟩
  intro j r
  obtain ⟨i,_,b⟩ := Finset.mem_biUnion.mp (d r)
  exact (t i).2 j b

noncomputable def onRegion (S : Set X) : membership.ElementarySubstructure (Stage z X) :=
  ⟨restrictTo (regionOn z S),region_elementary z S⟩

theorem region_all : regionOn z (Set.univ : Set X) = {x | Before z x} := by
  ext x
  simp [regionOn]

theorem push_before (p : X ↪o Y) (x : Stage z X) :
    Before z (push z p x) ↔ Before z x := by
  obtain ⟨F,a,rfl⟩ := place_full z x
  rw [push_place,before_place,before_place,Finset.card_map]

theorem region_push (p : X ↪o Y) (S : Set X) :
    push z p '' regionOn z S = regionOn z (p '' S) := by
  ext a
  constructor
  · rintro ⟨y,l,rfl⟩
    refine ⟨(push_before z p y).mpr l.1,?_⟩
    intro i m
    rw [depends_push] at m
    obtain ⟨j,t,rfl⟩ := Finset.mem_map.mp m
    exact ⟨j,l.2 j t,rfl⟩
  intro t
  have d : ∀ i ∈ depends z a, i ∈ Set.range p := by
    intro i m
    obtain ⟨j,_,rfl⟩ := t.2 i m
    exact ⟨j,rfl⟩
  obtain ⟨y,rfl⟩ := (push_member z p a).mpr d
  refine ⟨y,⟨(push_before z _ _).mp t.1,?_⟩,rfl⟩
  intro j m
  have r : p j ∈ depends z (push z p y) := by
    rw [depends_push]
    exact Finset.mem_map.mpr ⟨j,m,rfl⟩
  obtain ⟨i,b,e⟩ := t.2 _ r
  exact p.injective e ▸ b

theorem arrive_hull (S : Set ℕ) :
    arrive z '' hull z S = regionOn z S := by
  ext a
  constructor
  · rintro ⟨b,t,rfl⟩
    exact ⟨(arrive_range z _).mp ⟨_,rfl⟩,t⟩
  intro t
  obtain ⟨b,rfl⟩ := (arrive_range z _).mpr t.1
  exact ⟨b,t.2,rfl⟩

theorem before_marker (a : X) (y : Stage z X) :
    y ∈ regionOn z (Set.Iio a) ↔ height z y < marker z a := by
  constructor
  · intro t
    obtain ⟨b,h,_⟩ := place_minimal z y
    have l := (before_place z (depends z y) b).mp (h.symm ▸ t.1)
    have q := (below_marker z a (depends z y) (ht b)).mpr (by rw [max_pos t.2]; exact l)
    rwa [← height_place,h] at q
  intro t
  refine ⟨t.trans (marker_before z _),?_⟩
  obtain ⟨x,rfl⟩ := Direct.contains z a y t
  intro i m
  obtain ⟨j,rfl⟩ := (push_member z (inclusion a) _).mp ⟨x,rfl⟩ i m
  exact j.prop

theorem marker_depends (a : X) : depends z (pt (marker z a)) = {a} := by
  have q := depends_place z ({a} : Finset X) (V (κ 0))
  have t : depends z (pt (marker z a)) ⊆ {a} := by
    rw [marker,point_put,q]
    exact Finset.filter_subset _ _
  apply Finset.Subset.antisymm t
  refine Finset.singleton_subset_iff.mpr ?_
  by_contra e
  have h : pt (marker z a) ∈ regionOn z (Set.Iio a) := by
    refine ⟨by rw [Before,Direct.retract z]; exact marker_before z _,?_⟩
    intro i l
    exact (e ((Finset.mem_singleton.mp (t l)) ▸ l)).elim
  have l := (before_marker z a _).mp h
  rw [Direct.retract z] at l
  exact (lt_irrefl _ l)

theorem marker_in (S : Set X) (a : X) : pt (marker z a) ∈ regionOn z S ↔ a ∈ S := by
  have t : Before z (pt (marker z a)) := by rw [Before,Direct.retract z]; exact marker_before z _
  simp [regionOn,t,marker_depends]

theorem region_order (S T : Set X) : regionOn z S ⊆ regionOn z T ↔ S ⊆ T :=
  ⟨fun h i t => (marker_in z T i).mp (h ((marker_in z S i).mpr t)),
    fun h _ t => ⟨t.1,fun _ v => h (t.2 _ v)⟩⟩

theorem region_transitive (S : Set X) :
    (∀ a ∈ regionOn z S, ∀ b, Mem b a → b ∈ regionOn z S) ↔ IsLowerSet S := by
  constructor
  · intro t j i l h
    rcases l.eq_or_lt with e|e
    · exact e ▸ h
    have b : Mem (pt (marker z i)) (pt (marker z j)) := by
      rw [← rank_lt_level,Direct.retract z]
      exact marker_strict z e
    exact (marker_in z _ _).mp (t _ ((marker_in z _ _).mpr h) _ b)
  intro h a u b v
  refine ⟨(ht_strict z v).trans u.1,?_⟩
  intro i m
  by_contra q
  have l : a ∈ regionOn z (Set.Iio i) :=
    ⟨u.1,fun j t => lt_of_not_ge fun w => q (h w (u.2 j t))⟩
  have p := (before_marker z i b).mpr ((ht_strict z v).trans ((before_marker z i _).mp l))
  exact lt_irrefl i (p.2 i m)

theorem region_inter {ι : Sort*} [Nonempty ι] (S : ι → Set X) :
    regionOn z (⋂ i, S i) = ⋂ i, regionOn z (S i) := by
  ext a
  simp only [regionOn,Set.mem_setOf_eq,Set.mem_iInter]
  refine ⟨fun h i => ⟨h.1,fun j t => h.2 j t i⟩,fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨(h i).1,fun j t i => (h i).2 j t⟩

theorem finite_region (F : Finset X) :
    regionOn z (F : Set X) = place z F '' {x | ht x < κ F.card} := by
  ext y
  constructor
  · intro t
    obtain ⟨a,rfl⟩ := (placed_iff z F y).mpr (fun _ v => t.2 _ v)
    exact ⟨a,(before_place z _ _).mp t.1,rfl⟩
  rintro ⟨a,t,rfl⟩
  exact ⟨(before_place z _ _).mpr t,fun _ v => (placed_iff z F _).mp ⟨a,rfl⟩ v⟩

theorem copy_region (p : X ↪o Y) :
    regionOn z (Set.range p) = push z p '' {x | Before z x} := by
  rw [← region_all,region_push,Set.image_univ]

theorem omega_region (p : ℕ ↪o X) :
    regionOn z (Set.range p) = Set.range (fun a => push z p (arrive z a)) := by
  have v : {x | Before z x} = Set.range (arrive z) :=
    Set.ext fun x => (arrive_range z x).symm
  rw [copy_region,v]
  exact (Set.range_comp (push z p) (arrive z)).symm

#print axioms finite_region
#print axioms copy_region
#print axioms omega_region
#print axioms marker_depends
#print axioms marker_in
#print axioms region_order
#print axioms region_transitive
#print axioms region_inter
#print axioms region_elementary
#print axioms onRegion
#print axioms region_all
#print axioms push_before
#print axioms region_push
#print axioms arrive_hull
#print axioms before_marker

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
