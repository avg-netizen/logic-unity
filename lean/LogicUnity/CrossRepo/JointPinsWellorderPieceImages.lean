import LogicUnity.CrossRepo.JointPinsWellorderPieceLimits

/-!
# Exact application range and agreement for every increasing reindexing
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
variable {W₀ : Type} [LinearOrder W₀]
local notation "Ω₀" => FirstUncountable
local notation "B" => movers z
local notation "mv" => motions («B»:=universeAlgebra ho) z
local notation "C" => universeComp ho
local notation "ap" => EmbeddingAlgebra.app (universeAlgebra ho)
local notation "ac" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "ev" => fun a : Self ho => Subtype.val (Subtype.val a)
variable {g v u' : Self ho}
local notation "sh" => Reindex.arrow z
local notation "imageAt" => Reindex.elementary z
local notation "gr" => fun (v : Self ho) (n : ℕ) => graphAt (Subtype.val v) (κ n)
local notation "K" => kappa (universeAlgebra ho)

theorem spectrum_image (h : StrictMono σ) (e : σ ≠ id) (v : Self₁) :
    spectrum z ((ap) ((sh) h e) v) = σ '' spectrum z v := by
  ext i
  have q (n : ℕ) : anchors z ((gr) ((ap) ((sh) h e) v) (σ n)) =
      (anchors z ((gr) v n)).image σ := by rw [← graph_of_shift,anchors_lift]
  constructor
  · intro t
    obtain ⟨k,l⟩ := (graph_late z _ _).mp t
    have u := l (σ (k+i+1)) (le_trans (show k ≤ k+i+1 by omega) h.le_apply)
    rw [q] at u
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp u
    refine ⟨j,(graph_spectrum z _ _ _ m).resolve_right ?_,rfl⟩
    have : j ≤ σ j := h.le_apply
    omega
  rintro ⟨j,m,rfl⟩
  obtain ⟨k,l⟩ := (graph_late z v _).mp m
  have u : σ j ∈ anchors z ((gr) ((ap) ((sh) h e) v) (σ (k+j+1))) := by
    rw [q]
    exact Finset.mem_image.mpr ⟨_,l _ (by omega),rfl⟩
  exact (graph_spectrum z _ _ _ u).resolve_right (h.injective.ne (by omega))

theorem spectrum_division (h : StrictMono σ) (e : σ ≠ id) (v : Self₁) :
    v ∈ Set.range ((ap) ((sh) h e)) ↔ spectrum z v ⊆ Set.range σ := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [spectrum_image]
    exact Set.image_subset_range _ _
  intro t
  apply ExistsUnique.exists
  apply (divides_iff _ _).mp
  apply equal_by_graphs z
  intro k
  refine ⟨σ k,h.le_apply,(same_read_iff _ _).mpr ?_⟩
  apply (object_range z h _).mpr
  intro i u
  rcases graph_spectrum z v i (σ k) u with p|p
  · exact t p
  exact ⟨k,p.symm⟩

theorem same_on_subset (h : StrictMono σ) (q : StrictMono τ) (S : Set ℕ)
    (e : σ '' S = τ '' S) : ∀ i ∈ S, σ i = τ i := by
  have l : StrictMono (fun x : S => σ x) := fun _ _ t => h t
  have r : StrictMono (fun x : S => τ x) := fun _ _ t => q t
  have g : (fun x : S => σ x) = (fun x : S => τ x) := by
    apply (l.range_inj r).mp
    ext i
    exact (show i ∈ Set.range (fun x : S => σ x) ↔ i ∈ σ '' S from
      ⟨fun ⟨x,p⟩ => ⟨_,x.prop,p⟩,fun ⟨x,m,p⟩ => ⟨⟨x,m⟩,p⟩⟩).trans (by
      rw [e]
      exact ⟨fun ⟨x,m,p⟩ => ⟨⟨x,m⟩,p⟩,fun ⟨x,p⟩ => ⟨_,x.prop,p⟩⟩)
  exact fun i m => congrFun g ⟨i,m⟩

theorem spectrum_agreement (h : StrictMono σ) (e : σ ≠ id) (q : StrictMono τ) (p : τ ≠ id)
    (v : Self₁) :
    (ap) ((sh) h e) v = (ap) ((sh) q p) v ↔ ∀ i ∈ spectrum z v, σ i = τ i := by
  constructor
  · intro t
    apply same_on_subset h q
    rw [← spectrum_image z h e,← spectrum_image z q p,t]
  intro t
  apply equal_by_graphs z
  intro k
  obtain ⟨n,l,m⟩ := spectrum_unbounded z v k
  refine ⟨n,l,(object_agreement z h q _).mpr ?_⟩
  intro i d
  exact t i ((graph_spectrum z v i n d).elim id (fun a => a.symm ▸ m))

#print axioms spectrum_image
#print axioms spectrum_division
#print axioms same_on_subset
#print axioms spectrum_agreement

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
