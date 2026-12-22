import LogicUnity.CrossRepo.JointPinsWellorderPieceMemberMap
import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Restricting elementary comparisons between membership substructures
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
variable {S₁ : membership.ElementarySubstructure M} {S₂ : membership.ElementarySubstructure N}
  {S₃ : membership.ElementarySubstructure W}

noncomputable def restrictMap (u : M ↪ₑ[membership] N)
    (h : ∀ a ∈ S₁, u a ∈ S₂) : S₁ ↪ₑ[membership] S₂ := by
  let g : S₁ → S₂ := fun a => ⟨u a.val,h a.val a.prop⟩
  refine ⟨g,fun _ φ x => ?_⟩
  have t := S₂.subtype.map_formula φ (g ∘ x)
  have e := u.map_formula φ (S₁.subtype ∘ x)
  exact t.symm.trans (e.trans (S₁.subtype.map_formula φ x))

theorem restrict_apply (u : M ↪ₑ[membership] N)
    (h : ∀ a ∈ S₁, u a ∈ S₂) (a : S₁) : (restrictMap u h a).val = u a.val := rfl

noncomputable def surjIso (f : M ↪ₑ[membership] N) (t : Function.Surjective f) :
    M ≃[membership] N :=
  ⟨_root_.Equiv.ofBijective f ⟨f.injective,t⟩,f.toEmbedding.map_fun',f.toEmbedding.map_rel'⟩

noncomputable def restrictIso (u : M ↪ₑ[membership] N)
    (h : u '' (S₁ : Set M) = (S₂ : Set N)) : S₁ ≃[membership] S₂ := by
  have t : ∀ a ∈ S₁, u a ∈ S₂ :=
    fun a v => (show u a ∈ (S₂ : Set N) from h ▸ Set.mem_image_of_mem u v)
  apply surjIso (restrictMap u t)
  intro y
  have m : y.val ∈ u '' (S₁ : Set M) := h.symm ▸ y.prop
  obtain ⟨a,v,e⟩ := m
  exact ⟨⟨a,v⟩,Subtype.ext e⟩

theorem restrictIso_apply (u : M ↪ₑ[membership] N)
    (h : u '' (S₁ : Set M) = (S₂ : Set N)) (a : S₁) :
    (restrictIso u h a).val = u a.val := rfl

noncomputable def rangeIso (u : M ↪ₑ[membership] N)
    (h : Set.range u = (S₂ : Set N)) : M ≃[membership] S₂ := by
  let g : M → S₂ := fun a => ⟨u a,show u a ∈ (S₂ : Set N) from h ▸ (Set.mem_range_self a)⟩
  have r : ∀ {n} (φ : membership.Formula (Fin n)) (x : Fin n → M),
      φ.Realize (g ∘ x) ↔ φ.Realize x :=
    fun {_} φ x => (S₂.subtype.map_formula φ (g ∘ x)).symm.trans (u.map_formula φ x)
  refine surjIso (M:=M) (N:=S₂) ⟨g,fun _ => r⟩ ?_
  intro y
  have m : y.val ∈ Set.range u := h.symm ▸ y.prop
  obtain ⟨a,e⟩ := m
  exact ⟨a,Subtype.ext e⟩

theorem rangeIso_apply (u : M ↪ₑ[membership] N)
    (h : Set.range u = (S₂ : Set N)) (a : M) :
    (rangeIso u h a).val = u a := rfl

#print axioms restrictMap
#print axioms restrict_apply
#print axioms surjIso
#print axioms restrictIso
#print axioms restrictIso_apply
#print axioms rangeIso
#print axioms rangeIso_apply

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
