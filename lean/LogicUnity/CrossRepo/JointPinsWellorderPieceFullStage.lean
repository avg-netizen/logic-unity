import LogicUnity.CrossRepo.JointPinsWellorderPieceSites
import LogicUnity.CrossRepo.JointPinsWellorderDirectBlockLeg
import LogicUnity.CrossRepo.JointPinsWellorderDirectTest

/-!
# Full stages are classified by the input with a final copy of the naturals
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
local notation "BX" => onRegion z (Set.univ : Set (X ⊕ₗ ℕ))
local notation "BY" => onRegion z (Set.univ : Set (Y ⊕ₗ ℕ))
local notation "Ω₀" => FirstUncountable

noncomputable def fullIso : Stage z X ≃[membership] BX := by
  refine rangeIso (blockLeg z) ?_
  ext x
  change x ∈ Set.range (block z) ↔ x ∈ BX
  rw [block_range,head,← rank_lt_level,sub_low]
  rfl

theorem fullIso_apply (x : Stage z X) : (fullIso z x).val = block z x := rfl

theorem pull_membership (e : M ↪ₑ[membership] N) (w : WellFounded (@Mem N _)) :
    WellFounded (@Mem M _) :=
  Subrelation.wf (fun {_ _} h => (map_mem e _ _).mp h) (InvImage.wf e w)

theorem full_safe : Sound z X ↔ Safe z (X ⊕ₗ ℕ) :=
  ⟨pull_membership (fullIso z).symm.toElementaryEmbedding,
    pull_membership (fullIso z).toElementaryEmbedding⟩

theorem full_compare (h : Sound z Y) :
    Nonempty (Stage z X ↪ₑ[membership] Stage z Y) ↔ Nonempty ((X ⊕ₗ ℕ) ↪o (Y ⊕ₗ ℕ)) := by
  rw [← comparison_iff z ((full_safe z).mp h)]
  constructor
  · rintro ⟨f⟩
    exact ⟨(fullIso z).toElementaryEmbedding.comp (f.comp (fullIso z).symm.toElementaryEmbedding)⟩
  rintro ⟨f⟩
  exact ⟨(fullIso z).symm.toElementaryEmbedding.comp (f.comp (fullIso z).toElementaryEmbedding)⟩

theorem full_mem_iff (h : Sound z Y) :
    (∃ f : Stage z X → Stage z Y, PreservesMem f) ↔ Nonempty ((X ⊕ₗ ℕ) ↪o (Y ⊕ₗ ℕ)) := by
  constructor
  · rintro ⟨f,t⟩
    let e := (fullIso z (X:=X)).symm.toElementaryEmbedding
    let d := (fullIso z (X:=Y)).toElementaryEmbedding
    exact reflect_order z ((full_safe z).mp h) (d ∘ f ∘ e)
      (fun {_ _} l => (map_mem d _ _).mp (t ((map_mem e _ _).mp l)))
  intro t
  obtain ⟨f⟩ := (full_compare z h).mpr t
  exact ⟨f,fun {_ _} l => (map_mem f _ _).mp l⟩

theorem full_classified (h : Sound z Y) :
    (∃! _ : Stage z X ≃[membership] Stage z Y, True) ↔
      Nonempty ((X ⊕ₗ ℕ) ≃o (Y ⊕ₗ ℕ)) := by
  rw [← iso_compare z ((full_safe z).mp h)]
  constructor
  · rintro ⟨u,_⟩
    let e := (fullIso z (X:=X)).symm
    let d := fullIso z (X:=Y)
    exact ⟨surjIso (d.toElementaryEmbedding.comp (u.toElementaryEmbedding.comp e.toElementaryEmbedding))
      (d.surjective.comp (u.surjective.comp e.surjective))⟩
  rintro ⟨u⟩
  let e := fullIso z (X:=X)
  let d := (fullIso z (X:=Y)).symm
  let f := surjIso (d.toElementaryEmbedding.comp (u.toElementaryEmbedding.comp e.toElementaryEmbedding))
    (d.surjective.comp (u.surjective.comp e.surjective))
  exact ⟨f,trivial,fun g _ => iso_rigid (pull_membership f.toElementaryEmbedding h)
    (Direct.extensional h.model) g f⟩

theorem safe_iff : Iterable z ↔ ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X], Safe z X := by
  constructor
  · intro h X _ _
    exact pull_membership (onRegion z (Set.univ : Set X)).subtype (h X)
  intro h X _ _
  haveI : WellFoundedLT (X ⊕ₗ ℕ) := ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  exact (full_safe z).mpr (h _)

theorem safe_uncountable [WellFoundedLT X] [Uncountable X] :
    Iterable z ↔ Safe z X := by
  refine ⟨fun h => (safe_iff z).mp h X,?_⟩
  intro h
  apply (Direct.iterable_iff z).mpr
  intro Y _ _ _
  haveI : WellFoundedLT (Y ⊕ₗ ℕ) := ⟨Sum.lex_wf (wellFounded_lt (α:=Y)) (wellFounded_lt (α:=ℕ))⟩
  haveI : Countable (Y ⊕ₗ ℕ) := by change Countable (Y ⊕ ℕ); infer_instance
  obtain ⟨p⟩ := countable_inside (Y ⊕ₗ ℕ) X
  exact (full_safe z).mpr (into_safe z h p)

theorem safe_omega : Iterable z ↔ Safe z Ω₀ := by
  haveI := first_uncountable
  exact safe_uncountable z

theorem critical_of_safe (h : Safe z Ω₀) : Critical ∧ Tables :=
  iterable_tests z ((safe_omega z).mpr h)

#print axioms fullIso
#print axioms fullIso_apply
#print axioms pull_membership
#print axioms full_safe
#print axioms full_compare
#print axioms full_mem_iff
#print axioms full_classified
#print axioms safe_iff
#print axioms safe_uncountable
#print axioms safe_omega
#print axioms critical_of_safe

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
