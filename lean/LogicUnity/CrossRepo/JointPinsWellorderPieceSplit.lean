import LogicUnity.CrossRepo.JointPinsWellorderPieceMorphism

/-!
# Exact changes of support under application, composition and evaluation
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

def twin (f : X → ℕ) : X ↪o X ×ₗ ℕ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (x,f x)) (fun _ _ h => Prod.Lex.left _ _ h)

def flat (X : Type) [LinearOrder X] := twin (fun _ : X => 0)
def flag (a : X) := twin fun x => if x = a then 1 else 0

theorem twin_eq (x a : X) : flat X x = flag a x ↔ x ≠ a := by
  change toLex (x,(0 : ℕ)) = toLex (x,if x = a then 1 else 0) ↔ _
  by_cases h : x = a <;> simp [h]

theorem flat_set (F : Finset X) (a : X) :
    (∀ x ∈ F, flat X x = flag a x) ↔ a ∉ F := by
  simp only [twin_eq]
  exact ⟨fun h t => h a t rfl,fun h _ t e => h (e ▸ t)⟩

theorem split_object (u : Stage z X) (a : X) :
    push z (flat X) u = push z (flag a) u ↔ a ∉ depends z u := by
  rw [compare_objects,flat_set]

theorem split_move (u : Move z X) (a : X) :
    sendMove z (flat X) u = sendMove z (flag a) u ↔ a ∉ positions z u := by
  rw [compare_moves,flat_set]

theorem comp_inj (u : Move z X) : Function.Injective (compose z u) := by
  intro v w t
  apply action_injective z
  funext x
  apply (elementary z u).injective
  rw [elementary_apply,elementary_apply,← action_compose,← action_compose,t]

theorem application_outside (u : Move z X) (v : Move z X) (t : x ∉ positions z u) :
    x ∉ positions z (application z u v) ↔ x ∉ positions z v := by
  rw [← split_move,← split_move,natural_application,natural_application,(split_move z u _).mpr t]
  exact (Direct.cancel z _).eq_iff

theorem application_union (u : Move z X) (v : Move z X) :
    positions z u ∪ positions z (application z u v) = positions z u ∪ positions z v := by
  ext x
  rw [Finset.mem_union,Finset.mem_union]
  by_cases t : x ∈ positions z u
  · exact iff_of_true (.inl t) (.inl t)
  exact or_congr Iff.rfl (not_iff_not.mp (application_outside z u v t))

theorem composition_outside (u : Move z X) (v : Move z X) (t : x ∉ positions z u) :
    x ∉ positions z (compose z u v) ↔ x ∉ positions z v := by
  rw [← split_move,← split_move,natural_composition,natural_composition,(split_move z u _).mpr t]
  exact (comp_inj z _).eq_iff

theorem composition_union (u : Move z X) (v : Move z X) :
    positions z u ∪ positions z (compose z u v) = positions z u ∪ positions z v := by
  ext x
  rw [Finset.mem_union,Finset.mem_union]
  by_cases t : x ∈ positions z u
  · exact iff_of_true (.inl t) (.inl t)
  exact or_congr Iff.rfl (not_iff_not.mp (composition_outside z u v t))

theorem action_outside (u : Move z X) (v : Stage z X) (t : x ∉ positions z u) :
    x ∉ depends z (action z u v) ↔ x ∉ depends z v := by
  rw [← split_object,← split_object,natural_action,natural_action,(split_move z u _).mpr t]
  exact (elementary z _).injective.eq_iff

theorem action_union (u : Move z X) (v : Stage z X) :
    positions z u ∪ depends z (action z u v) = positions z u ∪ depends z v := by
  ext x
  rw [Finset.mem_union,Finset.mem_union]
  by_cases t : x ∈ positions z u
  · exact iff_of_true (.inl t) (.inl t)
  exact or_congr Iff.rfl (not_iff_not.mp (action_outside z u v t))

#print axioms twin_eq
#print axioms flat_set
#print axioms split_object
#print axioms split_move
#print axioms comp_inj
#print axioms application_outside
#print axioms application_union
#print axioms composition_outside
#print axioms composition_union
#print axioms action_outside
#print axioms action_union

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
