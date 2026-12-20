import LogicUnity.CrossRepo.JointPinsWellorderCoreHeight
import LogicUnity.CrossRepo.JointPinsWellorderSameOrder

/-!
# Intrinsic comparisons on finite tuples depend only on their joint order
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

variable {α β : Type} [Fintype α] [Fintype β]
variable {w₁ : α → Set.Iio o} {w₂ : β → Set.Iio o}
variable {v₁ : Set.Iio o → α → Set.Iio o} {v₂ : Set.Iio o → β → Set.Iio o}


noncomputable def placed (i : ℕ) (f : α → O) : State O := (Finset.univ.image f,i)

theorem place_state (x : State O) :
    ∃ f : Fin x.1.card → O, placed x.2 f = x := by
  let e := Limit.listing x.1
  refine ⟨fun i => (e i).val,Prod.ext ?_ rfl⟩
  ext i
  change i ∈ Finset.univ.image _ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact (e k).prop
  intro t
  obtain ⟨k,w⟩ := e.surjective ⟨i,t⟩
  exact ⟨k,Finset.mem_univ _,congrArg Subtype.val w⟩

theorem placed_under : FitsUnder d (placed i w₁) ↔ ∀ k, w₁ k < d := by
  constructor
  · exact fun h k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  intro h a e
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp e
  exact h k

theorem map_tuple {X : Type*} [LinearOrder X] [DecidableEq X] (e : X ↪o O) (r : α → X) (i : ℕ) :
    Limit.map e (Finset.univ.image r,i) = placed i (e ∘ r) := by
  refine Prod.ext ?_ rfl
  ext x
  simp only [Limit.map,placed,Finset.mem_map,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩
  rintro ⟨k,rfl⟩
  exact ⟨_,⟨k,rfl⟩,rfl⟩

theorem compare_tuples {a : α → O} {b : β → O}
    (h : SameOrder (Sum.elim a b) (Sum.elim w₁ w₂)) (L : Leveled) (i n : ℕ) :
    Limit.Less (root L : (initial L).A) (placed i a) (placed n b) ↔
    Limit.Less (root L : (initial L).A) (placed i w₁) (placed n w₂) := by
  let T := Set.range (Sum.elim a b)
  let c := fun k => (⟨a k,.inl k,rfl⟩ : T)
  let d := fun k => (⟨b k,.inr k,rfl⟩ : T)
  let e : T ↪o O := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ t => t)
  obtain ⟨g,r⟩ := h.range
  have p : g ∘ c = w₁ := funext (fun k => r (.inl k))
  have q : g ∘ d = w₂ := funext (fun k => r (.inr k))
  have t := (Limit.less_map (root L : (initial L).A) e (Finset.univ.image c,i)
    (Finset.univ.image d,n)).trans (Limit.less_map _ g _ _).symm
  rw [map_tuple e c i,map_tuple e d n,map_tuple g c i,map_tuple g d n,p,q] at t
  exact t


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.place_state
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.placed_under
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.compare_tuples
