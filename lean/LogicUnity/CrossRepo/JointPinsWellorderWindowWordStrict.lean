import LogicUnity.CrossRepo.JointPinsWellorderWindowProductBounds

/-!
# Eliminating the weak edges completely

Select intervals whose endpoints must be distinguished. One
ordinal per interval suffices. The only inequalities are strict
ones, tested after finite compositions of the original actions.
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


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

structure Prices (p r : O) (x : ℕ → O) (E : Edges) (v : ℕ × ℕ → O) : Prop where
  root : ∀ e ∈ E, ∀ w, x e.2 ≤ product z w p → v e < ground z w r
  edge : ∀ e ∈ E, ∀ t ∈ E, ∀ w, x t.2 ≤ product z w (x e.1) → v t < ground z w (v e)

def boundsAt (p r : O) (x : ℕ → O) (E : Edges) (v : ℕ × ℕ → O) :=
  insert (p,r) ((fun e => (x e.1,v e)) '' E)

theorem Prices.build (h : Prices z p q x E g') (t : κ 1 ≤ p) :
    ∃ f, Projection z f ∧ f p ≤ q ∧ ∀ e ∈ E, f (x e.1) < f (x e.2) := by
  let B' := boundsAt p q x E g'
  have r : (p,q) ∈ B' := .inl rfl
  have v : Spread z B' := ⟨p,q,r,t⟩
  refine ⟨_,ceiling_projection z v,ceilingMap_le z v (w:=[]) r le_rfl,?_⟩
  intro e u
  have a : (x e.1,g' e) ∈ B' := .inr ⟨e,u,rfl⟩
  refine lt_of_le_of_lt (ceilingMap_le z v (w:=[]) a le_rfl) ?_
  obtain ⟨b,d,m,w,l,k⟩ := price z v (x e.2)
  rw [k]
  rcases m with r|⟨s,y,r⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    exact h.root e u w l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  exact h.edge _ y _ u w l

theorem Projection.prices (h : Projection z f) (p : O)
    (u : ∀ e ∈ E, f (x e.1) < f (x e.2)) :
    Prices z p (f p) x E (fun e => f (x e.1)) :=
  ⟨fun _ t w v => (u _ t).trans_le ((h.monotone v).trans (h.word z w _)),
    fun _ _ _ t w v => (u _ t).trans_le ((h.monotone v).trans (h.word z w _))⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Prices.build
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Projection.prices
