import LogicUnity.CrossRepo.JointPinsWellorderCoreLiftedTight

/-!
# Exact naturality of scales along arbitrary rank lifts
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


theorem Scale.wf (u : Scale L d u₀) : WellFounded (Previous L d) :=
  Subrelation.wf (fun t => u.strict t) (InvImage.wf u₀ wellFounded_lt)

theorem LiftRank.eq (r : Scale L d v₀) (w : Scale L ((j) d) u₀)
    (t : LiftRank z v₀ s a) : a = u₀ s := by
  induction s using w.wf.induction generalizing a with
  | h s ih =>
    rcases lt_trichotomy a (u₀ s) with l|l|l
    · obtain ⟨b,e,m⟩ := w.tight l
      obtain ⟨v,y⟩ := LiftRank.total z v₀ b
      exact ((y.strict z r t e).ne ((ih b e y).trans m)).elim
    · exact l
    obtain ⟨b,e,m⟩ := t.tight z r l
    exact ((w.strict e).ne' (ih b e m)).elim

theorem RealTuple.scale {f : O → Fin n → O} {t : Fin n → O}
    (h : RealTuple z p f t) (v : Scale L d v₀) (u : Scale L ((j) d) u₀) (i : ℕ) :
    Value z p (fun x => v₀ (placed i (f x))) (u₀ (placed i t)) := by
  obtain ⟨b,w⟩ := Value.total z p (fun x => v₀ (placed i (f x)))
  have r : LiftRank z v₀ (placed i t) b := ⟨n,i,p,f,t,h,rfl,w⟩
  exact r.eq z v u ▸ w

theorem Scale.image (v : Scale L d v₀) (u : Scale L ((j) d) u₀) (t : Fin n → O) (i : ℕ) :
    u₀ (placed i ((j) ∘ t)) = (j) (v₀ (placed i t)) := by
  let p := c₀
  have h : RealTuple z p (fun _ => t) ((j) ∘ t) := fun k => Value.constant z p (t k)
  have e := h.scale z v u i
  exact (e.eq z (Value.constant z p (v₀ (placed i t)))).mpr
    (Terms.SeedAll z _ _ (fun _ => rfl))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.LiftRank.eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.RealTuple.scale
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.image
