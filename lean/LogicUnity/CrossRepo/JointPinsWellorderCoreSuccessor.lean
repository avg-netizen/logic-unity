import LogicUnity.CrossRepo.JointPinsWellorderCoreRound

/-!
# Exact successor evaluation and closed endpoints for unseparated intervals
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

theorem Value.after (v : Value z p g a) :
    Value z p (Windows.after (ho:=ho) ∘ g) (Windows.after (ho:=ho) a) := by
  obtain ⟨b,e⟩ := Value.total z p (Windows.after (ho:=ho) ∘ g)
  have u : a < b := (v.lt z e).mpr (((v.eq z v).mp rfl).mono z (fun _ _ => before_after (ho:=ho) _))
  obtain ⟨r,f,h,t,w⟩ := joint z p (Windows.after (ho:=ho) a)
  have k : b ≤ Windows.after (ho:=ho) a := ((t.comp z e).le z w).mpr
    ((((t.comp z v).lt z w).mp (before_after (ho:=ho) _)).mono z (fun _ l => after_le (ho:=ho) l))
  exact k.antisymm (after_le (ho:=ho) u) ▸ e

theorem HullLevel.after (t : HullLevel z n a) : HullLevel z n (Windows.after (ho:=ho) a) := by
  induction n generalizing a with
  | zero =>
    have h : IsSuccPrelimit (κ 0).val := Strong.prelimit (a:=z.val) z.prop
    exact h.succ_lt (show a.val < (κ 0).val from t)
  | succ n ih =>
    obtain ⟨f,w,h⟩ := t
    exact ⟨_,w.after z,fun _ l => ih (h _ l)⟩

theorem InHull.after (t : InHull z a) : InHull z (Windows.after (ho:=ho) a) := by
  obtain ⟨n,h⟩ := t
  exact ⟨n,h.after z⟩

theorem missed (t : ¬Separates z a b) (l : a < b) :
    ∀ p, a ≤ p → p ≤ b → ¬InHull z p := by
  intro p u v h
  rcases u.eq_or_lt with rfl|m
  · exact t ⟨_,h.after z,before_after (ho:=ho) _,after_le (ho:=ho) l⟩
  exact t ⟨_,h,m,v⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.after
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.after
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.missed
