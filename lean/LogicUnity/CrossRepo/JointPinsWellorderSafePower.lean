import LogicUnity.CrossRepo.JointPinsWellorderDigits

/-!
# Closure of safe bounds under ordinal exponentiation

Every start must be positive on a large event. In particular the
descending remainders are nonzero there, so their leading exponents
are strictly smaller.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {x y v : Term o} {P : Term o → Prop}
variable {f : Ordinal.{u+1} → Ordinal.{u+1}}

theorem Lt.same_seed {g : Ordinal.{u+1} → Ordinal.{u+1}}
    (w : Seed z x.arg (fun t => f (x.val t) < g (x.val t))) :
    Lt z (x.map f) (x.map g) := by
  obtain ⟨d,b,v,t,k⟩ := w
  exact ⟨d,b,v,v,t,t,k⟩

theorem Safe.power (a : Safe z α) (b : Safe z β) (v : 1 < α) : Safe z (α ^ β) := by
  intro x t r
  have m : ∃ y, Failing z (α ^ β) y := ⟨x,t,r⟩
  have l (y : Term o) (h : Failing z (α ^ β) y) : Below z (y.map (Ordinal.log α)) β :=
    (Seed.both z h.2 (h.1.positive z)).mono z
      (fun _ u => (Ordinal.lt_opow_iff_log_lt v u.2).mp u.1)
  have g := b.choose z m l
  obtain ⟨y,u⟩ := a.choose z g (f:=head α) (fun _ h =>
    Seed.mono z h.1.2 (fun _ _ => Ordinal.div_opow_log_lt _ v))
  have s := Smallest.failing z u
  apply u.1.2 _ s
  change Lt z (y.map (Ordinal.log α ∘ rest α)) (y.map (Ordinal.log α))
  refine Lt.same_seed z ?_
  refine (s.1.positive z).mono z ?_
  intro t w
  exact (Ordinal.lt_opow_iff_log_lt v w).mp (Ordinal.mod_lt _ (Ordinal.opow_pos _ v.pos).ne')

theorem Safe.countable {ι : Type} [Countable ι] (f : ι → Ordinal.{u+1})
    (m : ∀ i, Safe z (f i)) : Safe z (⨆ i, f i) := by
  intro x t r
  have k : Seed z x.arg (fun a => ∃ i, x.val a < f i) :=
    Seed.mono z r (fun _ l => Ordinal.lt_iSup_iff.mp l)
  obtain ⟨i,u⟩ := Seed.pick z (fun i a => x.val a < f i) k
  exact m i x t u

theorem Safe.small_sup {d : O} (v : d < κ 0)
    (f : Set.Iio d → Ordinal.{u+1}) (m : ∀ i, Safe z (f i)) :
    Safe z (⨆ i, f i) := by
  intro x t r
  let Q := fun i a => ∃ h : i < d, x.val a < f ⟨i,h⟩
  have k : Seed z x.arg (fun a => ∃ i < d, Q i a) := by
    refine Seed.mono z r ?_
    intro a l
    obtain ⟨i,u⟩ := Ordinal.lt_iSup_iff.mp l
    exact ⟨i.val,i.prop,i.prop,u⟩
  obtain ⟨i,u,w⟩ := Seed.choose_below z v Q k
  exact m ⟨i,u⟩ x t (w.mono z (fun _ h => h.choose_spec))


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.power
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.small_sup
