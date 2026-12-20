import LogicUnity.CrossRepo.JointPinsWellorderMovingPower
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Principal ordinal terms and their two Veblen arguments

A descending sequence starting at a term also starts below the
successor power of its logarithm. Its leading power is therefore
already outside the well-founded part.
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

structure Args (o : Ordinal.{u}) where
  point : Set.Iio o
  leftArg : Set.Iio o → Ordinal.{u+1}
  rightArg : Set.Iio o → Ordinal.{u+1}

def Args.left (a : Args o) : Term o := ⟨a.point,a.leftArg⟩
def Args.right (a : Args o) : Term o := ⟨a.point,a.rightArg⟩

noncomputable def Args.value (a : Args o) : Term o :=
  ⟨a.point,fun t => veblen (a.leftArg t) (a.rightArg t)⟩

noncomputable def principal (x : Term o) : Args o :=
  ⟨x.arg,fun a => invVeblen₁ (Ordinal.log ω (x.val a)),
    fun a => invVeblen₂ (Ordinal.log ω (x.val a))⟩

theorem principal_value (x : Term o) (t : O) :
    (principal x).value.val t = ω ^ Ordinal.log ω (x.val t) :=
  veblen_invVeblen₁_invVeblen₂ _

theorem principal_lower (x : Term o) :
    Lt z (principal x).right (principal x).value := by
  change Pair z x.arg x.arg (fun a b => (principal x).right.val a < (principal x).value.val b)
  refine diagonal z (SeedAll z x.arg _ ?_)
  intro t
  rw [principal_value]
  exact invVeblen₂_lt _

theorem Starts.principal_lt (t : Starts z x) (h : Lt z x y) :
    Lt z (principal x).value y := by
  change Pair z x.arg y.arg (fun a b => (principal x).value.val a < y.val b)
  refine ((h.pair z).first z (t.positive z)).mono z ?_
  rintro a b ⟨u,m⟩
  rw [principal_value]
  exact (Ordinal.opow_log_le_self _ u).trans_lt m

theorem Starts.leading (t : Starts z x) : Starts z (principal x).value := by
  by_contra h
  have v : Good z (principal x).value := h
  have m : Good z (x.map (Ordinal.log ω)) := by
    refine v.of_le z (diagonal z (SeedAll z x.arg _ ?_))
    intro a
    rw [principal_value]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.le_apply
  have r := (m.succ z).exponential z
  apply r
  apply t.after z
  change Pair z x.arg x.arg (fun a b => x.val a < ω ^ Order.succ (Ordinal.log ω (x.val b)))
  exact diagonal z (SeedAll z x.arg _ fun _ => Ordinal.lt_opow_succ_log_self one_lt_omega0 _)

theorem no_fixed_seed (g : ℕ → Term o) (p : O) (e : ∀ n, (g n).arg = p)
    (l : ∀ n, Lt z (g (n+1)) (g n)) : False := by
  have k : Descends z (Term.val ∘ g) (Term.arg ∘ g) := fun n => Pair.reverse z (l n)
  obtain ⟨n,v⟩ := k.unbounded z p
  exact (e n).not_gt v


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.principal_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Starts.leading
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.no_fixed_seed
