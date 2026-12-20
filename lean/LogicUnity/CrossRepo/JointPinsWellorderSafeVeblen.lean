import LogicUnity.CrossRepo.JointPinsWellorderVeblenSplit

/-!
# Closure of the well-founded part under binary Veblen

Starting below a minimal failing Veblen value, repeatedly pass
to the second inverse Veblen argument of the leading power. Each
step stays at the same seed, contradicting bounded sampling.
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

variable {a : Args o} {x : Term o}

theorem Starts.child (s : Starts z x) : Lt z (principal x).right x := by
  change Pair z x.arg x.arg (fun u v => (principal x).right.val u < x.val v)
  refine diagonal z ((s.positive z).mono z ?_)
  exact fun _ m => (invVeblen₂_lt _).trans_le (Ordinal.opow_log_le_self _ m)

theorem FirstBoth.impossible (h : FirstBoth z a) : False := by
  obtain ⟨t,l,s⟩ := h.1.1.2.2.prior z
  let g := fun n => Nat.rec (motive:=fun _ => Term o) t (fun _ v => (principal v).right) n
  have w (n : ℕ) : Starts z (g n) ∧ Lt z (g n) a.value ∧ (g n).arg = t.arg := by
    induction n with
    | zero => exact ⟨s,l,rfl⟩
    | succ n ih =>
      have v := ih.1.principal_lt z ih.2.1
      exact ⟨h.smaller z (ih.1.leading z) v,(principal_lower z _).trans z v,ih.2.2⟩
  exact no_fixed_seed z g t.arg (fun n => (w n).2.2) (fun n => (w n).1.child z)

theorem Good.veblen (a : Args o) (m : Good z a.left) (u : Good z a.right) : Good z a.value := by
  intro t
  obtain ⟨_,r⟩ := first_both z ⟨a,m,u,t⟩
  exact r.impossible z

theorem Safe.veblen (h : Safe z α) (t : Safe z β) : Safe z (Ordinal.veblen α β) := by
  let a : Args o := ⟨κ 0,fun _ => α,fun _ => β⟩
  apply (constant_iff z (κ 0) _).mp
  exact Good.veblen z a ((constant_iff z _ _).mpr h) ((constant_iff z _ _).mpr t)


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.FirstBoth.impossible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.veblen
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.veblen
