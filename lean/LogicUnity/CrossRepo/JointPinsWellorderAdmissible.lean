import LogicUnity.CrossRepo.JointPinsWellorderSeed

/-!
# A single sampled comparison preserves a move

At the initial coordinate we use the image of the proposed bound.
A later move only needs a cut large enough for the two coordinates
and the image in the inequality.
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

theorem seed_bound {x a : O} (l : x ≤ (j) a) {Q : O → Prop} (t : ∀ b ≤ a, Q b) :
    Seed z x Q := by
  obtain ⟨n,u⟩ := orbit_cofinal z a
  let d := κ n
  let w : Set.Iio d := ⟨a,u⟩
  let p := under z.val d w
  let q : Set.Iio ((j) d) := ⟨x,l.trans_lt ((Horizon.index_strict z.val) u)⟩
  letI : Nonempty (Set.Iio d) := ⟨w⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨q⟩
  have h : (Main d).Large {s | p < q ↔ s p < s q} := (Pres d).pair_ae p q
  have v : q ≤ p := l
  refine ⟨d,inferInstance,q,rfl,?_⟩
  refine (h.inter (Strong.constants (a:=z.val) z.prop w)).mono ?_
  rintro s ⟨m,k⟩
  have r : s q ≤ s p := le_of_not_gt fun y => v.not_gt (m.mpr y)
  exact t _ (r.trans_eq k)

local notation "act" => Bounds.actions A z

theorem permits_large [Nonempty (Set.Iio d)] (p q : Hi)
    (u : (j) p.val < (j) d) (k : Option ℕ)
    (h : Bounds.Problem.Permits (Bounds.tail act) p.val k q.val) :
    (Main d).Large {s | Bounds.Problem.Permits act (s p).val k (s q).val} := by
  letI : Nonempty Hi := ⟨p⟩
  cases k with
  | none => exact ((Pres d).lt_iff_ae q p).mp h
  | some k =>
    let r : Hi := ⟨(U) (k+1) p.val,(decreasing z p.val (Nat.zero_le (k+1))).trans_lt u⟩
    have v : q ≤ r := h
    have m : (Main d).Large {s | r < q ↔ s r < s q} := (Pres d).pair_ae r q
    refine (m.inter (shift_large z k p r rfl)).mono ?_
    rintro s ⟨w,l⟩
    have t : s q ≤ s r := le_of_not_gt fun b => v.not_gt (w.mpr b)
    exact (show (s q).val ≤ (s r).val from t).trans_eq l.symm


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.seed_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.permits_large
