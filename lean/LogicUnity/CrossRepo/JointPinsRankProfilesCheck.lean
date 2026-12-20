import LogicUnity.CrossRepo.JointPinsRankProfilesRead

/-!
# A check on proposed data without a supplied embedding

The argument of each formula is a finite tuple of decoded pairs.
The other consistency check uses the decoded subset and its ambient
rank to check the original answer at every literal target label.
The input rows and their predecessor graphs need not be finite.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Profiles
open Horizon LaverFBridge
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "O" => Set.Iio o
local notation "Ar" => Self ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
variable {u v : Self ho} {n m : ℕ}

def Output (R : Data z) (x y : Space o) :=
  ∃ n, x.val.rank ≤ (κ n).val ∧ Value (key z n) (R n) x y

theorem output_iff (u : Ar) (x y : Space o) :
    Output z (trace z u) x y ↔ u.val.val x = y := by
  constructor
  · rintro ⟨n,l,t⟩
    exact (read_iff z u l).mp t
  intro e
  obtain ⟨n,p⟩ := Reindex.cover z x
  exact ⟨n,(rank_lt.mp p).le,(read_iff z u (rank_lt.mp p).le).mpr e⟩

structure Checked (R : Data z) : Prop where
  total : ∀ x, ∃ y, Output z R x y
  transfer : ∀ n (φ : membership.Formula (Fin n)) (x y : Fin n → Space o),
    (∀ i, Output z R (x i) (y i)) → (φ.Realize y ↔ φ.Realize x)
  reads : ∀ n S p y a, Output z R (subsetCode (κ n) S) y → Output z R (levels o (κ n)) a →
    (R n S p ↔ objMem (levels o p) a ∧ objMem (levels o p) y)
  movement : Moving z R

theorem recorded (u : Ar) (n) (S : Set (Set.Iio (κ n))) (p : O) :
    trace z u n S p ↔ objMem (levels o p) (u.val.val (levels o (κ n))) ∧
      objMem (levels o p) (u.val.val (subsetCode (κ n) S)) := by
  letI := nonempty z n
  rw [←show levels o ((A).act u (κ n)) = u.val.val (levels o (κ n))
    from point_index u.val (κ n),level_lt]
  exact unary_image u _ S p

theorem passes (u : Ar) : Checked z (trace z u) := by
  refine ⟨fun x => ⟨_,(output_iff z u x _).mpr rfl⟩,?_,?_,trace_moves z u⟩
  · intro n φ x y h
    have e : u.val.val ∘ x = y := funext fun i => (output_iff z u _ _).mp (h i)
    rw [←e]
    exact (asEmbedding ho u).map_formula φ x
  intro n S p y a l k
  rw [←(output_iff z u _ _).mp l,←(output_iff z u _ _).mp k]
  exact recorded z u n S p

end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.output_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.recorded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.passes
