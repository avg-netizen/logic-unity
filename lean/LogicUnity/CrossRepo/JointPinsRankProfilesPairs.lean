import LogicUnity.CrossRepo.JointPinsRankProfilesGlue

/-!
# Only pairwise compatibility of whole rows is needed

One row must witness movement. With this proviso, a separate embedding
for each pair of rows suffices for a unique simultaneous realizer.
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

def Compatible (R : Data z) :=
  ∀ n m : ℕ, n ≤ m → ∃ u : Self ho, trace z u n = R n ∧ trace z u m = R m

theorem pairwise (R : Data z) :
    (∃! u : Self ho, trace z u = R) ↔ Moving z R ∧ Compatible z R := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact ⟨trace_moves z u,fun _ _ _ => ⟨u,rfl,rfl⟩⟩
  rintro ⟨⟨j,h⟩,t⟩
  choose f w using fun n => (t n n le_rfl).imp (fun _ p => p.1)
  have l (n m) (p : n ≤ m) : trace z (f n) n = trace z (f m) n := by
    obtain ⟨v,a,b⟩ := t n m p
    exact (w n).trans (a.symm.trans (lower z p (b.trans (w m).symm)))
  have k : ∃ n, trace z (f n) n Set.univ (κ n) := ⟨j,by rw [w]; exact h⟩
  obtain ⟨u,e⟩ := glue_actual z f l k
  have a : trace z u = R := funext (fun i => (e i).trans (w i))
  exact ⟨u,a,fun _ b => trace_inj z (b.trans a.symm)⟩

def Prefixes (R : Data z) :=
  ∀ n, ∃ u : Self ho, ∀ i ≤ n, trace z u i = R i

theorem pairs_prefixes (R : Data z) : Compatible z R ↔ Prefixes z R := by
  constructor
  · intro t n
    obtain ⟨u,a,_⟩ := t n n le_rfl
    refine ⟨u,?_⟩
    intro i l
    obtain ⟨v,p,q⟩ := t i n l
    exact (lower z l (a.trans q.symm)).trans p
  intro h n m p
  obtain ⟨u,t⟩ := h m
  exact ⟨u,t n p,t m le_rfl⟩

theorem realize (R : Data z) :
    (∃! u : Self ho, trace z u = R) ↔ Moving z R ∧ Prefixes z R := by
  rw [pairwise,pairs_prefixes]

end Profiles

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.pairwise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.pairs_prefixes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Profiles.realize
