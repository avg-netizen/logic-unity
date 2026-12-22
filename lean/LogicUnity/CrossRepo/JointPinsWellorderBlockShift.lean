import LogicUnity.CrossRepo.JointPinsWellorderDirectRoots
import LogicUnity.CrossRepo.JointPinsWellorderDirectApproximate

/-!
# Eventual translation of the tail generators
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X

noncomputable def shift (n : ℕ) : Move z X := (B X).put ∅ (D n)

theorem shift_at (F : Finset X) (n : ℕ) :
    shift z n = (B X).put F (D (F.card + n)) := by
  rw [← send_shift,(B X).move (Finset.empty_subset F)]
  rfl

theorem shift_inj : Function.Injective (shift z (X:=X)) := by
  intro i j e
  have h := congrArg (critical z) e
  unfold shift at h
  rw [tail_crit,tail_crit] at h
  exact (threshold_strict z).injective h

def Shifts (u : Move z X) (k : ℕ) :=
  ∃ N, ∀ n, N ≤ n → application z u (shift z n) = shift z (n + k)

theorem root_shift (F : Finset X) : Shifts z (rootAt z F) 1 := by
  refine ⟨0,fun n _ => ?_⟩
  rw [rootAt,shift_at z F n,application_put,shift_at z F (n+1),← Nat.add_assoc]
  exact congrArg ((B X).put F) (Products.Abstract.jj («B»:=A) z (Nat.zero_le _))

theorem compose_app (u v w : Move z X) :
    application z (compose z u v) w = application z u (application z v w) := by
  obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (B X).three (B X) (B X) u v w
  simp only [compose_put,application_put,(universeLaws ho).left]

variable {z} {u v : Move z X}

theorem Shifts.unique (p : Shifts z u i) (q : Shifts z u j) : i = j := by
  obtain ⟨l,p⟩ := p
  obtain ⟨m,q⟩ := q
  exact Nat.add_left_cancel (shift_inj z ((p (max l m) (le_max_left ..)).symm.trans
    (q _ (le_max_right ..))))

theorem Shifts.comp (p : Shifts z u i) (q : Shifts z v j) :
    Shifts z (compose z u v) (j + i) := by
  obtain ⟨l,p⟩ := p
  obtain ⟨m,q⟩ := q
  refine ⟨max l m,fun n h => ?_⟩
  rw [compose_app,q _ (by omega),p _ (by omega),Nat.add_assoc]

theorem Shifts.app (p : Shifts z u i) (q : Shifts z v j) :
    Shifts z (application z u v) j := by
  obtain ⟨l,p⟩ := p
  obtain ⟨m,q⟩ := q
  refine ⟨max l m + i,fun n h => ?_⟩
  have e := left_distrib z u v (shift z (n - i))
  rw [q _ (by omega),p (n - i + j) (by omega),p _ (by omega),
    show n - i + j + i = n + j by omega,show n - i + i = n by omega] at e
  exact e.symm

#print axioms shift_at
#print axioms shift_inj
#print axioms root_shift
#print axioms compose_app
#print axioms Shifts.unique
#print axioms Shifts.comp
#print axioms Shifts.app

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
