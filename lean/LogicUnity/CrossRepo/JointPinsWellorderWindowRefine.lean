import LogicUnity.CrossRepo.JointPinsWellorderWindowDerivative

/-!
# Every coarser cutoff follows the same cut dynamics

A single exact comparison at a seed cutoff controls all smaller
cutoffs simultaneously. When the source is missing, the action
on the earlier rounded values is exactly the supremum action.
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
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

theorem below_mono (h : FromBelow z a p) (t : a ≤ b) : FromBelow z b p := by
  obtain ⟨q,u,v⟩ := h
  exact ⟨q,u.trans t,v⟩

theorem round_mono (d : O) (h : p ≤ q) : round z d p ≤ round z d q :=
  round_le z (round_spec z d q).1 (h.trans (round_spec z d q).2)

theorem round_antitone (t : a ≤ d) (p : O) : round z d p ≤ round z a p :=
  round_le z (below_mono z (round_spec z a p).1 t) (round_spec z a p).2

theorem round_round (t : a ≤ d) (p : O) :
    round z a (round z d p) = round z a p :=
  (round_le z (round_spec z a p).1 (round_antitone z t p)).antisymm
    (round_mono z a (round_spec z d p).2)

theorem missing_lt (h : ¬ FromBelow z d p) : p < round z d p :=
  (round_spec z d p).2.lt_of_ne (fun e => h (e.symm ▸ (round_spec z d p).1))

theorem coarser_equal (t : a ≤ d) (h : round z d p = round z d q) :
    round z a p = round z a q :=
  (round_round z t p).symm.trans ((congrArg (round z a) h).trans (round_round z t q))

theorem coarser_weak (t : a ≤ d) (h : round z d q = (U) (k+1) (round z d p))
    (u : q ≤ (U) (k+1) p) (w : ¬ FromBelow z d p) :
    round z a q = derived z (k+1) (round z a p) := by
  have l := (missing_lt z w).trans_le (round_antitone z t p)
  apply le_antisymm
  · exact round_le z (derived_generated z (round_spec z a p).1 k)
      (u.trans (lt_derived z l).le)
  have c : (U) (k+1) (round z d p) ≤ round z a q := h.ge.trans (round_antitone z t q)
  have v := ((A).act_strictMono (D (k+1))).le_iff_le.mp
    (c.trans (le_inverse z _ _))
  have r := round_le z (inverse_generated z (round_spec z a q).1 k)
    ((round_spec z d p).2.trans v)
  apply derived_le
  intro y e
  exact lt_of_not_ge (fun m => e.not_ge (r.trans (inverse_le z m)))

theorem derived_strict (k : ℕ) : StrictMono (derived z k) := by
  intro a b t
  exact (derived_le z (fun _ l => (A).act_strictMono _ l)).trans_lt (lt_derived z t)

theorem missing_next (h : round z d q = (U) (k+1) (round z d p))
    (u : q ≤ (U) (k+1) p) (w : ¬ FromBelow z d p) : ¬ FromBelow z d q := by
  intro b
  have v : q < round z d q :=
    u.trans_lt (((A).act_strictMono (D (k+1)) (missing_lt z w)).trans_eq h.symm)
  exact v.not_ge (round_le z b le_rfl)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.round_round
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.coarser_equal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.coarser_weak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.derived_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.missing_next
