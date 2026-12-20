import LogicUnity.CrossRepo.JointPinsWellorderWindowCap

/-!
# A hierarchy of cuts preserved along each exact edge

At a tie of the upper endpoints computed with the larger cutoff
all earlier endpoints evolve by the corresponding supremum cut
operation. Their shortest cofinal list lengths are preserved.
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

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

theorem Origin.raise (t : Origin z m p) (l : m ≤ n) : Origin z n p := by
  obtain ⟨s,b,v⟩ := t
  exact ⟨s,b.trans_le ((kappa_strictMono A z).monotone (Nat.succ_le_succ l)),v⟩

theorem cap_antitone (l : m ≤ n) (p : O) : cap z n p ≤ cap z m p :=
  cap_le z ((cap_spec z m p).1.raise z l) (cap_spec z m p).2

theorem cap_cap (l : m ≤ n) (p : O) : cap z m (cap z n p) = cap z m p :=
  (cap_le z (cap_spec z m p).1 (cap_antitone z l p)).antisymm
    (cap_mono z _ (cap_spec z n p).2)

theorem cap_equal (l : m ≤ n) (e : cap z n p = cap z n q) :
    cap z m p = cap z m q :=
  (cap_cap z l p).symm.trans ((congrArg (cap z m) e).trans (cap_cap z l q))

theorem cap_derived (l : m ≤ n) (h : ¬Origin z n p) (u : q ≤ (U) (k+1) p)
    (e : cap z n q = (U) (k+1) (cap z n p)) :
    cap z m q = derived z (k+1) (cap z m p) := by
  have v := (cap_lt z h).trans_le (cap_antitone z l p)
  apply le_antisymm
  · exact cap_le z ((cap_spec z m p).1.derived z k) (u.trans (lt_derived z v).le)
  have c := e.ge.trans (cap_antitone z l q)
  have r := ((A).act_strictMono (D (k+1))).le_iff_le.mp
    (c.trans (le_inverse z _ _))
  have t := cap_le z ((cap_spec z m q).1.inverse z k) ((cap_spec z n p).2.trans r)
  apply derived_le
  intro a b
  exact lt_of_not_ge (fun w => b.not_ge (t.trans (inverse_le z w)))

theorem cap_next (h : ¬Origin z n p) (u : q ≤ (U) (k+1) p)
    (e : cap z n q = (U) (k+1) (cap z n p)) :
    ¬Origin z n q := by
  intro b
  have t := u.trans_lt (((A).act_strictMono (D (k+1)) (cap_lt z h)).trans_eq e.symm)
  exact t.not_ge (cap_le z b le_rfl)

theorem cap_envelope (m : R.Solves TailAct x) (P : ℕ → Prop) (n : ℕ) :
    Envelope z R x P (cap z n ∘ x) :=
  ⟨fun _ _ => (cap_spec z _ _).2,fun _ _ _ t _ => cap_mono z _ (m.1 _ _ t).le,
    fun _ k _ _ t _ => cap_weak z (k:=k) (m.2 _ _ _ t) _⟩

theorem cap_inner (t : Dense z a d) (b : a < L) (h : p < (j) d) :
    cap z n p < (j) d := by
  obtain ⟨q,v,⟨s,l,u⟩,w⟩ := t p h
  exact (cap_le z ⟨s,l.trans_lt b,u⟩ w).trans_lt v


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_equal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_derived
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_inner
