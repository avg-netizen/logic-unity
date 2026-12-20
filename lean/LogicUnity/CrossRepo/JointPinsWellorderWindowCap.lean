import LogicUnity.CrossRepo.JointPinsWellorderWindowContinuity
import LogicUnity.CrossRepo.JointPinsWellorderWindowSup

/-!
# The first strictly boundedly generated upper value

At the first missing point the generated upper endpoint has no
cofinal list as short as the cutoff. In particular exact ties
above a missing point are possible only at larger labels.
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

noncomputable def cap (n : ℕ) (p : O) :=
  wellFounded_lt.min {q | Origin z n q ∧ p ≤ q}
    ⟨(j) p,Origin.constant z n p,(Horizon.index_strict z.val).le_apply⟩

theorem cap_spec (n : ℕ) (p : O) : Origin z n (cap z n p) ∧ p ≤ cap z n p :=
  wellFounded_lt.min_mem {q | Origin z n q ∧ p ≤ q} _

theorem cap_le (h : Origin z n q) (t : p ≤ q) : cap z n p ≤ q :=
  wellFounded_lt.min_le (show q ∈ {v | Origin z n v ∧ p ≤ v} from ⟨h,t⟩)

theorem cap_lt (h : ¬Origin z n p) : p < cap z n p :=
  (cap_spec z n p).2.lt_of_ne (fun e => h (e.symm ▸ (cap_spec z n p).1))

theorem wide_cap (h : ¬Origin z n p) : L < breadth (cap z n p) := by
  by_contra! t
  obtain ⟨b,v,w,m⟩ := (cap_spec z n p).1.cofinal z
    (breadth_le_iff.mp t) (cap_lt z h)
  exact w.not_ge (cap_le z m v)

theorem cap_mono (n : ℕ) (h : p ≤ q) : cap z n p ≤ cap z n q :=
  cap_le z (cap_spec z n q).1 (h.trans (cap_spec z n q).2)

theorem cap_weak (u : q ≤ (U) (k+1) p) (n : ℕ) :
    cap z n q ≤ (U) (k+1) (cap z n p) :=
  cap_le z ((cap_spec z n p).1.shift z k)
    (u.trans (((A).act_strictMono (D (k+1))).monotone (cap_spec z n p).2))

theorem Origin.derived (u : Origin z n p) (k : ℕ) : Origin z n (derived z (k+1) p) := by
  obtain ⟨q,t⟩ := Value.total z p (Windows.derived z k)
  rw [t.derived z]
  exact u.trans z (t.generates z)

theorem cap_continuous (h : ¬Origin z n p) (u : q ≤ (U) (k+1) p)
    (e : cap z n q = (U) (k+1) (cap z n p)) :
    derived z (k+1) (cap z n p) = (U) (k+1) (cap z n p) := by
  apply le_antisymm (derived_le z (fun _ t => (A).act_strictMono _ t))
  exact e.ge.trans (cap_le z ((cap_spec z n p).1.derived z k)
    (u.trans (lt_derived z (cap_lt z h)).le))

theorem cap_label (h : ¬Origin z n p) (u : q ≤ (U) (k+1) p)
    (e : cap z n q = (U) (k+1) (cap z n p)) : n < k := by
  have w := (wide_cap z h).trans (continuous_small z (cap_continuous z h u e))
  exact Nat.lt_of_succ_lt_succ ((kappa_strictMono A z).lt_iff_lt.mp w)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.continuity_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.wide_cap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_continuous
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_label
