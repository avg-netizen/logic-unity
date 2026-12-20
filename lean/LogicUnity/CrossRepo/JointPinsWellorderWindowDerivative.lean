import LogicUnity.CrossRepo.JointPinsWellorderWindowInverse
import LogicUnity.CrossRepo.JointPinsWellorderWindowUniform

/-!
# The action on cuts preserves bounded generation

Taking the supremum cut of a unary action is itself a unary
operation. Sampling it at any point computes the exact
supremum cut of the shifted action at that point.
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

variable {g h m r : Set.Iio o → Set.Iio o}

noncomputable def derived (k : ℕ) (b : O) :=
  wellFounded_lt.min {q | ∀ a < b, (U) k a < q}
    ⟨(U) k b,fun _ t => (A).act_strictMono _ t⟩

theorem derived_le (h : ∀ a < b, (U) k a < q) : derived z k b ≤ q :=
  wellFounded_lt.min_le (show q ∈ {v | ∀ a < b, (U) k a < v} from h)

theorem lt_derived (h : a < b) : (U) k a < derived z k b :=
  (show ∀ a < b, (U) k a < derived z k b from
    wellFounded_lt.min_mem {q | ∀ a < b, (U) k a < q} _) _ h

theorem cofinal_derived (t : q < derived z k b) : ∃ a < b, q ≤ (U) k a := by
  by_contra! v
  exact t.not_ge (derived_le z v)

theorem derived_exact (k : ℕ) (b : O) : ExactCut z b (some k) (derived z k b) :=
  ⟨fun _ h _ v => (show _ ≤ (U) k _ from v).trans_lt (lt_derived z h),fun _ => cofinal_derived z⟩

theorem Value.derived (k : ℕ) (t : Value z p (derived z k) q) :
    Windows.derived z (k+1) p = q := by
  apply le_antisymm
  · apply derived_le
    intro a h
    obtain ⟨_,_,_,u,v⟩ := joint z p a
    exact ((v.comp z (Value.shift z _ k)).lt z (u.comp z t)).mpr
      (((v.lt z u).mp h).mono z (fun _ h => lt_derived z h))
  by_contra! l
  let b := Windows.derived z (k+1) p
  obtain ⟨s,f,g,u,v⟩ := joint z p b
  have h := (v.lt z (u.comp z t)).mp l
  have m (w : O) : ∃ a, g w < Windows.derived z k (f w) → a < f w ∧ g w ≤ (U) k a := by
    by_cases r : g w < Windows.derived z k (f w)
    · obtain ⟨a,e⟩ := cofinal_derived z r
      exact ⟨a,fun _ => e⟩
    exact ⟨p,fun l => (r l).elim⟩
  choose a e using m
  obtain ⟨r,y⟩ := Value.total z s a
  have w := (y.lt z u).mpr (h.mono z (fun _ t => (e _ t).1))
  have c := (v.le z (y.comp z (Value.shift z _ k))).mpr (h.mono z (fun _ t => (e _ t).2))
  exact (lt_derived z (k:=k+1) w).not_ge c

theorem derived_generated (h : FromBelow z d p) (k : ℕ) :
    FromBelow z d (derived z (k+1) p) := by
  obtain ⟨q,t⟩ := Value.total z p (derived z k)
  obtain ⟨s,l,u⟩ := h
  rw [t.derived z]
  exact ⟨s,l,u.trans z (t.generates z)⟩

theorem inverse_generated (h : FromBelow z d p) (k : ℕ) :
    FromBelow z d (back (k+1) p) := by
  obtain ⟨q,t⟩ := Value.total z p (back k)
  obtain ⟨s,l,u⟩ := h
  rw [t.inverse z]
  exact ⟨s,l,u.trans z (t.generates z)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.derived_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.derived
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.derived_generated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.inverse_generated
