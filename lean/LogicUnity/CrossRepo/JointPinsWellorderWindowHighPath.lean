import LogicUnity.CrossRepo.JointPinsWellorderWindowProgress

/-!
# An infinite strict path on arbitrarily high labels is cofinal

Every step consists of high weak moves and one strict edge.
If the path failed to cross the next critical point, these steps
would produce an infinite descending sequence inside the rank.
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

variable {s a' : ℕ} {g : ℕ → ℕ}
local notation "Hard" => Relation.ReflTransGen (High z n R x P)

structure HighPath (n : ℕ) (R : Bounds.Problem) (x : ℕ → O)
    (P : ℕ → Prop) (g : ℕ → ℕ) : Prop where
  solves : R.Solves TailAct x
  gap : ∀ l, Gap z (x (g l)) (ceil (x (g l)))
  steps : ∀ l, Drop z n R x P (g (l+1)) (g l)

theorem HighPath.mono (h : HighPath z n R x P g) :
    Monotone (fun l => ceil (x (g l))) :=
  monotone_nat_of_le_succ fun l => along_upper z ((h.steps l).reach z)

theorem HighPath.rise (h : HighPath z n R x P g) (r : ℕ) :
    ∃ i, κ r < ceil (x (g i)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_contra! b
    obtain ⟨m,u⟩ : ∃ m, ∀ a, a+1 = r → κ a < ceil (x (g m)) := by
      cases r with
      | zero => exact ⟨0,fun _ t => (Nat.succ_ne_zero _ t).elim⟩
      | succ r =>
        obtain ⟨i,t⟩ := ih r (Nat.lt_succ_self _)
        exact ⟨i,fun a e => Nat.succ.inj e ▸ t⟩
    have v (i : ℕ) : x (g (m+i+1)) < x (g (m+i)) :=
      (h.steps _).within z h.solves (h.gap _) (b _) (fun _ e =>
        (u _ e).trans_le ((h.mono z) (Nat.le_add_right _ _)))
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α:=O))).false
      ⟨fun i => x (g (m+i)),v⟩

theorem HighPath.escapes (h : HighPath z n R x P g) (d : O) :
    ∃ i, ∀ l ≥ i, d < ceil (x (g l)) := by
  obtain ⟨r,t⟩ := orbit_cofinal z d
  obtain ⟨i,u⟩ := h.rise z r
  exact ⟨i,fun l e => (t.trans u).trans_le ((h.mono z) e)⟩

theorem high_path (m : R.Solves TailAct x) (v : Marked z n (x i))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) :
    ∃ g, HighPath z n R x (Reach z R x i) g ∧ ∀ l, Marked z n (x (g l)) := by
  obtain ⟨g,b⟩ := infinitely_many_drops z m v u
  have w (l) := along_marked z ((b l).start z) m v
  exact ⟨_,⟨m,fun l => (w l).1,b⟩,w⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HighPath.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HighPath.rise
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HighPath.escapes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_path
