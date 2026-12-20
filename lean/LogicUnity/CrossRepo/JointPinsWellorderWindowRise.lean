import LogicUnity.CrossRepo.JointPinsWellorderWindowDrops

/-!
# Every active exact dependency crosses one critical interval

All smaller labels send the same pair of consecutive critical
points to the next pair. Larger labels fix the entire interval.
Inactive moves can only keep the ceiling unchanged.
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

def Band (n : ℕ) (d : O) := κ n < d ∧ d ≤ κ (n+1)

theorem band (b : κ 0 < d) : ∃ n, Band z n d := by
  obtain ⟨n,a⟩ := orbit_cofinal z d
  have h : ∃ k : ℕ, d ≤ κ k := ⟨n,a.le⟩
  obtain ⟨m,s,r⟩ : ∃ m, d ≤ κ m ∧ ∀ k, k < m → ¬ d ≤ κ k :=
    ⟨Nat.find h,Nat.find_spec h,fun _ => Nat.find_min h⟩
  cases m with
  | zero => exact (b.not_ge s).elim
  | succ m => exact ⟨m,lt_of_not_ge (r m (Nat.lt_succ_self _)),s⟩

theorem next_band (t : Band z n d) (w : ExactCut z d (some k) b) (h : k ≤ n) :
    Band z (n+1) b := by
  have u := (w.image z).1 _ t.1
  change (A).act (D k) (κ n) < b at u
  rw [orbit_shift,if_neg (not_lt_of_ge h)] at u
  refine ⟨u,le_of_not_gt ?_⟩
  intro s
  obtain ⟨a,m,c⟩ := (w.image z).2 _ s
  have v := (A).act_strictMono (D k) (m.trans_le t.2)
  rw [orbit_shift,if_neg (not_lt_of_ge (h.trans (Nat.le_succ _)))] at v
  exact v.not_ge c

theorem fixed_band (t : Band z n d) (w : ExactCut z d (some k) b) (h : n < k) : b = d := by
  apply le_antisymm _ (cut_le z w)
  by_contra! r
  obtain ⟨a,m,c⟩ := (w.image z).2 _ r
  have l := m.trans_le (t.2.trans ((kappa_strictMono A z).monotone h))
  have e : (U) k a = a := (A).crit_fix _ _ (l.trans_eq (crit_uWord _ _ _).symm)
  exact m.not_ge (c.trans_eq e)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.next_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.fixed_band
