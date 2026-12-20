import LogicUnity.CrossRepo.JointPinsWellorderWindowRise

/-!
# Either crossing a critical point or strict descent

If every value along a stretch lies in one critical interval,
none of its exact weak edges can increase the assignment. A
stretch ending with a strict edge must decrease it.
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

theorem High.step (h : High z n R x P i l) : Step z R x i l := by
  obtain ⟨_,k,_,u,w⟩ := h
  exact .inr ⟨k,u,w⟩

theorem reach_of_high (h : Hard i l) : Reach z R x i l := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (t.step z)

theorem Drop.reach (h : Drop z n R x P l i) : Reach z R x i l := by
  obtain ⟨s,b,_,t,w⟩ := h
  exact (reach_of_high z b).tail (.inl ⟨t,w⟩)

theorem Drop.start (h : Drop z n R x P l i) : P i := by
  obtain ⟨s,b,t,r⟩ := h
  clear r
  induction b with
  | refl => exact t
  | tail _ e ih => exact ih e.1

theorem High.within {r : ℕ} (h : High z n R x P i l) (m : R.Solves TailAct x)
    (v : Gap z (x i) (ceil (x i))) (u : ceil (x l) ≤ κ r)
    (t : ∀ a, a+1 = r → κ a < ceil (x i)) : x l ≤ x i := by
  have b := (h.step z).upper z
  obtain ⟨_,k,_,w,e⟩ := h
  have c : r ≤ k := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ r =>
      by_contra! d
      have a := (e.image z).1 _ (t r rfl)
      change (A).act (D k) (κ r) < _ at a
      rw [orbit_shift,if_neg (not_lt_of_ge (Nat.le_of_lt_succ d))] at a
      exact a.not_ge u
  have f : x i < κ (k+1) := v.top.trans_le
    ((Horizon.index_strict z.val).monotone ((b.trans u).trans ((kappa_strictMono A z).monotone c)))
  exact (m.2 k _ _ w).trans_eq ((A).crit_fix _ _ (f.trans_eq (crit_uWord _ _ _).symm))

theorem high_within {r : ℕ} (h : Hard i l) (m : R.Solves TailAct x)
    (v : Gap z (x i) (ceil (x i))) (u : ceil (x l) ≤ κ r)
    (t : ∀ a, a+1 = r → κ a < ceil (x i)) : x l ≤ x i := by
  induction h with
  | refl => exact le_rfl
  | tail b e ih =>
    have a := reach_of_high z b
    exact (e.within z m (along_gap z a m v) u (fun _ h =>
      (t _ h).trans_le (along_upper z a))).trans (ih (((e.step z).upper z).trans u))

theorem Drop.within {r : ℕ} (h : Drop z n R x P l i) (m : R.Solves TailAct x)
    (v : Gap z (x i) (ceil (x i))) (u : ceil (x l) ≤ κ r)
    (t : ∀ a, a+1 = r → κ a < ceil (x i)) : x l < x i := by
  obtain ⟨s,b,_,e,w⟩ := h
  exact (m.1 _ _ e).trans_le (high_within z b m v (w.ge.trans u) t)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Drop.reach
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Drop.start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Drop.within
