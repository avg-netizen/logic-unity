import LogicUnity.CrossRepo.ConeDownCrossLevelBridge
import LogicUnity.CrossRepo.ConeDownUniformLower

/-!
# Closing every finite Buchholz hull under logarithms and left subtraction

These operations prepare the upper argument for the two algebraic cases
of interpolation. The proofs extend ConeDownGlobalInterpolation to every
pair of indices k < N.
-/

namespace LogicUnity.CrossRepo.ConeDownJointHull
open Ordinal
open O6Gain2 (E ep plus pow)
open ConeBuchholzNCardinal
open ConeDownCrossLevelBridge (constN_E_and_ge fsN_E_and_ge)
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {N i k : ℕ} {a b u v x y : O}
private theorem log_fixed {x : O} (e : E x) : log ω x = x := by
  exact (congrArg (log ω) e.symm).trans (log_opow one_lt_omega0 x)

theorem hull_log {k : ℕ} (hk : k < N) {a z : O} (h : GenHull [baseN N] (fsN N k) a z) :
    GenHull [baseN N] (fsN N k) a (log ω z) := by
  induction h with
  | old h => exact .old ((log_le_self ..).trans_lt h)
  | c h =>
    rw [log_fixed (constN_E_and_ge hk h).1]
    exact .c h
  | exp h _ =>
    rw [log_opow one_lt_omega0]
    exact h
  | app hf hu _ =>
    rw [log_fixed (fsN_E_and_ge hk hf _).1]
    exact .app hf hu
  | @add x y hx hy ix iy =>
    have h₁ : max (log ω x) (log ω y) ≤ log ω (x + y) :=
      max_le (log_mono_right _ le_self_add) (log_mono_right _ le_add_self)
    have h₂ : log ω (x + y) ≤ max (log ω x) (log ω y) := by
      by_cases hz : x + y = 0
      · rw [hz, log_zero_right]; exact zero_le
      apply Order.lt_add_one_iff.mp
      apply (lt_opow_iff_log_lt one_lt_omega0 hz).mp
      exact isPrincipal_add_omega0_opow _
        ((lt_opow_succ_log_self one_lt_omega0 x).trans_le
          (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
        ((lt_opow_succ_log_self one_lt_omega0 y).trans_le
          (opow_le_opow_right omega0_pos (add_le_add (le_max_right ..) le_rfl)))
    rw [le_antisymm h₂ h₁]
    rcases le_total (log ω x) (log ω y) with l | l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]

private theorem hull_sub_atom {k : ℕ} {a x : O} (e : E a) (h : GenHull [baseN N] (fsN N k) a (ω ^ x)) (v : O) :
    GenHull [baseN N] (fsN N k) a (ω ^ x - v) := by
  rcases lt_or_ge v (ω ^ x) with l | l
  · have eq : ω ^ x - v = ω ^ x := by
      apply add_left_cancel (a := v)
      rw [Ordinal.add_sub_cancel_of_le l.le, add_omega0_opow l]
    rwa [eq]
  · rw [Ordinal.sub_eq_zero_iff_le.mpr l]
    exact .old (ep e)

theorem hull_sub {k : ℕ} (hk : k < N) {a z : O} (e : E a) (h : GenHull [baseN N] (fsN N k) a z) (v : O) :
    GenHull [baseN N] (fsN N k) a (z - v) := by
  induction h generalizing v with
  | old h => exact .old ((Ordinal.sub_le_self ..).trans_lt h)
  | @c x h =>
    have hx : ω ^ x = x := (constN_E_and_ge hk h).1
    simpa only [hx] using hull_sub_atom (N := N) (k := k) e (.exp (.c h)) v
  | exp h _ => exact hull_sub_atom e (.exp h) v
  | @app f x hf hu _ =>
    have hx : ω ^ (f x) = f x := (fsN_E_and_ge hk hf x).1
    simpa only [hx] using hull_sub_atom (N := N) (k := k) e (.exp (.app hf hu)) v
  | @add x y hx hy ix iy =>
    rcases le_total v x with l | l
    · have eq : x + y - v = x - v + y := by
        apply add_left_cancel (a := v)
        rw [Ordinal.add_sub_cancel_of_le (l.trans le_self_add), ← add_assoc,
          Ordinal.add_sub_cancel_of_le l]
      rw [eq]
      exact .add (ix v) hy
    · have eq : x + y - v = y - (v - x) := by
        have eq' : x + y - (x + (v - x)) = y - (v - x) := by
          rw [← Ordinal.sub_sub, Ordinal.add_sub_cancel]
        rwa [Ordinal.add_sub_cancel_of_le l] at eq'
      rw [eq]
      exact iy _



end LogicUnity.CrossRepo.ConeDownJointHull

#print axioms LogicUnity.CrossRepo.ConeDownJointHull.hull_log
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.hull_sub

