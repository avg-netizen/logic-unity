import LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
import LogicUnity.CrossRepo.ConeDownLaneSTower

/-!
# Interpolation between the two hulls of level two

A lower-hull expression below an upper-hull expression has an intermediate value
in both hulls. Taking ordinal logarithms and removing the leading term gives
a proof that needs no comparison of normal forms of collapsing terms.

The application to reflection is local. Each lower-hull demand below
`nextRef u b` can be met by an index in both hulls at most `u`, whenever
`u` belongs to the upper hull at `b`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobal

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

abbrev Hull (k : ℕ) (a z : O) := GenHull [baseN 2] (fsN 2 k) a z

theorem hull_succ {k : ℕ} {a z : O} (e : E a) (h : Hull k a z) : Hull k a (z + 1) :=
  .add h (.old (big e))

private theorem log_fixed {x : O} (e : E x) : log ω x = x := by
  exact (congrArg (log ω) e.symm).trans (log_opow one_lt_omega0 x)

theorem hull_log {k : ℕ} (hk : k < 2) {a z : O} (h : Hull k a z) :
    Hull k a (log ω z) := by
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

private theorem hull_sub_atom {k : ℕ} {a x : O} (e : E a) (h : Hull k a (ω ^ x)) (v : O) :
    Hull k a (ω ^ x - v) := by
  rcases lt_or_ge v (ω ^ x) with l | l
  · have eq : ω ^ x - v = ω ^ x := by
      apply add_left_cancel (a := v)
      rw [Ordinal.add_sub_cancel_of_le l.le, add_omega0_opow l]
    rwa [eq]
  · rw [Ordinal.sub_eq_zero_iff_le.mpr l]
    exact .old (ep e)

theorem hull_sub {k : ℕ} (hk : k < 2) {a z : O} (e : E a) (h : Hull k a z) (v : O) :
    Hull k a (z - v) := by
  induction h generalizing v with
  | old h => exact .old ((Ordinal.sub_le_self ..).trans_lt h)
  | @c x h =>
    have hx : ω ^ x = x := (constN_E_and_ge hk h).1
    simpa only [hx] using hull_sub_atom (k := k) e (.exp (.c h)) v
  | exp h _ => exact hull_sub_atom e (.exp h) v
  | @app f x hf hu _ =>
    have hx : ω ^ (f x) = f x := (fsN_E_and_ge hk hf x).1
    simpa only [hx] using hull_sub_atom (k := k) e (.exp (.app hf hu)) v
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

private theorem omegaN_two_of_fixed {u : O} (hu : u < capN 2) (eu : E u) :
    u ≤ ΩN 2 := by
  by_contra! l
  apply hu.not_ge
  rw [ConeDownLaneSTower.capN_two_eq_nfp]
  apply Ordinal.nfp_le
  intro n
  induction n with
  | zero => exact Order.add_one_le_of_lt l
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (opow_le_opow_right omega0_pos ih).trans_eq eu

/-- Interpolate inside both hulls. The bottom argument need not be a normal-form term. -/
theorem two_hull_interpolate {a b : O} (ea : E a) (eb : E b) (la : a < ΩN 1)
    {u v : O} (hu : Hull 0 a u) (hv : Hull 1 b v) (h : u ≤ v) :
    ∃ y, u ≤ y ∧ y ≤ v ∧ Hull 0 a y ∧ Hull 1 b y := by
  induction u using WellFoundedLT.induction generalizing v with
  | ind u ih =>
    rcases lt_or_ge u b with l | l
    · exact ⟨u, le_rfl, h, hu, .old l⟩
    have hpos : u ≠ 0 := (lt_of_lt_of_le (ep eb) l).ne'
    have hu' : ω ^ log ω u ≤ u := opow_log_le_self _ hpos
    rcases (log_le_self ω u).lt_or_eq with ls | eq
    · obtain ⟨y, ly, ry, ya, yb⟩ := ih _ ls (hull_log (by omega) hu)
        (hull_log (by omega) hv) (log_mono_right _ h)
      have vp : v ≠ 0 := (lt_of_lt_of_le (ep eb) (l.trans h)).ne'
      have yh : ω ^ y ≤ v :=
        (opow_le_opow_right omega0_pos ry).trans (opow_log_le_self _ vp)
      rcases ly.lt_or_eq with ly | eq
      · exact ⟨ω ^ y, (lt_opow_succ_log_self one_lt_omega0 u).le.trans
          (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt ly)), yh, .exp ya, .exp yb⟩
      · subst y
        have smaller : u - ω ^ log ω u < u := (isLeast_sub_lt_omega0_opow_log hpos).1
        have hsub : u - ω ^ log ω u ≤ v - ω ^ log ω u := by
          apply (add_le_add_iff_left (ω ^ log ω u)).mp
          rwa [Ordinal.add_sub_cancel_of_le hu', Ordinal.add_sub_cancel_of_le yh]
        obtain ⟨r, hr, rv, ra, rb⟩ := ih _ smaller
          (hull_sub (by omega) ea hu _) (hull_sub (by omega) eb hv _) hsub
        refine ⟨ω ^ log ω u + r, ?_, ?_, .add (.exp ya) ra, .add (.exp yb) rb⟩
        · exact (Ordinal.add_sub_cancel_of_le hu').symm.le.trans (add_le_add le_rfl hr)
        · exact (add_le_add le_rfl rv).trans_eq (Ordinal.add_sub_cancel_of_le yh)
    · rw [eq] at hu'
      have eu : E u := le_antisymm hu' (right_le_opow _ one_lt_omega0)
      have low := omegaN_two_of_fixed (genHull_lt_capN (by omega : 0 < 2) la hu) eu
      have high : ΩN 2 ≤ v := le_of_not_gt fun lv =>
        (l.trans h).not_gt (oldHull_gen (by omega : 1 < 2) eb lv hv)
      exact ⟨baseN 2, low, high, .c (List.mem_singleton_self _), .c (List.mem_singleton_self _)⟩

/-- Each lower-hull demand can be witnessed by an index in both hulls. -/
theorem nextRef_interpolate {a b u z : O} (ea : E a) (eb : E b)
    (la : a < ΩN 1) (lb : b < ΩN 2) (gb : ΩN 1 ≤ b)
    (hu : Hull 1 b u) (hz : Hull 0 a z) (l : z < nextRef u b) :
    ∃ y, y ≤ u ∧ Hull 0 a y ∧ Hull 1 b y ∧ z < nextRef y b := by
  have base {x : O} (hx : x ≤ b) :
      ∃ y, y ≤ u ∧ Hull 0 a y ∧ Hull 1 b y ∧ x < nextRef y b :=
    ⟨0, zero_le, .old (ep ea), .old (ep eb), hx.trans_lt (nextRef_spec_any 0 lb).1⟩
  induction hz with
  | old h => exact base ((h.trans la).le.trans gb)
  | c h =>
    rw [List.mem_singleton] at h
    subst h
    exact False.elim (l.not_ge (nextRef_spec_any u lb).2.1.le)
  | exp _ ih =>
    obtain ⟨y, hy, ya, yb, ly⟩ := ih ((right_le_opow _ one_lt_omega0).trans_lt l)
    exact ⟨y, hy, ya, yb, pow (nextRef_E_any y lb) ly⟩
  | add _ _ ix iy =>
    obtain ⟨x, hx, xa, xb, lx⟩ := ix (le_self_add.trans_lt l)
    obtain ⟨y, hy, ya, yb, ly⟩ := iy (le_add_self.trans_lt l)
    rcases le_total x y with h | h
    · exact ⟨y, hy, ya, yb, plus (nextRef_E_any y lb)
        (lx.trans_le (nextRef_mono_left_any lb h)) ly⟩
    · exact ⟨x, hx, xa, xb, plus (nextRef_E_any x lb)
        lx (ly.trans_le (nextRef_mono_left_any lb h))⟩
  | @app f v hf hv _ =>
    change f ∈ [psiN 2 1] at hf
    rw [List.mem_singleton] at hf
    subst f
    rcases le_or_gt (psiN 2 1 v) b with h | h
    · exact base h
    have vu : v < u := lt_of_not_ge fun m =>
      l.not_ge (nextRef_le h ((psiN_spec 2 1 v).2.2.down m))
    obtain ⟨y, vy, yu, ya, yb⟩ := two_hull_interpolate ea eb la hv hu vu.le
    rcases yu.lt_or_eq with yu | rfl
    · have hr := (nextRef_spec_any (y + 1) lb)
      obtain ⟨w, gw, lw, rw⟩ := hr.2.2.sub (lt_add_one y) (yb.up hr.1.le)
        (gb.trans_lt hr.1)
      exact ⟨y + 1, Order.add_one_le_of_lt yu, hull_succ ea ya, hull_succ eb yb,
        (genPsi_le gw (rw.down vy)).trans_lt lw⟩
    · exact ⟨_, le_rfl, ya, yb, l⟩

#print axioms two_hull_interpolate
#print axioms nextRef_interpolate

end LogicUnity.CrossRepo.ConeDownGlobal
