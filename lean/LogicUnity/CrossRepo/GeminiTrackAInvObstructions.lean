import LogicUnity.CrossRepo.GeminiTrackAInvAndI2
import LogicUnity.CrossRepo.GeminiTrackAExactTransfer
import Lean

/-!
# Track A `Limit.Exact (root H)`: General `Inv` Obstructions and Refutation of the `W 66` Bridge

This module advances Row 20 of `BLOCKED-OPUS56.md` (`Limit.Exact (root H)`) beyond
`GeminiTrackAInvAndI2`, resolving its open Claim 7 (`term H (W 66) ∈ Inv (root H) 0`)
in the negative and establishing general algebraic obstructions to membership in
`Inv (root H) i` for all `i : ℕ`.

## Main Results

1. **Critical-point `sig` obstruction (`not_care_sig_of_mem_inv`)**:
   For any `i : ℕ` and `a : LTerm`, if `term (initial H) (root H) a ∈ Inv (root H) i`, then
   `¬ Care (root H) (sig H a) i`. In particular, `W 32`, `W 64`, `W 96 ∉ Inv (root H) 0`.

2. **General product-with-`Inv` obstruction & period-`2^(k+1)` lift
   (`not_mem_inv_of_eval_eq_app_crit`, `not_mem_inv_of_eval_eq_dyadic_app`)**:
   Whenever `term H w ∈ Inv (root H) i`, `sig H f = k`, `Care (root H) k i`, and
   `action H w p = k` for some `p < k`, EVERY `a : LTerm` matching `f · w` in `A_{k+1}`
   (`evalL (k + 1) a = evalL (k + 1) (.dot f w)`) satisfies `term H a ∉ Inv (root H) i`.
   This works strictly above `A_8` (at `N = min (step i k) (step (i+1) k) + 1`) purely from
   monotonicity, left-distributivity, `action_fix`, and `action_moves`.

3. **Refutation of the `W 66` bridge and all four `3 ↦ 7` numerals in `1..128` for `i = 0`**:
   - `not_mem_inv_0_of_eval7_eq_66` and `W66_not_mem_inv_0`:
     `term H (W 66) ∉ Inv (root H) 0` (directly refuting Claim 7 of `GeminiTrackAInvAndI2`,
     and proving that agreement in every finite table `A_N` for `N ≤ κ₄` does NOT imply
     membership in `Inv (root H) 0`).
   - `not_mem_inv_0_of_eval6_eq_44`, `W44_not_mem_inv_0`, `W108_not_mem_inv_0`.
   - `W60_not_mem_inv_0`, `W92_not_mem_inv_0` (via `Care`-preservation at `m = 2`).
   - Together, all four numerals `W r` (`1 ≤ r ≤ 128`) mapping `3 ↦ 7` are refuted.

4. **Reverse-obstruction for `W 114, W 126, W 128`**:
   If any of `W 114`, `W 126`, `W 128` lies in `Inv (root H) 0`, then `¬ Care (root H) 7 0`
   and `¬ ExactAt (root H) 0 7` (refuting `Limit.Exact (root H)`).

5. **Product obstructions for `i = 1` and `i = 2`**:
   - `i = 1`: every `a` with `evalL 6 a ∈ {35, 44, 47}` satisfies `term H a ∉ Inv (root H) 1`.
   - `i = 2`: every `a` with `evalL 7 a = 79` or `evalL 8 a = 143` satisfies
     `term H a ∉ Inv (root H) 2`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackAInvObstructions

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.GeminiTrackALimitExact2
open LogicUnity.CrossRepo.GeminiTrackAExactTransfer
open LogicUnity.CrossRepo.GeminiTrackAInvAndI2
open Proofs.III25 AppFiniteCriticalAction RealizeTapePointwise

section Helpers

private theorem value_period_add {M a p : ℕ} (ha : 0 < a) (haM : a < M)
    (hp : 0 < p) (hhit : value M a p = M) :
    ∀ k, 0 < k → k + p ≤ M → value M a (k + p) = value M a k := by
  intro k hk hkp
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkp'
    · rw [Nat.one_add, (value_source M).next ha haM hp (by omega), hhit,
          (value_source M).top (by omega) (by omega),
          (value_source M).first ha haM]
    · rw [Nat.succ_add, (value_source M).next ha haM (by omega) (by omega),
          ih hkp' (by omega), ← (value_source M).next ha haM hkp' (by omega)]

private theorem value_period_mul {M a p : ℕ} (ha : 0 < a) (haM : a < M)
    (hp : 0 < p) (hhit : value M a p = M) :
    ∀ q r, 0 < r → r + q * p ≤ M → value M a (r + q * p) = value M a r := by
  intro q
  induction q with
  | zero => intro r _ _; simp
  | succ q ih =>
    intro r hr hle
    have hstep : r + (q + 1) * p = (r + q * p) + p := by ring
    rw [hstep, value_period_add ha haM hp hhit (r + q * p) (by omega) (by omega),
        ih r hr (by omega)]

private theorem positiveResidue_decomp {p x : ℕ} (hp : 0 < p) (hx : 0 < x) :
    ∃ q, x = PositiveResidue p x + q * p ∧ 0 < PositiveResidue p x ∧ PositiveResidue p x ≤ p := by
  unfold PositiveResidue
  refine ⟨(x - 1) / p, ?_, Nat.succ_pos _, ?_⟩
  · have hdiv := Nat.div_add_mod (x - 1) p
    have hmul : p * ((x - 1) / p) = (x - 1) / p * p := Nat.mul_comm _ _
    omega
  · exact Nat.succ_le_of_lt (Nat.mod_lt (x - 1) hp)

private theorem evalL_proj_le {m n : ℕ} (h : m ≤ n) (a : LTerm) :
    PositiveResidue (2 ^ m) (evalL n a) = evalL m a := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    have hr := evalL_range 0 a
    exact positiveResidue_identity hr.1 hr.2
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn
      have hr := evalL_range (n + 1) a
      exact positiveResidue_identity hr.1 hr.2
    · have hmle : m ≤ n := by omega
      rw [← ih hmle, ← evalL_proj n a]
      have hr := evalL_range (n + 1) a
      have hdvd : 2 ^ m ∣ 2 ^ n := pow_dvd_pow 2 hmle
      have hposm : 0 < 2 ^ m := Nat.two_pow_pos m
      have hposn : 0 < 2 ^ n := Nat.two_pow_pos n
      obtain ⟨k, hk⟩ := hdvd
      unfold PositiveResidue
      have hsub : (evalL (n + 1) a - 1) % 2 ^ n % 2 ^ m = (evalL (n + 1) a - 1) % 2 ^ m := by
        rw [hk, Nat.mod_mul_right_mod]
      simp [hsub]

private theorem eval_dot_dyadic' (N : ℕ) (a : LTerm) (k : ℕ) (hk : k ≤ N) :
    evalL N (.dot a (dyadic k)) = value (2 ^ N) (evalL N a) (2 ^ k) := by
  change value (2 ^ N) (evalL N a) (evalL N (dyadic k)) = _
  rw [dyadic_eval,
      positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]

private theorem sig_dyadic (H : Leveled) (k : ℕ) : sig H (dyadic k) = k := by
  have hle : k ≤ sig H (dyadic k) := by
    apply (sig_zero H (dyadic k) k).mp
    rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
  have hlt : ¬ (k + 1 ≤ sig H (dyadic k)) := by
    intro h
    have heq := (sig_zero H (dyadic k) (k + 1)).mpr h
    rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k)
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))] at heq
    have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    omega
  omega

private theorem initial_term_act' (H : Leveled) (a : LTerm) (m : ℕ) :
    (initial H).act (term (initial H) (root H) a) m = action H a m := by
  have h1 : term (initial H) (root H) a =
      RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
    rw [← eval_pure (C := ops H) (j := root H) a]
    exact gen_term H a
  rw [h1]
  rfl

private theorem uWord_app_term (H : Leveled) (i : ℕ) (a : LTerm) :
    (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) a) =
      term (initial H) (root H) (.dot (uL i) a) := by
  rw [← u_eval (initial H) (root H) i]
  rfl

private theorem actN_eq_min' (H : Leveled) (N : ℕ) (a : LTerm) (m : ℕ) :
    actN N a m = min N (action H a m) := by
  change sigN N (.dot a (dyadic m)) = min N (sig H (.dot a (dyadic m)))
  exact sigN_agrees H N (.dot a (dyadic m))

private theorem evalN_dot_eq_of_eval_eq (H : Leveled) {N k : ℕ} {u a b : LTerm}
    (hkN : k ≤ N) (hact : N ≤ action H u k) (hev : evalL k a = evalL k b) :
    evalL N (.dot u a) = evalL N (.dot u b) := by
  have hu := evalL_range N u
  rcases lt_or_eq_of_le hu.2 with hult | hueq
  · have hhit : value (2 ^ N) (evalL N u) (2 ^ k) = 2 ^ N := by
      have hdvd : 2 ^ N ∣ evalL N (.dot u (dyadic k)) :=
        (eval_dvd _ le_rfl).mpr ((sig_zero H _ N).mpr hact)
      rw [eval_dot_dyadic' N u k hkN] at hdvd
      have hvr := value_range hu.1 hu.2 (Nat.two_pow_pos k)
        (Nat.pow_le_pow_right (by decide) hkN)
      exact le_antisymm hvr.2.1 (Nat.le_of_dvd hvr.1 hdvd)
    have hreduce : ∀ x : LTerm, evalL N (.dot u x) = value (2 ^ N) (evalL N u) (evalL k x) := by
      intro x
      have hx := evalL_range N x
      obtain ⟨q, hq, hrpos, _⟩ := positiveResidue_decomp (Nat.two_pow_pos k) hx.1
      have hproj : PositiveResidue (2 ^ k) (evalL N x) = evalL k x := evalL_proj_le hkN x
      rw [hproj] at hq hrpos
      change value (2 ^ N) (evalL N u) (evalL N x) = _
      rw [hq]
      exact value_period_mul hu.1 hult (Nat.two_pow_pos k) hhit q _ hrpos (by omega)
    rw [hreduce a, hreduce b, hev]
  · have hsig : N ≤ sig H u := (sig_zero H u N).mp hueq
    rcases lt_or_eq_of_le hkN with hklt | rfl
    · have hfix : action H u k = k := action_fix H u (lt_of_lt_of_le hklt hsig)
      omega
    · change value (2 ^ k) (evalL k u) (evalL k a) = value (2 ^ k) (evalL k u) (evalL k b)
      rw [hueq, (value_source (2 ^ k)).top (evalL_range k a).1 (evalL_range k a).2,
          (value_source (2 ^ k)).top (evalL_range k b).1 (evalL_range k b).2, hev]

end Helpers

section GeneralObstructions

variable (H : Leveled)

private theorem sig_eq_of_action_eq {a b : LTerm} (hact : ∀ m, action H a m = action H b m) :
    sig H a = sig H b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := action_moves H a
    have hf := action_fix H b hlt
    have he := hact (sig H a)
    omega
  · have hm := action_moves H b
    have hf := action_fix H a hgt
    have he := hact (sig H b)
    omega

/-- **Critical-point `sig` obstruction for `Inv (root H) i`**:
if `term H a ∈ Inv (root H) i`, then `step i (sig H a) = step (i + 1) (sig H a)`,
so `¬ Care (root H) (sig H a) i`. -/
theorem not_care_sig_of_mem_inv {i : ℕ} {a : LTerm}
    (hinv : term (initial H) (root H) a ∈ Inv (D := initial H) (root H) i) :
    ¬ Care (D := initial H) (root H) (sig H a) i := by
  intro hcare
  apply hcare
  have hact_eq : ∀ m, action H (.dot (uL i) a) m = action H (.dot (uL (i + 1)) a) m := by
    intro m
    rw [← initial_term_act' H, ← initial_term_act' H,
        ← uWord_app_term H i a, ← uWord_app_term H (i + 1) a, hinv]
  have hsig_eq : sig H (.dot (uL i) a) = sig H (.dot (uL (i + 1)) a) :=
    sig_eq_of_action_eq H hact_eq
  rw [sig_app H (uL i) a, sig_app H (uL (i + 1)) a] at hsig_eq
  change (initial H).act (uWord (initial H) (root H) i) (sig H a) =
    (initial H).act (uWord (initial H) (root H) (i + 1)) (sig H a)
  rw [← u_eval (initial H) (root H) i, ← u_eval (initial H) (root H) (i + 1),
      initial_term_act' H, initial_term_act' H]
  exact hsig_eq

private theorem actN_eq_of_evalN_eq {N : ℕ} {x y : LTerm} (h : evalL N x = evalL N y) (m : ℕ) :
    actN N x m = actN N y m := by
  apply sigN_eq_of_zeros
  intro n hn
  have hn' : evalL n x = evalL n y := by
    rw [← evalL_proj_le hn x, ← evalL_proj_le hn y, h]
  change value (2 ^ n) (evalL n x) (evalL n (dyadic m)) = 2 ^ n ↔
    value (2 ^ n) (evalL n y) (evalL n (dyadic m)) = 2 ^ n
  rw [hn']

private theorem action_dot_step_eq (i : ℕ) (a : LTerm) (m : ℕ) :
    action H (.dot (uL i) a) (step (D := initial H) (root H) i m) =
      step (D := initial H) (root H) i (action H a m) := by
  rw [← initial_term_act' H, ← uWord_app_term H i a]
  change (initial H).act ((initial H).app (uWord (initial H) (root H) i)
    (term (initial H) (root H) a)) ((initial H).act (uWord (initial H) (root H) i) m) = _
  rw [(initial H).act_app, initial_term_act' H]
  rfl

private theorem action_uL_eq_step (i m : ℕ) :
    action H (uL i) m = step (D := initial H) (root H) i m := by
  change action H (uL i) m = (initial H).act (uWord (initial H) (root H) i) m
  rw [← u_eval (initial H) (root H) i, initial_term_act' H]

/-- **General Product-with-`Inv` Obstruction & Period-`2^(k+1)` Lift**:
Suppose `w` lies in `Inv (root H) i`, `f` has critical point `k` with `Care (root H) k i`,
and `w` maps some `p < k` to `k`. Then EVERY `a : LTerm` agreeing with `f · w` in `A_{k+1}`
satisfies `term H a ∉ Inv (root H) i`. -/
theorem not_mem_inv_of_eval_eq_app_crit {i k p : ℕ} {f w a : LTerm}
    (hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) i)
    (hsig : sig H f = k)
    (hcare : Care (D := initial H) (root H) k i)
    (hpk : p < k)
    (hwp : action H w p = k)
    (hev : evalL (k + 1) a = evalL (k + 1) (.dot f w)) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  set s0 := step (D := initial H) (root H) i k
  set s1 := step (D := initial H) (root H) (i + 1) k
  set M := min s0 s1
  set N := M + 1
  have hs0_ge_k : k ≤ s0 := ((initial H).act_strictMono (uWord (initial H) (root H) i)).id_le k
  have hs1_ge_k : k ≤ s1 := ((initial H).act_strictMono (uWord (initial H) (root H) (i + 1))).id_le k
  have hMk : k ≤ M := le_min hs0_ge_k hs1_ge_k
  have hk1N : k + 1 ≤ N := by omega
  have hu0_ge_N : N ≤ action H (uL i) (k + 1) := by
    rw [action_uL_eq_step H i (k + 1)]
    have hlt : s0 < step (D := initial H) (root H) i (k + 1) :=
      (initial H).act_strictMono (uWord (initial H) (root H) i) (Nat.lt_succ_self k)
    omega
  have hu1_ge_N : N ≤ action H (uL (i + 1)) (k + 1) := by
    rw [action_uL_eq_step H (i + 1) (k + 1)]
    have hlt : s1 < step (D := initial H) (root H) (i + 1) (k + 1) :=
      (initial H).act_strictMono (uWord (initial H) (root H) (i + 1)) (Nat.lt_succ_self k)
    omega
  have hev0 : evalL N (.dot (uL i) a) = evalL N (.dot (uL i) (.dot f w)) :=
    evalN_dot_eq_of_eval_eq H hk1N hu0_ge_N hev
  have hev1 : evalL N (.dot (uL (i + 1)) a) = evalL N (.dot (uL (i + 1)) (.dot f w)) :=
    evalN_dot_eq_of_eval_eq H hk1N hu1_ge_N hev
  have hact_fw_eq : ∀ m, actN N (.dot (uL i) (.dot f w)) m =
      actN N (.dot (uL (i + 1)) (.dot f w)) m := by
    intro m
    rw [← actN_eq_of_evalN_eq hev0 m, ← actN_eq_of_evalN_eq hev1 m,
        actN_eq_min' H, actN_eq_min' H, ← initial_term_act' H, ← initial_term_act' H,
        ← uWord_app_term H i a, ← uWord_app_term H (i + 1) a, hinv]
  have hfw_p : k + 1 ≤ action H (.dot f w) p := by
    have hfix_p : action H f p = p := action_fix H f (by omega)
    have h1 : action H (.dot f w) p = action H f k := by
      rw [← initial_term_act' H]
      change (initial H).act ((initial H).app (term (initial H) (root H) f)
        (term (initial H) (root H) w)) p = _
      have hfp : (initial H).act (term (initial H) (root H) f) p = p := by
        rw [initial_term_act' H]; exact hfix_p
      conv_lhs => rw [← hfp]
      rw [(initial H).act_app, initial_term_act' H, initial_term_act' H, hwp]
    rw [h1]
    have hmv := action_moves H f
    rw [hsig] at hmv
    omega
  have hstep_app_eq : ∀ (j r : ℕ), step (D := initial H) (root H) j k < step (D := initial H) (root H) r k →
      (term (initial H) (root H) w ∈ Inv (D := initial H) (root H) i) →
      (j = i ∧ r = i + 1 ∨ j = i + 1 ∧ r = i) →
      action H (.dot (uL r) (.dot f w)) (step (D := initial H) (root H) j p) =
        step (D := initial H) (root H) j k := by
    intro j r hlt _ hjr
    set m := step (D := initial H) (root H) j p
    have hm_lt_sj : m < step (D := initial H) (root H) j k :=
      (initial H).act_strictMono (uWord (initial H) (root H) j) hpk
    have hsig_fr : sig H (.dot (uL r) f) = step (D := initial H) (root H) r k := by
      rw [sig_app H (uL r) f, hsig, action_uL_eq_step H r k]
    have hfix_m : action H (.dot (uL r) f) m = m :=
      action_fix H (.dot (uL r) f) (by rw [hsig_fr]; omega)
    have hfix_sj : action H (.dot (uL r) f) (step (D := initial H) (root H) j k) =
        step (D := initial H) (root H) j k :=
      action_fix H (.dot (uL r) f) (by rw [hsig_fr]; exact hlt)
    have hw_eq : (initial H).app (uWord (initial H) (root H) r) (term (initial H) (root H) w) =
        (initial H).app (uWord (initial H) (root H) j) (term (initial H) (root H) w) := by
      rcases hjr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw.symm
      · exact hw
    rw [← initial_term_act' H, ← uWord_app_term H r (.dot f w)]
    change (initial H).act ((initial H).app (uWord (initial H) (root H) r)
      ((initial H).app (term (initial H) (root H) f) (term (initial H) (root H) w))) m = _
    rw [(initial H).ld, hw_eq]
    have hfm : (initial H).act ((initial H).app (uWord (initial H) (root H) r)
        (term (initial H) (root H) f)) m = m := by
      rw [uWord_app_term H r f, initial_term_act' H]; exact hfix_m
    conv_lhs => rw [← hfm]
    rw [(initial H).act_app]
    have hwm : (initial H).act ((initial H).app (uWord (initial H) (root H) j)
        (term (initial H) (root H) w)) m = step (D := initial H) (root H) j k := by
      change (initial H).act ((initial H).app (uWord (initial H) (root H) j)
        (term (initial H) (root H) w)) ((initial H).act (uWord (initial H) (root H) j) p) = _
      rw [(initial H).act_app, initial_term_act' H, hwp]
      rfl
    rw [hwm, uWord_app_term H r f, initial_term_act' H]
    exact hfix_sj
  rcases lt_or_gt_of_ne hcare with hlt | hgt
  · -- Case 1: s0 < s1, so M = s0
    have hMs0 : M = s0 := min_eq_left (le_of_lt hlt)
    have hLHS : N ≤ action H (.dot (uL i) (.dot f w)) (step (D := initial H) (root H) i p) := by
      rw [action_dot_step_eq H i (.dot f w) p]
      have hmono := ((initial H).act_strictMono (uWord (initial H) (root H) i)).monotone hfw_p
      have hlt' : s0 < step (D := initial H) (root H) i (k + 1) :=
        (initial H).act_strictMono (uWord (initial H) (root H) i) (Nat.lt_succ_self k)
      change step (D := initial H) (root H) i (k + 1) ≤
        step (D := initial H) (root H) i (action H (.dot f w) p) at hmono
      omega
    have hRHS : action H (.dot (uL (i + 1)) (.dot f w)) (step (D := initial H) (root H) i p) = s0 :=
      hstep_app_eq i (i + 1) hlt hw (Or.inl ⟨rfl, rfl⟩)
    have heq := hact_fw_eq (step (D := initial H) (root H) i p)
    rw [actN_eq_min' H, actN_eq_min' H, hRHS] at heq
    omega
  · -- Case 2: s1 < s0, so M = s1
    have hMs1 : M = s1 := min_eq_right (le_of_lt hgt)
    have hRHS : N ≤ action H (.dot (uL (i + 1)) (.dot f w))
        (step (D := initial H) (root H) (i + 1) p) := by
      rw [action_dot_step_eq H (i + 1) (.dot f w) p]
      have hmono := ((initial H).act_strictMono (uWord (initial H) (root H) (i + 1))).monotone hfw_p
      have hlt' : s1 < step (D := initial H) (root H) (i + 1) (k + 1) :=
        (initial H).act_strictMono (uWord (initial H) (root H) (i + 1)) (Nat.lt_succ_self k)
      change step (D := initial H) (root H) (i + 1) (k + 1) ≤
        step (D := initial H) (root H) (i + 1) (action H (.dot f w) p) at hmono
      omega
    have hLHS : action H (.dot (uL i) (.dot f w)) (step (D := initial H) (root H) (i + 1) p) = s1 :=
      hstep_app_eq (i + 1) i hgt hw (Or.inr ⟨rfl, rfl⟩)
    have heq := hact_fw_eq (step (D := initial H) (root H) (i + 1) p)
    rw [actN_eq_min' H, actN_eq_min' H, hLHS] at heq
    omega

/-- Specialization of `not_mem_inv_of_eval_eq_app_crit` to `f = dyadic k`. -/
theorem not_mem_inv_of_eval_eq_dyadic_app {i k p : ℕ} {w a : LTerm}
    (hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) i)
    (hcare : Care (D := initial H) (root H) k i)
    (hpk : p < k)
    (hwp : action H w p = k)
    (hev : evalL (k + 1) a = evalL (k + 1) (.dot (dyadic k) w)) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i :=
  not_mem_inv_of_eval_eq_app_crit H hw (sig_dyadic H k) hcare hpk hwp hev

end GeneralObstructions

section ConcreteTable

open Lean Elab Command in
set_option maxHeartbeats 2000000 in
run_cmd do
  let size := 256
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size - i
    let mut y := x + 1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d + 1 => do
      let mid := lo + 2 ^ d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 8
  elabCommand (← `(private def $(mkIdent `cand256) ($arg : ℕ) : Option (Array ℕ) := $expr))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem verified256 : fPrefixesCheck 256 cand256 = true := by decide +kernel

private theorem cell256 {a b v : ℕ} (ha : 0 < a) (hA : a < 256) (hb : 0 < b)
    (hB : b ≤ 256) (r : fReadTable 256 cand256 a b = some v) :
    value 256 a b = v := by
  apply fReadTable_sound_given_rows (value_source 256) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 256) verified256 ha hA e

private theorem sig_eq_of_eval_table (H : Leveled) (N : ℕ) (a : LTerm) (k v : ℕ)
    (hk : k < N) (hev : evalL N a = v) (hdvd : 2 ^ k ∣ v) (hndvd : ¬ 2 ^ (k + 1) ∣ v) :
    sig H a = k := by
  have hle : k ≤ sig H a :=
    (sig_zero H a k).mp ((eval_dvd a (Nat.le_of_lt hk)).mp (hev ▸ hdvd))
  have hlt : ¬ (k + 1 ≤ sig H a) := fun h =>
    hndvd (hev ▸ (eval_dvd a hk).mpr ((sig_zero H a (k + 1)).mpr h))
  omega

private theorem eval8_uL1 : evalL 8 (uL 1) = 2 := by
  change value 256 1 1 = 2
  exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem eval8_uL2 : evalL 8 (uL 2) = 12 := by
  change value 256 1 (value 256 1 1) = 12
  rw [cell256 (a := 1) (b := 1) (v := 2) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem eval8_dyadic (k : ℕ) (hk : k ≤ 8) : evalL 8 (dyadic k) = 2 ^ k := by
  rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k)
        (Nat.pow_le_pow_right (by decide) hk)]

private theorem eval_proj_from_8 {m : ℕ} (hm : m ≤ 8) {a : LTerm} {v : ℕ}
    (h8 : evalL 8 a = v) : evalL m a = PositiveResidue (2 ^ m) v := by
  rw [← h8, evalL_proj_le hm a]

variable (H : Leveled)

/-! ### `i = 0` Refutations: `W 66`, `W 44`, `W 108`, `W 60`, `W 92`, `W 32`, `W 64`, `W 96` -/

set_option maxRecDepth 20000 in
/-- Every `LTerm` `a` with `evalL 7 a = 66` lies OUTSIDE `Inv (root H) 0`.
Proved by applying `not_mem_inv_of_eval_eq_dyadic_app` with `k = 6`, `w = uL 1`, `p = 3`. -/
theorem not_mem_inv_0_of_eval7_eq_66 {a : LTerm} (ha : evalL 7 a = 66) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 := by
  have hw : term (initial H) (root H) (uL 1) ∈ Inv (D := initial H) (root H) 0 := by
    rw [u_eval (initial H) (root H) 1]
    exact uWord_mem_inv (root H) (by decide)
  have hwp : action H (uL 1) 3 = 6 := by
    rw [← initial_term_act' H, u_eval (initial H) (root H) 1]
    exact step_root_1_3 H
  have hev8 : evalL 8 (.dot (dyadic 6) (uL 1)) = 66 := by
    change value 256 (evalL 8 (dyadic 6)) (evalL 8 (uL 1)) = 66
    rw [eval8_dyadic 6 (by decide), eval8_uL1]
    exact cell256 (a := 64) (b := 2) (v := 66) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev7 : evalL 7 a = evalL 7 (.dot (dyadic 6) (uL 1)) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_6_0 H) (by decide) hwp hev7

/-- **Refutation of Claim 7 (`W 66` bridge) of `GeminiTrackAInvAndI2`**:
even though `W 66` satisfies `evalL N (u_0 · W 66) = evalL N (u_1 · W 66)` for every `N ≤ κ₄`,
its denotation in `initial H` is NOT in `Inv (root H) 0`. -/
theorem W66_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 66) ∉ Inv (D := initial H) (root H) 0 := by
  apply not_mem_inv_0_of_eval7_eq_66 H
  exact numeral_at (by decide) (by decide)

/-- Every `LTerm` `a` with `evalL 6 a = 44` lies OUTSIDE `Inv (root H) 0`.
Proved with `k = 5`, `w = uL 2`, `p = 3`. -/
theorem not_mem_inv_0_of_eval6_eq_44 {a : LTerm} (ha : evalL 6 a = 44) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 := by
  have hw : term (initial H) (root H) (uL 2) ∈ Inv (D := initial H) (root H) 0 := by
    rw [u_eval (initial H) (root H) 2]
    exact uWord_mem_inv (root H) (by decide)
  have hwp : action H (uL 2) 3 = 5 := by
    rw [← initial_term_act' H, u_eval (initial H) (root H) 2]
    exact step_root_2_3 H
  have hev8 : evalL 8 (.dot (dyadic 5) (uL 2)) = 44 := by
    change value 256 (evalL 8 (dyadic 5)) (evalL 8 (uL 2)) = 44
    rw [eval8_dyadic 5 (by decide), eval8_uL2]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev6 : evalL 6 a = evalL 6 (.dot (dyadic 5) (uL 2)) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_5_0 H) (by decide) hwp hev6

theorem W44_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 44) ∉ Inv (D := initial H) (root H) 0 := by
  apply not_mem_inv_0_of_eval6_eq_44 H
  exact numeral_at (by decide) (by decide)

theorem W108_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 108) ∉ Inv (D := initial H) (root H) 0 := by
  apply not_mem_inv_0_of_eval6_eq_44 H
  rw [eval_proj_from_8 (by decide) (numeral_at (N := 8) (by decide) (by decide))]
  decide

private theorem uWord_app_self :
    ∀ i : ℕ, (initial H).app (uWord (initial H) (root H) i) (uWord (initial H) (root H) i) =
      uWord (initial H) (root H) (i + 1)
  | 0 => rfl
  | i + 1 => by
    change (initial H).app ((initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) i))
      ((initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) i)) =
      (initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) (i + 1))
    rw [← (initial H).ld, uWord_app_self i]

private theorem not_care_step (i m : ℕ) :
    ¬ Care (D := initial H) (root H) (step (D := initial H) (root H) i m) i := by
  intro h
  apply h
  change (initial H).act (uWord (initial H) (root H) i) ((initial H).act (uWord (initial H) (root H) i) m) =
    (initial H).act (uWord (initial H) (root H) (i + 1)) ((initial H).act (uWord (initial H) (root H) i) m)
  rw [← uWord_app_self H i, (initial H).act_app]

private theorem not_care_root_1_0 : ¬ Care (D := initial H) (root H) 1 0 := by
  rw [← step_root_0_0 H]
  exact not_care_step H 0 0

private theorem not_care_root_2_0 : ¬ Care (D := initial H) (root H) 2 0 := by
  rw [← step_root_0_1 H]
  exact not_care_step H 0 1

theorem W60_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 60) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hact : action H (RoadStem256.W 60) 2 = 6 :=
    sig_eq_of_eval_table H 8 (.dot (RoadStem256.W 60) (dyadic 2)) 6 64 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 2 (by decide), numeral_at (by decide) (by decide)]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hc := (care_of_mem_inv (root H) hinv 2).mp
  rw [initial_term_act' H, hact] at hc
  exact not_care_root_2_0 H (hc (care_root_6_0 H))

theorem W92_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 92) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hact : action H (RoadStem256.W 92) 2 = 5 :=
    sig_eq_of_eval_table H 8 (.dot (RoadStem256.W 92) (dyadic 2)) 5 96 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 2 (by decide), numeral_at (by decide) (by decide)]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hc := (care_of_mem_inv (root H) hinv 2).mp
  rw [initial_term_act' H, hact] at hc
  exact not_care_root_2_0 H (hc (care_root_5_0 H))

theorem W32_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 32) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hs : sig H (RoadStem256.W 32) = 5 :=
    sig_eq_of_eval_table H 8 (RoadStem256.W 32) 5 32 (by decide)
      (numeral_at (by decide) (by decide)) (by decide) (by decide)
  exact not_care_sig_of_mem_inv H hinv (hs ▸ care_root_5_0 H)

theorem W64_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 64) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hs : sig H (RoadStem256.W 64) = 6 :=
    sig_eq_of_eval_table H 8 (RoadStem256.W 64) 6 64 (by decide)
      (numeral_at (by decide) (by decide)) (by decide) (by decide)
  exact not_care_sig_of_mem_inv H hinv (hs ▸ care_root_6_0 H)

theorem W96_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 96) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hs : sig H (RoadStem256.W 96) = 5 :=
    sig_eq_of_eval_table H 8 (RoadStem256.W 96) 5 96 (by decide)
      (numeral_at (by decide) (by decide)) (by decide) (by decide)
  exact not_care_sig_of_mem_inv H hinv (hs ▸ care_root_5_0 H)

/-! ### Reverse-Obstructions for `W 114, W 126, W 128` -/

private theorem not_mem_range_step_0_7 :
    7 ∉ Set.range (step (D := initial H) (root H) 0) := by
  intro ⟨m, hm⟩
  have hm3 : m < 3 := by
    by_contra hge
    have hmono := ((initial H).act_strictMono (uWord (initial H) (root H) 0)).monotone (show 3 ≤ m by omega)
    change step (D := initial H) (root H) 0 3 ≤ step (D := initial H) (root H) 0 m at hmono
    rw [step_root_0_3 H, hm] at hmono
    omega
  interval_cases m
  · rw [step_root_0_0 H] at hm; omega
  · rw [step_root_0_1 H] at hm; omega
  · rw [step_root_0_2 H] at hm; omega

theorem not_care_7_0_of_W114_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 114) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Care (D := initial H) (root H) 7 0 := by
  have hact : action H (RoadStem256.W 114) 2 = 7 :=
    sig_eq_of_eval_table H 8 (.dot (RoadStem256.W 114) (dyadic 2)) 7 128 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 2 (by decide), numeral_at (by decide) (by decide)]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  intro h7
  have hc := (care_of_mem_inv (root H) hinv 2).mp
  rw [initial_term_act' H, hact] at hc
  exact not_care_root_2_0 H (hc h7)

theorem not_exactAt_0_7_of_W114_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 114) ∈ Inv (D := initial H) (root H) 0) :
    ¬ ExactAt (D := initial H) (root H) 0 7 :=
  fun hex => not_mem_range_step_0_7 H (hex (not_care_7_0_of_W114_mem_inv H hinv))

theorem not_care_7_0_of_W126_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Care (D := initial H) (root H) 7 0 := by
  have hact : action H (RoadStem256.W 126) 1 = 7 :=
    sig_eq_of_eval_table H 8 (.dot (RoadStem256.W 126) (dyadic 1)) 7 128 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 1 (by decide), numeral_at (by decide) (by decide)]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  intro h7
  have hc := (care_of_mem_inv (root H) hinv 1).mp
  rw [initial_term_act' H, hact] at hc
  exact not_care_root_1_0 H (hc h7)

theorem not_exactAt_0_7_of_W126_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :
    ¬ ExactAt (D := initial H) (root H) 0 7 :=
  fun hex => not_mem_range_step_0_7 H (hex (not_care_7_0_of_W126_mem_inv H hinv))

theorem not_care_7_0_of_W128_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 128) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Care (D := initial H) (root H) 7 0 := by
  have hs : sig H (RoadStem256.W 128) = 7 :=
    sig_eq_of_eval_table H 8 (RoadStem256.W 128) 7 128 (by decide)
      (numeral_at (by decide) (by decide)) (by decide) (by decide)
  rw [← hs]
  exact not_care_sig_of_mem_inv H hinv

theorem not_exactAt_0_7_of_W128_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 128) ∈ Inv (D := initial H) (root H) 0) :
    ¬ ExactAt (D := initial H) (root H) 0 7 :=
  fun hex => not_mem_range_step_0_7 H (hex (not_care_7_0_of_W128_mem_inv H hinv))

/-! ### `i = 1` and `i = 2` Product Obstructions -/

private theorem care_root_5_1 : Care (D := initial H) (root H) 5 1 := by
  have hw : uWord (initial H) (root H) 2 ∈ Inv (D := initial H) (root H) 1 :=
    uWord_mem_inv (root H) (by decide)
  have hc := (care_of_mem_inv (root H) hw 3).mpr (care_root_3_1 H)
  change Care (D := initial H) (root H) (step (D := initial H) (root H) 2 3) 1 at hc
  rw [step_root_2_3 H] at hc
  exact hc

private theorem care_root_2_2 : Care (D := initial H) (root H) 2 2 := by
  unfold Care
  have h2 : step (D := initial H) (root H) 2 2 = 4 := by
    have hb := base (D := initial H) (root H) 2 2
    rw [skipAt, if_neg (by decide), kappa_root_2 H, kappa_root_3 H] at hb
    exact hb
  have h3 : step (D := initial H) (root H) 3 2 = 2 := by
    have hb := base (D := initial H) (root H) 3 2
    rw [skipAt, if_pos (by decide), kappa_root_2 H] at hb
    exact hb
  rw [h2, h3]
  decide

private theorem care_root_6_2 : Care (D := initial H) (root H) 6 2 := by
  set w : LTerm := .dot (uL 2) (RoadStem256.W 3)
  have hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) 2 := by
    rw [← uWord_app_term H 2 (RoadStem256.W 3)]
    exact uWord_app_mem_inv (root H) 2 _
  have hev8 : evalL 8 w = 15 := by
    change value 256 (evalL 8 (uL 2)) (evalL 8 (RoadStem256.W 3)) = 15
    rw [eval8_uL2, numeral_at (by decide) (by decide)]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hact : action H w 2 = 6 :=
    sig_eq_of_eval_table H 8 (.dot w (dyadic 2)) 6 64 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 2 (by decide), hev8]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hc := (care_of_mem_inv (root H) hw 2).mpr (care_root_2_2 H)
  rw [initial_term_act' H, hact] at hc
  exact hc

/-- Every `LTerm` `a` with `evalL 6 a = 35` lies OUTSIDE `Inv (root H) 1`. -/
theorem not_mem_inv_1_of_eval6_eq_35 {a : LTerm} (ha : evalL 6 a = 35) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 := by
  set w : LTerm := .dot (uL 1) .gen
  have hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) 1 := by
    rw [← uWord_app_term H 1 .gen]
    exact uWord_app_mem_inv (root H) 1 _
  have hev8_w : evalL 8 w = 3 := by
    change value 256 (evalL 8 (uL 1)) 1 = 3
    rw [eval8_uL1]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwp : action H w 3 = 5 :=
    sig_eq_of_eval_table H 8 (.dot w (dyadic 3)) 5 224 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 3 (by decide), hev8_w]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hev8 : evalL 8 (.dot (dyadic 5) w) = 35 := by
    change value 256 (evalL 8 (dyadic 5)) (evalL 8 w) = 35
    rw [eval8_dyadic 5 (by decide), hev8_w]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev6 : evalL 6 a = evalL 6 (.dot (dyadic 5) w) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_5_1 H) (by decide) hwp hev6

/-- Every `LTerm` `a` with `evalL 6 a = 44` lies OUTSIDE `Inv (root H) 1`. -/
theorem not_mem_inv_1_of_eval6_eq_44 {a : LTerm} (ha : evalL 6 a = 44) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 := by
  have hw : term (initial H) (root H) (uL 2) ∈ Inv (D := initial H) (root H) 1 := by
    rw [u_eval (initial H) (root H) 2]
    exact uWord_mem_inv (root H) (by decide)
  have hwp : action H (uL 2) 3 = 5 := by
    rw [← initial_term_act' H, u_eval (initial H) (root H) 2]
    exact step_root_2_3 H
  have hev8 : evalL 8 (.dot (dyadic 5) (uL 2)) = 44 := by
    change value 256 (evalL 8 (dyadic 5)) (evalL 8 (uL 2)) = 44
    rw [eval8_dyadic 5 (by decide), eval8_uL2]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev6 : evalL 6 a = evalL 6 (.dot (dyadic 5) (uL 2)) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_5_1 H) (by decide) hwp hev6

/-- Every `LTerm` `a` with `evalL 6 a = 47` lies OUTSIDE `Inv (root H) 1`. -/
theorem not_mem_inv_1_of_eval6_eq_47 {a : LTerm} (ha : evalL 6 a = 47) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 := by
  set w : LTerm := .dot (uL 1) (RoadStem256.W 3)
  have hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) 1 := by
    rw [← uWord_app_term H 1 (RoadStem256.W 3)]
    exact uWord_app_mem_inv (root H) 1 _
  have hev8_w : evalL 8 w = 15 := by
    change value 256 (evalL 8 (uL 1)) (evalL 8 (RoadStem256.W 3)) = 15
    rw [eval8_uL1, numeral_at (by decide) (by decide)]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwp : action H w 1 = 5 :=
    sig_eq_of_eval_table H 8 (.dot w (dyadic 1)) 5 32 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 1 (by decide), hev8_w]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hev8 : evalL 8 (.dot (dyadic 5) w) = 47 := by
    change value 256 (evalL 8 (dyadic 5)) (evalL 8 w) = 47
    rw [eval8_dyadic 5 (by decide), hev8_w]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev6 : evalL 6 a = evalL 6 (.dot (dyadic 5) w) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_5_1 H) (by decide) hwp hev6

set_option maxRecDepth 20000 in
/-- Every `LTerm` `a` with `evalL 7 a = 79` lies OUTSIDE `Inv (root H) 2`. -/
theorem not_mem_inv_2_of_eval7_eq_79 {a : LTerm} (ha : evalL 7 a = 79) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 := by
  set w : LTerm := .dot (uL 2) (RoadStem256.W 3)
  have hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) 2 := by
    rw [← uWord_app_term H 2 (RoadStem256.W 3)]
    exact uWord_app_mem_inv (root H) 2 _
  have hev8_w : evalL 8 w = 15 := by
    change value 256 (evalL 8 (uL 2)) (evalL 8 (RoadStem256.W 3)) = 15
    rw [eval8_uL2, numeral_at (by decide) (by decide)]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwp : action H w 2 = 6 :=
    sig_eq_of_eval_table H 8 (.dot w (dyadic 2)) 6 64 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 2 (by decide), hev8_w]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hev8 : evalL 8 (.dot (dyadic 6) w) = 79 := by
    change value 256 (evalL 8 (dyadic 6)) (evalL 8 w) = 79
    rw [eval8_dyadic 6 (by decide), hev8_w]
    exact cell256 (a := 64) (b := 15) (v := 79) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev7 : evalL 7 a = evalL 7 (.dot (dyadic 6) w) := by
    rw [ha, eval_proj_from_8 (by decide) hev8]
    decide
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_6_2 H) (by decide) hwp hev7

set_option maxRecDepth 20000 in
/-- Every `LTerm` `a` with `evalL 8 a = 143` lies OUTSIDE `Inv (root H) 2`. -/
theorem not_mem_inv_2_of_eval8_eq_143 {a : LTerm} (ha : evalL 8 a = 143) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 := by
  set w : LTerm := .dot (uL 2) (RoadStem256.W 3)
  have hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) 2 := by
    rw [← uWord_app_term H 2 (RoadStem256.W 3)]
    exact uWord_app_mem_inv (root H) 2 _
  have hev8_w : evalL 8 w = 15 := by
    change value 256 (evalL 8 (uL 2)) (evalL 8 (RoadStem256.W 3)) = 15
    rw [eval8_uL2, numeral_at (by decide) (by decide)]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwp : action H w 3 = 7 :=
    sig_eq_of_eval_table H 8 (.dot w (dyadic 3)) 7 128 (by decide)
      (by rw [eval_dot_dyadic' 8 _ 3 (by decide), hev8_w]
          exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hev8 : evalL 8 (.dot (dyadic 7) w) = 143 := by
    change value 256 (evalL 8 (dyadic 7)) (evalL 8 w) = 143
    rw [eval8_dyadic 7 (by decide), hev8_w]
    exact cell256 (a := 128) (b := 15) (v := 143) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact not_mem_inv_of_eval_eq_dyadic_app H hw (care_root_7_2 H) (by decide) hwp (ha.trans hev8.symm)

end ConcreteTable

end LogicUnity.CrossRepo.GeminiTrackAInvObstructions

#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_sig_of_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_of_eval_eq_app_crit
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_of_eval_eq_dyadic_app
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_0_of_eval7_eq_66
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W66_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_0_of_eval6_eq_44
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W44_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W108_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W60_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W92_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W32_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W64_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.W96_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W114_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W114_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W126_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W126_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_care_7_0_of_W128_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_exactAt_0_7_of_W128_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_35
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_44
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_1_of_eval6_eq_47
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_2_of_eval7_eq_79
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvObstructions.not_mem_inv_2_of_eval8_eq_143
