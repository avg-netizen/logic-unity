import LogicUnity.CrossRepo.RealizeCompletionTowers
import LogicUnity.CrossRepo.RealizeTapePointwiseFourJump
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork
import LogicUnity.CrossRepo.GeminiWitnessForwardContest

/-!
# WITNESSES (F) First Case: Deciding `Force.short k` for `k = 0, 1, 2` and Raised `n = 4*d`

This module resolves the finite triple test `Force.short k` (`D ↦ D² ↦ D⁴` with `D = tower k = 2^(2^k)`)
for `k = 0, 1, 2` and draws the consequences for the raised family at `n = 4*d`:

1. **`k = 0` (`¬ Triple 2 4 16`)**: `Force.short 0 = false` and `Force.start 0 = 4`
   (`not_triple_2_4_16`, `force_start_zero`).
2. **All `k ≥ 1` (`actN (tower (k+2) + 1) (pairWord 4 (tower (k+1))) 16 = tower (k+2)`)**:
   via backward induction on `j = 13, ..., 1` and `Force.small`, `pairWord 4 (tower (k+1))`
   sends `16 ↦ tower (k+2)` (`pairWord_four_tower`). In particular, for **`k = 1`**,
   `Triple 4 16 256` holds (`triple_4_16_256`), so `Force.short 1 = true` and `Force.start 1 = 4`
   (`force_start_one`).
3. **`k = 2` (`¬ Triple 16 256 65536`)**: combining `small_lift`, `even_hit_eq`, `run_up_to`,
   and the `k = 2` instance of `pairWord_four_tower` (which forces period `2^17` at `2^256 - 16`),
   we refute `Triple 16 256 65536` (`not_triple_16_256_65536`), so `Force.short 2 = false` and
   `Force.start 2 = 256` (`force_start_two`). This closes the open question from
   `check-witness-forward/NOTE.md` §6 for `k = 2` and shows that `Scale.triple` from
   `Force.short 2` does not produce `Fork 32 4 16`.
4. **Consequences for the raised family at `n = 4*d`**:
   - For `d = 2` (`Range q 2 8`, e.g. `q = 16`): `Fork q 2 8` and `FirstFork q 2 (2^(q+8))` hold
     unconditionally (`fork_d2`, `firstFork_d2`), while `Window q 2 8 i` holds vacuously for `i < 2`
     (`window_d2_vacuous`).
   - For general `Range q d (4*d)` (`4*d ≤ q`, `i < d`, starting at `q = 32, d = 4, n = 16`):
     any bad `Slice q d (2^(q+4*d)) x` forces `Fork q d (4*d)`, `FirstFork q d (2^(q+4*d))`, and
     `Low q d (2^(q+4*d)) x`, collapsing `Window q d (4*d) i` to same-height competition against
     genuinely new `Low` good rows at `2^(q+4*d)` (`bad_at_four_forces_firstFork`,
     `window_four_iff_slice`).
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

open Proofs.III25 LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver
open RealizeTapePointwise RealizeTapePointwise.Width
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardBand GeminiWitnessForwardContest GeminiWitnessForwardFirstFork

section Helpers

private theorem triple_2_3_4 : Triple 2 3 4 := by
  obtain ⟨_, x, y⟩ := (returns_pow 1).actions
  have r := shift_interval x y (by decide) (show 1 ≤ 2 ^ 1 by decide)
  have m : Triple 0 1 2 := jump_pow 0
  have q := m.transport (by decide) (by decide) (by decide) (y.trans_lt (by decide))
  change Triple (actN 5 (jumpWord 2) 0) (actN 5 (jumpWord 2) 1) (actN 5 (jumpWord 2) 2) at q
  change actN 5 (jumpWord 2) 0 = 2 at x
  change actN 5 (jumpWord 2) 2 = 4 at y
  change actN 5 (jumpWord 2) 1 = 3 at r
  rw [x, y, r] at q
  exact q

/-- `Width.run` specialized to an arbitrary prefix `i ≤ 2^p`: only `Hit m (x + k) p`
for `0 < k < i` is needed to force `Width.cell m x i = x + i`. -/
private theorem run_up_to {m p x i : ℕ} (h : In m x) (d : 2 ^ p ∣ x) (u : x + i ≤ 2 ^ m)
    (hi : 0 < i) (hle : i ≤ 2 ^ p) (w : ∀ k, 0 < k → k < i → Hit m (x + k) p) :
    Width.cell m x i = x + i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases t : i = 0
    · subst i; exact (value_source _).first h.1 (by omega)
    have a := w i (by omega) (Nat.lt_succ_self _)
    have z : red p (x + 1) = 1 := Endpt.one_more (x := x) ⟨h, d⟩
    rw [Width.cell, (value_source _).next h.1 (by omega) (by omega) (by omega)]
    change Width.cell m (Width.cell m x i) (x + 1) = _
    rw [ih (by omega) (by omega) (by omega) (fun k k0 ki => w k k0 (by omega)),
      a.period ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, z]
    exact (value_source _).first (by omega) (by omega)

/-- Two-line odd-period uniqueness: if `0 < x < 2^q` is even and hits `2^q` by column `2`,
then `x = 2^q - 2`. -/
private theorem even_hit_eq {q x : ℕ} (hq : 1 ≤ q) (hp : 0 < x) (hlt : x < 2 ^ q)
    (heven : 2 ∣ x) (hhit : Width.cell q x 2 = 2 ^ q) : x = 2 ^ q - 2 := by
  have h1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
  have hstep : Width.cell q (x + 1) (x + 1) = 2 ^ q := by
    have hnext := (value_source (2 ^ q)).next hp hlt (by decide : 0 < 1) (by omega)
    rw [(value_source (2 ^ q)).first hp hlt] at hnext
    exact hnext.symm.trans hhit
  rcases Nat.eq_or_lt_of_le (show x + 1 ≤ 2 ^ q by omega) with heq | hylt
  · exfalso
    have h2 : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    omega
  · obtain ⟨m, _, hm_hit⟩ := exists_first_hit (by omega : 0 < x + 1) hylt
    have hbef : Width.cell q (x + 1) (2 ^ (q - 1)) = 2 ^ q :=
      hit_before hylt (by omega) ⟨by omega, hylt.le⟩
    have hm_dvd : m ∣ 2 ^ (q - 1) :=
      (hit_iff_dvd (by omega) hylt.le hm_hit (Nat.two_pow_pos _)
        (Nat.pow_le_pow_right (by decide) (by omega))).mp hbef
    have hm_y : m ∣ x + 1 :=
      (hit_iff_dvd (by omega) hylt.le hm_hit (by omega) hylt.le).mp hstep
    have hm_odd : ¬ 2 ∣ m := fun h2m => by
      have : 2 ∣ x + 1 := h2m.trans hm_y
      omega
    have hm_eq : m = 1 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨r, _, rfl⟩
      rcases r with _ | r
      · rfl
      · exact (hm_odd ⟨2 ^ r, by rw [pow_succ, Nat.mul_comm]⟩).elim
    subst hm_eq
    have hfirst := (value_source (2 ^ q)).first (by omega : 0 < x + 1) hylt
    have htop := hm_hit.2.2.1
    omega

/-- Any term with `evalL N f = evalL N g` has the same `actN N` everywhere. -/
private theorem actN_eq_of_evalL_eq {N : ℕ} {f g : LTerm} (h : evalL N f = evalL N g) (k : ℕ) :
    actN N f k = actN N g k := by
  unfold actN
  apply RealizeRowSolver.sig_eq
  simp only [evalL, h]

private theorem sigN_eq_of_evalL_eq {N : ℕ} {f g : LTerm} (h : evalL N f = evalL N g) :
    sigN N f = sigN N g :=
  RealizeRowSolver.sig_eq h

end Helpers

/-! ## Section 1: `k = 0` — `¬ Triple 2 4 16` (`Force.short 0 = false`) -/

section CaseZero

/-- `Triple 2 4 16` is false. -/
theorem not_triple_2_4_16 : ¬ Triple 2 4 16 := by
  intro htr
  obtain ⟨f, hsig, h2, h4⟩ := (triple_iff (N := 17) (by decide) (by decide) (by decide)).mp htr
  have h16 : evalL 17 f = evalL 16 f := unchanged (by omega) h4 (by decide)
  let x := evalL 17 f
  have hx_pos : 0 < x := (evalL_range 17 f).1
  have hx_le : x ≤ 65536 := h16.trans_le (evalL_range 16 f).2
  have hd4 : 4 ∣ x := (sigN_at_table f (by decide : 2 ≤ 17)).mp (by omega)
  have hnd8 : ¬ 8 ∣ x := fun h => by
    have := (sigN_at_table f (by decide : 3 ≤ 17)).mpr h
    omega
  have hx_lt : x < 65536 := by
    by_contra! hge
    have hxe : x = 65536 := le_antisymm hx_le hge
    exact hnd8 (by rw [hxe]; decide)
  have hmod_lo : 0 < x % 16 := by omega
  have hmod_hi : x % 16 < 15 := by omega
  have hne : value 131072 x 16 ≠ 131072 := by
    intro heq
    have hsat : 17 ≤ sigN 17 (.dot f (dyadic 4)) := by
      apply (sigN_zero _ le_rfl).mp
      change value 131072 (evalL 17 f) (evalL 17 (dyadic 4)) = 131072
      rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos _) (by decide)]
      exact heq
    change 17 ≤ actN 17 f 4 at hsat
    omega
  have hx_small : x ≤ 16 := by
    by_contra! hgt
    exact hne (Four.small_period hgt hx_lt hmod_lo hmod_hi)
  have hx_cases : x = 4 ∨ x = 12 := by omega
  rcases hx_cases with hx4 | hx12
  · -- x = 4: project to level 4 where Width.cell 4 4 4 = 8 ≠ 16
    have h2_4 : actN 4 f 2 = 4 := by
      have hp := actN_project (by decide : 4 ≤ 17) f 2
      rw [h2] at hp
      exact hp
    have he4 : evalL 4 f = evalL 4 (shiftWord 3) := by
      rw [← AppMovingObserver.evalL_residue (by decide : 4 ≤ 17) f]
      have h3 : evalL 4 (shiftWord 3) = 4 := numeral_at (x := 4) (N := 4) (by decide) (by decide)
      rw [h3]
      change PositiveResidue 16 x = 4
      rw [hx4]
      decide
    have h44_16 : Width.cell 4 4 4 = 16 := by
      apply (hit_iff (by decide : 2 ≤ 4) ⟨by decide, by decide⟩).mpr
      change actN 4 (shiftWord 3) 2 = 4
      rw [← actN_eq_of_evalL_eq he4]
      exact h2_4
    -- Show Hit 4 7 2, Hit 4 6 2, Hit 4 5 2, hence Width.cell 4 4 4 = 8 by run_up_to
    have h8 : Hit 4 8 3 := hit_before (by decide : 8 < 2 ^ 4) (by decide) ⟨by decide, by decide⟩
    have h7_1 : Hit 4 7 1 := by
      change value (2 ^ 4) 7 (1 + 1) = 2 ^ 4
      rw [(value_source (2 ^ 4)).next (by decide) (by decide) (by decide) (by decide),
        (value_source (2 ^ 4)).first (by decide) (by decide)]
      exact h8
    have h7_2 : Hit 4 7 2 := by
      apply (hit_iff (by decide : 2 ≤ 4) ⟨by decide, by decide⟩).mpr
      change actN 4 (shiftWord 6) 2 = 4
      have h1 : actN 4 (shiftWord 6) 1 = 4 := (hit_iff (by decide : 1 ≤ 4) ⟨by decide, by decide⟩).mp h7_1
      have hmo := actN_mono 4 (shiftWord 6) (by decide : 1 ≤ 2)
      have hle : actN 4 (shiftWord 6) 2 ≤ 4 := sigN_le 4 (.dot (shiftWord 6) (dyadic 2))
      omega
    have h6_2val : Width.cell 4 6 2 = 8 := by
      change value (2 ^ 4) 6 (1 + 1) = 8
      rw [(value_source (2 ^ 4)).next (by decide) (by decide) (by decide) (by decide),
        (value_source (2 ^ 4)).first (by decide) (by decide)]
      change Width.cell 4 7 7 = 8
      rw [h7_1.period ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
      have : red 1 7 = 1 := by decide
      rw [this]
      exact (value_source (2 ^ 4)).first (by decide) (by decide)
    have h6_2 : Hit 4 6 2 := by
      apply (hit_iff (by decide : 2 ≤ 4) ⟨by decide, by decide⟩).mpr
      change actN 4 (shiftWord 5) 2 = 4
      have h6_1ge : 3 ≤ actN 4 (shiftWord 5) 1 := by
        apply (sigN_at_table (.dot (shiftWord 5) (dyadic 1)) (by decide : 3 ≤ 4)).mpr
        change 8 ∣ value (2 ^ 4) (evalL 4 (shiftWord 5)) (evalL 4 (dyadic 1))
        rw [numeral_at (x := 6) (N := 4) (by decide) (by decide), dyadic_eval,
          positiveResidue_identity (Nat.two_pow_pos _) (by decide)]
        change 8 ∣ Width.cell 4 6 2
        rw [h6_2val]
      have hle : actN 4 (shiftWord 5) 2 ≤ 4 := sigN_le _ _
      by_contra hne
      have hst := actN_strict_active (a := shiftWord 5) (by decide : 1 < 2)
        ((actN_mono 4 (shiftWord 5) (by decide : 1 ≤ 2)).trans_lt (lt_of_le_of_ne hle hne))
      omega
    have h5_2val : Width.cell 4 5 2 = 8 := by
      change value (2 ^ 4) 5 (1 + 1) = 8
      rw [(value_source (2 ^ 4)).next (by decide) (by decide) (by decide) (by decide),
        (value_source (2 ^ 4)).first (by decide) (by decide)]
      change Width.cell 4 6 6 = 8
      rw [h6_2.period ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]
      have : red 2 6 = 2 := by decide
      rw [this]
      exact h6_2val
    have h5_2 : Hit 4 5 2 := by
      apply (hit_iff (by decide : 2 ≤ 4) ⟨by decide, by decide⟩).mpr
      change actN 4 (shiftWord 4) 2 = 4
      have h5_1ge : 3 ≤ actN 4 (shiftWord 4) 1 := by
        apply (sigN_at_table (.dot (shiftWord 4) (dyadic 1)) (by decide : 3 ≤ 4)).mpr
        change 8 ∣ value (2 ^ 4) (evalL 4 (shiftWord 4)) (evalL 4 (dyadic 1))
        rw [numeral_at (x := 5) (N := 4) (by decide) (by decide), dyadic_eval,
          positiveResidue_identity (Nat.two_pow_pos _) (by decide)]
        change 8 ∣ Width.cell 4 5 2
        rw [h5_2val]
      have hle : actN 4 (shiftWord 4) 2 ≤ 4 := sigN_le _ _
      by_contra hne
      have hst := actN_strict_active (a := shiftWord 4) (by decide : 1 < 2)
        ((actN_mono 4 (shiftWord 4) (by decide : 1 ≤ 2)).trans_lt (lt_of_le_of_ne hle hne))
      omega
    have h44_8 : Width.cell 4 4 4 = 8 :=
      run_up_to (m := 4) (p := 2) (x := 4) (i := 4) ⟨by decide, by decide⟩ (by decide) (by decide)
        (by decide) (by decide) fun k hk0 hk4 => by
          have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact h5_2
          · exact h6_2
          · exact h7_2
    omega
  · -- x = 12: f · .gen has evalL 17 = 13, (f · .gen) · .gen has evalL 17 = 14 (Four.actions)
    have hgen := generator_small (N := 17) (by decide)
    have h13 : evalL 17 (.dot f .gen) = 13 := by
      change value 131072 (evalL 17 f) 1 = 13
      rw [show evalL 17 f = 12 from hx12]
      exact (value_source 131072).first (by decide) (by decide)
    have h14 : evalL 17 (.dot (.dot f .gen) .gen) = 14 := by
      change value 131072 (evalL 17 (.dot f .gen)) 1 = 14
      rw [h13]
      exact (value_source 131072).first (by decide) (by decide)
    have h14_eq : evalL 17 (.dot (.dot f .gen) .gen) = evalL 17 (shiftWord 13) :=
      h14.trans (numeral_at (by decide) (by decide)).symm
    obtain ⟨hc14, h1_14, h4_14⟩ := Four.actions
    let u := LTerm.dot f .gen
    have hu0 : actN 17 u 0 = 1 := by
      have h := sigN_app 17 u .gen
      rw [hgen.1] at h
      rw [← h, sigN_eq_of_evalL_eq h14_eq, hc14]
    have hu1 : actN 17 u 1 = 4 := by
      have h := actN_app 17 u .gen 0
      rw [hu0, hgen.2.1, actN_eq_of_evalL_eq h14_eq, h1_14] at h
      exact h.symm
    have hu2 : actN 17 u 2 = 16 := by
      have h := actN_app 17 u .gen 1
      rw [hu1, hgen.2.2.1, actN_eq_of_evalL_eq h14_eq, h4_14] at h
      exact h.symm
    have hf4_eq : actN 17 f 4 = actN 17 u 4 := by
      have h := actN_app 17 f .gen 2
      rw [h2, hgen.2.2.2.1] at h
      exact h.symm
    have hu4 : 17 ≤ actN 17 u 4 := by
      by_contra! hlt
      have h3 := actN_strict_active (a := u) (by decide : 2 < 4) (hu2.trans_lt (by decide))
      omega
    omega

theorem force_short_zero : Force.short 0 = false := by
  by_contra h
  have ht : Force.short 0 = true := by revert h; cases Force.short 0 <;> simp
  exact not_triple_2_4_16 ht

theorem force_start_zero : Force.start 0 = 4 := by
  unfold Force.start
  rw [force_short_zero]
  rfl

end CaseZero

/-! ## Section 2: `k ≥ 1` — `pairWord 4 (tower (k+1))` and `Triple 4 16 256` (`Force.short 1 = true`) -/

section CaseOneAndTail

/-- For `k ≥ 1`, let `q = tower (k + 1)` and `N = q * q + 1`. Every row `2^q - 16 + j`
with `1 ≤ j ≤ 13` hits `2^N` by column `16` (`Hit N (2^q - 16 + j) 4`). -/
private theorem hit_four_tail {k : ℕ} (hk : 1 ≤ k) :
    ∀ j, 1 ≤ j → j ≤ 13 →
      Hit (level (tower (k + 1))) (2 ^ tower (k + 1) - 16 + j) 4 := by
  let q := tower (k + 1)
  let N := level q
  have htk_ge : 4 ≤ tower k := by
    unfold tower
    have : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact (show 4 = 2 ^ 2 by rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) this
  have hq_eq : q = tower k * tower k := tower_succ k
  have hq_ge : 16 ≤ q := by nlinarith
  have hqq_eq : q * q = tower (k + 2) := (tower_succ (k + 1)).symm
  have h2q_gt : 16 < 2 ^ q :=
    (show 16 = 2 ^ 4 by rfl) ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hq_lt_N : q < N := by unfold N level; nlinarith
  have hN_ge9 : 9 ≤ N := by unfold N level; nlinarith
  have hpow_le : 2 ^ q ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hq_lt_N.le
  -- Downward induction on `m = 13 - j`
  suffices ∀ m, m ≤ 12 → Hit N (2 ^ q - 16 + (13 - m)) 4 by
    intro j hj1 hj13
    have h := this (13 - j) (by omega)
    rwa [show 13 - (13 - j) = j by omega] at h
  intro m hm
  induction m with
  | zero =>
    -- Base case: j = 13, x = 2^q - 3
    have hx_eq : 2 ^ q - 16 + (13 - 0) = 2 ^ q - 3 := by omega
    rw [hx_eq]
    have hx_in : In N (2 ^ q - 3) := ⟨by omega, by omega⟩
    apply (hit_iff (by omega : 4 ≤ N) hx_in).mpr
    let u := shiftWord (2 ^ q - 3 - 1)
    have hu_eval : evalL N u = 2 ^ q - 3 := numeral_at hx_in.1 hx_in.2
    have hgen := generator_small hN_ge9
    have hug_eval : evalL N (.dot u .gen) = evalL N (pairWord 1 q) := by
      have h1 : evalL N (.dot u .gen) = 2 ^ q - 2 := by
        change value (2 ^ N) (evalL N u) 1 = 2 ^ q - 2
        rw [hu_eval, (value_source (2 ^ N)).first (by omega) (by omega)]
        omega
      have h2 : evalL N (pairWord 1 q) = 2 ^ q - 2 := by
        unfold pairWord
        exact numeral_at (by omega) (by omega)
      exact h1.trans h2.symm
    obtain ⟨hc, h1, hq_act⟩ := pair_square ⟨2 ^ (k + 1), rfl⟩ (returns_tower (k + 1))
    change sigN N (pairWord 1 q) = 1 at hc
    change actN N (pairWord 1 q) 1 = q at h1
    change actN N (pairWord 1 q) q = q * q at hq_act
    have hu0 : actN N u 0 = 1 := by
      have h := sigN_app N u .gen
      rw [hgen.1] at h
      rw [← h, sigN_eq_of_evalL_eq hug_eval, hc]
    have hu1 : actN N u 1 = q := by
      have h := actN_app N u .gen 0
      rw [hu0, hgen.2.1, actN_eq_of_evalL_eq hug_eval, h1] at h
      exact h.symm
    have hu2 : actN N u 2 = q * q := by
      have h := actN_app N u .gen 1
      rw [hu1, hgen.2.2.1, actN_eq_of_evalL_eq hug_eval, hq_act] at h
      exact h.symm
    have hle : actN N u 4 ≤ N := sigN_le _ _
    have hN_def : N = q * q + 1 := rfl
    by_contra hne
    have hlt : actN N u 4 < N := lt_of_le_of_ne hle hne
    have hst := actN_strict_active (a := u) (by decide : 2 < 4) (hu2.trans_lt (by omega))
    omega
  | succ m ih =>
    have hprev := ih (by omega)
    let j := 13 - (m + 1)
    let x := 2 ^ q - 16 + j
    change Hit N x 4
    have hj1 : 1 ≤ j := by omega
    have hj12 : j ≤ 12 := by omega
    have hx_in : In N x := ⟨by omega, by omega⟩
    have hx1_eq : x + 1 = 2 ^ q - 16 + (13 - m) := by omega
    have hprev' : Hit N (x + 1) 4 := hx1_eq ▸ hprev
    apply (hit_iff (by omega : 4 ≤ N) hx_in).mpr
    let u := shiftWord (x - 1)
    have hu_eval : evalL N u = x := numeral_at hx_in.1 hx_in.2
    have hgen := generator_small hN_ge9
    have hug_eval : evalL N (.dot u .gen) = evalL N (shiftWord (x + 1 - 1)) := by
      have h1 : evalL N (.dot u .gen) = x + 1 := by
        change value (2 ^ N) (evalL N u) 1 = x + 1
        rw [hu_eval, (value_source (2 ^ N)).first (by omega) (by omega)]
      exact h1.trans (numeral_at (by omega) (by omega)).symm
    have hug_sat : actN N (.dot u .gen) 4 = N := by
      rw [actN_eq_of_evalL_eq hug_eval]
      exact (hit_iff (by omega : 4 ≤ N) ⟨by omega, by omega⟩).mp hprev'
    have hsig_lt : sigN N u < 4 := by
      apply lt_of_not_ge
      rw [sigN_at_table u (by omega : 4 ≤ N), hu_eval]
      intro hd16
      have h2q16 : 16 ∣ 2 ^ q := (show 16 = 2 ^ 4 by rfl) ▸ pow_dvd_pow 2 (by omega)
      have hj16 : 16 ∣ j := by
        have hsub : 16 ∣ 2 ^ q - 16 := Nat.dvd_sub h2q16 (dvd_refl _)
        exact (Nat.dvd_add_iff_right hsub).mpr hd16
      have := Nat.le_of_dvd (by omega) hj16
      omega
    -- Gap avoidance: u never hits any r in [4, q)
    have hgap : ∀ i, actN N u i < 4 ∨ q ≤ actN N u i := by
      intro i
      by_contra h
      push Not at h
      obtain ⟨hge4, hltq⟩ := h
      set r := actN N u i
      have hunc := unchanged (hsig_lt.trans_le hge4) (show actN N u i = r from rfl) (by omega : r < N)
      have hr_le : evalL (r + 1) u ≤ 2 ^ r := hunc.trans_le (evalL_range r u).2
      have hred : evalL (r + 1) u = red (r + 1) x := by
        rw [← AppMovingObserver.evalL_residue (by omega : r + 1 ≤ N) u, hu_eval]
      have hdvd_r1 : 2 ^ (r + 1) ∣ 2 ^ q := pow_dvd_pow 2 (by omega)
      have h2r_ge : 16 ≤ 2 ^ r := (show 16 = 2 ^ 4 by rfl) ▸ Nat.pow_le_pow_right (by decide) hge4
      have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, Nat.mul_comm]
      have hmod : x ≡ 2 ^ (r + 1) - 16 + j [MOD 2 ^ (r + 1)] := by
        have h1 : 2 ^ q - 16 + j + 16 = 2 ^ q + j := by omega
        have h2 : 2 ^ (r + 1) - 16 + j + 16 = 2 ^ (r + 1) + j := by omega
        have h3 : 2 ^ q + j ≡ 2 ^ (r + 1) + j [MOD 2 ^ (r + 1)] := by
          have ha : 2 ^ q ≡ 0 [MOD 2 ^ (r + 1)] := Nat.modEq_zero_iff_dvd.mpr hdvd_r1
          have hb : 2 ^ (r + 1) ≡ 0 [MOD 2 ^ (r + 1)] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
          exact (ha.trans hb.symm).add_right j
        exact Nat.ModEq.add_right_cancel' 16 (by rw [h1, h2]; exact h3)
      have hred_eq : red (r + 1) x = 2 ^ (r + 1) - 16 + j := by
        rw [red_eq (by omega) (by omega) hmod]
        exact positiveResidue_identity (by omega) (by omega)
      rw [hred, hred_eq] at hr_le
      omega
    -- Suppose for contradiction actN N u 4 < N (i.e. ≤ q * q)
    by_contra hne
    have hu4_lt : actN N u 4 < N := lt_of_le_of_ne (sigN_le _ _) hne
    have hN_def : N = q * q + 1 := rfl
    have hu4_le : actN N u 4 ≤ tower (k + 2) := by omega
    -- First show q ≤ actN N u 3
    have hu3_ge : q ≤ actN N u 3 := by
      rcases hgap 3 with h3lt | h3ge
      · exfalso
        have h01 := actN_strict_active (a := u) (by decide : 0 < 1) ((actN_mono N u (by decide : 0 ≤ 3)).trans_lt (h3lt.trans (by omega)))
        have h12 := actN_strict_active (a := u) (by decide : 1 < 2) ((actN_mono N u (by decide : 1 ≤ 3)).trans_lt (h3lt.trans (by omega)))
        have h23 := actN_strict_active (a := u) (by decide : 2 < 3) ((actN_mono N u (by decide : 2 ≤ 3)).trans_lt (h3lt.trans (by omega)))
        have hu0_eq : actN N u 0 = 0 := by omega
        have hu1_eq : actN N u 1 = 1 := by omega
        have hu2_eq : actN N u 2 = 2 := by omega
        have hu3_eq : actN N u 3 = 3 := by omega
        -- sigN N u < 4 means actN N u (sigN N u) > sigN N u
        have hmov := AppFiniteSourceSupply.moves_active (a := u) (le_refl (sigN N u)) (by omega : sigN N u < N)
        have : sigN N u = 0 ∨ sigN N u = 1 ∨ sigN N u = 2 ∨ sigN N u = 3 := by omega
        rcases this with hs | hs | hs | hs <;> rw [hs] at hmov <;> omega
      · exact h3ge
    -- Helper: refuting any Triple (u i) (u i') (u 4) with 2 ≤ u i < 4 and q ≤ u i'
    have hcontra_small : ∀ {a b : ℕ}, 2 ≤ a → a < 4 → q ≤ b → b < actN N u 4 →
        Triple a b (actN N u 4) → False := by
      intro a b ha2 ha4 hbq hbu4 htr
      have hw : tower k * a ≤ b := by nlinarith
      have he : a < tower (k + 1) := by omega
      have hres := Force.small htr hbu4 ha2 hw hu4_le he
      omega
    -- Case split on actN N u 0 = 0 vs 1 ≤ actN N u 0
    rcases Nat.eq_zero_or_pos (actN N u 0) with hu0 | hu0_pos
    · rcases hgap 1 with hu1_lt | hu1_ge
      · rcases hgap 2 with hu2_lt | hu2_ge
        · -- 2 ≤ u 2 < 4, q ≤ u 3: transport Triple 2 3 4
          have h01 := actN_strict_active (a := u) (by decide : 0 < 1) (hu0.trans_lt (by omega))
          have h12 := actN_strict_active (a := u) (by decide : 1 < 2) (hu1_lt.trans (by omega))
          have h34 := actN_strict_active (a := u) (by decide : 3 < 4) ((actN_mono N u (by decide : 3 ≤ 4)).trans_lt hu4_lt)
          have htr := triple_2_3_4.transport (by decide) (by decide) (by omega) hu4_lt
          exact hcontra_small (by omega) hu2_lt hu3_ge h34 htr
        · -- q ≤ u 2: use actN_app with .gen at 2 (since .gen 2 = 4)
          have happ := actN_app N u .gen 2
          rw [hgen.2.2.2.1] at happ
          have hge_sat : N ≤ actN N (.dot u .gen) (actN N u 2) :=
            hug_sat.symm.trans_le (actN_mono N (.dot u .gen) (by omega : 4 ≤ actN N u 2))
          omega
      · -- u 0 = 0 and q ≤ u 1: x is even and hits 2^q by column 2, forcing x = 2^q - 2
        have hsig_pos : 1 ≤ sigN N u := by
          by_contra! h0
          have hs0 : sigN N u = 0 := by omega
          have hmov := AppFiniteSourceSupply.moves_active (a := u) (by omega : sigN N u ≤ 0) (by omega : 0 < N)
          omega
        have heven : 2 ∣ x := by
          have := (sigN_at_table u (by omega : 1 ≤ N)).mp hsig_pos
          rwa [hu_eval, pow_one] at this
        have hproj : actN q u 1 = q := by
          have hp := actN_project hq_lt_N.le u 1
          rw [hp]
          omega
        have hx_in_q : In q x := ⟨by omega, by omega⟩
        have hcell_q : Width.cell q x 2 = 2 ^ q := (hit_iff (by omega : 1 ≤ q) hx_in_q).mpr hproj
        have hx_eq2 := even_hit_eq (by omega) (by omega) (by omega) heven hcell_q
        omega
    · rcases hgap 1 with hu1_lt | hu1_ge
      · -- 1 ≤ u 0 and u 1 < 4 → 2 ≤ u 1 < 4; use (returns_tower 1).cross_at
        have h01 := actN_strict_active (a := u) (by decide : 0 < 1) ((actN_mono N u (by decide : 0 ≤ 4)).trans_lt hu4_lt)
        have hr4 : Returns 4 1 := returns_tower 1
        obtain ⟨i, i', hi1, hii', hi'4, hui_lt, hui'_ge, htr_i⟩ := hr4.cross_at (hu1_lt.trans (by omega : 4 < q)) hu3_ge
        have hui_lt4 : actN N u i < 4 := (hgap i).resolve_right hui_lt.not_ge
        have hui_ge2 : 2 ≤ actN N u i := by
          have := actN_mono N u hi1
          omega
        have hui'_lt4 := actN_strict_active (a := u) hi'4 ((actN_mono N u hi'4.le).trans_lt hu4_lt)
        have htr := htr_i.transport hii' hi'4 (by omega) hu4_lt
        exact hcontra_small hui_ge2 hui_lt4 hui'_ge hui'_lt4 htr
      · -- q ≤ u 1: use actN_app with .gen at 1 (since .gen 1 = 2 ≤ 4)
        have happ := actN_app N u .gen 1
        rw [hgen.2.2.1] at happ
        have hge_sat : N ≤ actN N (.dot u .gen) (actN N u 1) :=
          hug_sat.symm.trans_le (actN_mono N (.dot u .gen) (by omega : 4 ≤ actN N u 1))
        have h24 := actN_mono N u (by decide : 2 ≤ 4)
        omega

/-- For every `k ≥ 1`, `pairWord 4 (tower (k+1))` satisfies
`actN (tower (k+2) + 1) (pairWord 4 (tower (k+1))) 16 = tower (k+2)`. -/
theorem pairWord_four_tower {k : ℕ} (hk : 1 ≤ k) :
    let q := tower (k + 1)
    let N := level q
    sigN N (pairWord 4 q) = 4 ∧
    actN N (pairWord 4 q) 4 = q ∧
    actN N (pairWord 4 q) 16 = tower (k + 2) := by
  let q := tower (k + 1)
  let N := level q
  have htk_ge : 4 ≤ tower k := by
    unfold tower
    have : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact (show 4 = 2 ^ 2 by rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) this
  have hq_eq : q = tower k * tower k := tower_succ k
  have hq_ge : 16 ≤ q := by nlinarith
  have hqq_eq : q * q = tower (k + 2) := (tower_succ (k + 1)).symm
  have h2q_gt : 16 < 2 ^ q :=
    (show 16 = 2 ^ 4 by rfl) ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hq_lt_N : q < N := by unfold N level; nlinarith
  have hpow_le : 2 ^ q ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hq_lt_N.le
  obtain ⟨hsig, hact4⟩ := pair_actions (N := N) (by omega : 4 < q) hq_lt_N
  refine ⟨hsig, hact4, ?_⟩
  -- Width.cell N (2^q - 16) 14 = 2^q - 2
  have hcell : Width.cell N (2 ^ q - 16) 14 = 2 ^ q - 2 := by
    have hd16 : 2 ^ 4 ∣ 2 ^ q - 16 := Nat.dvd_sub (pow_dvd_pow 2 (by omega)) (dvd_refl _)
    have hrun := run_up_to (m := N) (p := 4) (x := 2 ^ q - 16) (i := 14)
      ⟨by omega, by omega⟩ hd16 (by omega) (by decide) (by decide)
      (fun j hj1 hj14 => hit_four_tail hk j hj1 (by omega))
    omega
  -- evalL N (.dot (pairWord 4 q) (pairWord 1 4)) = evalL N (pairWord 1 q)
  have hdot_eq : evalL N (.dot (pairWord 4 q) (pairWord 1 4)) = evalL N (pairWord 1 q) := by
    have h14_le : 14 ≤ 2 ^ N := (show 14 ≤ 16 by decide).trans (h2q_gt.le.trans hpow_le)
    have hf : evalL N (pairWord 4 q) = 2 ^ q - 16 := numeral_at (by omega) (by omega)
    have hg : evalL N (pairWord 1 4) = 14 := numeral_at (by decide) h14_le
    have hh : evalL N (pairWord 1 q) = 2 ^ q - 2 := numeral_at (by omega) (by omega)
    change value (2 ^ N) (evalL N (pairWord 4 q)) (evalL N (pairWord 1 4)) = _
    rw [hf, hg, hh]
    exact hcell
  -- pairWord 1 4 sends 4 ↦ 16 at level N (since 17 ≤ N)
  have hg4 : actN N (pairWord 1 4) 4 = 16 := by
    have h17 : actN 17 (pairWord 1 4) 4 = 16 := (pair_square ⟨2, rfl⟩ returns_four).2.2
    have h17_le : 17 ≤ N := by have : N = q * q + 1 := rfl; nlinarith
    have hproj := actN_project h17_le (pairWord 1 4) 4
    rw [h17] at hproj
    omega
  -- pairWord 1 q sends q ↦ q * q = tower (k + 2) at level N
  have hh_act : actN N (pairWord 1 q) q = tower (k + 2) := by
    have hps := (pair_square ⟨2 ^ (k + 1), rfl⟩ (returns_tower (k + 1))).2.2
    change actN N (pairWord 1 q) q = q * q at hps
    exact hps.trans hqq_eq
  have happ := actN_app N (pairWord 4 q) (pairWord 1 4) 4
  rw [hact4, hg4, actN_eq_of_evalL_eq hdot_eq, hh_act] at happ
  exact happ.symm

/-- `Triple 4 16 256` holds (witnessed by `pairWord 4 16`, i.e. row `65520` in `A_257`). -/
theorem triple_4_16_256 : Triple 4 16 256 := by
  have h := pairWord_four_tower (k := 1) le_rfl
  exact (triple_iff (N := level (tower 2)) (by decide) (by decide) (by decide)).mpr ⟨_, h⟩

theorem force_short_one : Force.short 1 = true := by
  have h := (Force.start_spec 1).mpr triple_4_16_256
  unfold Force.start at h
  revert h
  generalize Force.short 1 = b
  intro h
  cases b
  · exact ((tower_lt 1).ne' h).elim
  · rfl

theorem force_start_one : Force.start 1 = 4 :=
  (Force.start_spec 1).mpr triple_4_16_256

end CaseOneAndTail

/-! ## Section 3: `k = 2` — `¬ Triple 16 256 65536` (`Force.short 2 = false`) -/

section CaseTwo

/-- Strictly increasing values in a Laver table row up to `M < per` grow by at least `1` per step. -/
private theorem cell_strict_run {N x M : ℕ} (hx : In N x) (hM : 1 ≤ M) (hM_le : M ≤ 2 ^ N)
    (hbelow : ∀ j, 1 ≤ j → j < M → Width.cell N x j < 2 ^ N)
    (hend : Width.cell N x M = x + M) :
    ∀ j, 1 ≤ j → j ≤ M → Width.cell N x j = x + j := by
  have hM_end : x + M ≤ 2 ^ N := hend ▸ (hx.mul ⟨by omega, hM_le⟩).2
  have h1 : x < 2 ^ N := by omega
  have hstep : ∀ j, 1 ≤ j → j < M → Width.cell N x j < Width.cell N x (j + 1) := by
    intro j hj1 hjM
    have hlt := hbelow j hj1 hjM
    have hpos : 0 < Width.cell N x j := (hx.mul ⟨by omega, by omega⟩).1
    change Width.cell N x j < value (2 ^ N) x (j + 1)
    rw [(value_source (2 ^ N)).next hx.1 h1 hj1 (by omega)]
    exact (value_range hpos hlt.le (by omega) (by omega)).2.2 hlt
  have hge : ∀ j, 1 ≤ j → j ≤ M → x + j ≤ Width.cell N x j := by
    intro j hj1 hjM
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h0 : j = 0
      · subst j
        rw [Width.cell, (value_source (2 ^ N)).first hx.1 h1]
      · have hprev := ih (by omega) (by omega)
        have hlt := hstep j (by omega) (by omega)
        omega
  have hle : ∀ j, 1 ≤ j → j ≤ M → Width.cell N x j + (M - j) ≤ Width.cell N x M := by
    intro j hj1 hjM
    suffices ∀ d, j + d ≤ M → Width.cell N x j + d ≤ Width.cell N x (j + d) by
      have := this (M - j) (by omega)
      rwa [Nat.add_sub_of_le hjM] at this
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hlt : Width.cell N x (j + d) < Width.cell N x (j + (d + 1)) :=
        Nat.add_assoc j d 1 ▸ hstep (j + d) (by omega) (by omega)
      omega
  intro j hj1 hjM
  have a := hge j hj1 hjM
  have b := hle j hj1 hjM
  omega

/-- `Triple 16 256 65536` is false. -/
theorem not_triple_16_256_65536 : ¬ Triple 16 256 65536 := by
  intro htr
  let N := level 256
  have hN_eq : N = 65537 := rfl
  have h2_16_le_256 : 2 ^ 16 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 16 ≤ 256)
  have h2_256_le_257 : 2 ^ 256 ≤ 2 ^ 257 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ 256)
  have h2_256_lt_257 : 2 ^ 256 < 2 ^ 257 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 257)
  have h2_256_le_N : 2 ^ 256 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 256 ≤ N)
  have h2_256_lt_N : 2 ^ 256 < 2 ^ N := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < N)
  have h2_16_le_N : 2 ^ 16 ≤ 2 ^ N := h2_16_le_256.trans h2_256_le_N
  obtain ⟨f, hsig, h16, h256⟩ :=
    (triple_iff (N := N) (by decide) (by decide) (by decide)).mp htr
  -- Step 1: evalL N f ≤ 2^256
  have hf0 : actN N f 0 = 0 := actN_fix (by omega)
  have hsm_f : evalL 65536 f ≤ 2 ^ 256 :=
    small_lift (N := N) (n := 8) (returns_tower 3) f (by omega) (by omega)
      (show actN N f (2 ^ 8) < N by change actN N f 256 < N; omega)
      (show actN N f (2 ^ 8) ≤ 2 ^ 8 * 2 ^ 8 by change actN N f 256 ≤ 65536; omega)
  have hf_unc : evalL N f = evalL 65536 f := unchanged (by omega) h256 (by decide)
  let x := evalL N f
  have hx_pos : 0 < x := (evalL_range N f).1
  have hx_le : x ≤ 2 ^ 256 := hf_unc.trans_le hsm_f
  have hd16 : 2 ^ 16 ∣ x := (sigN_at_table f (by decide : 16 ≤ N)).mp (by omega)
  have hnd17 : ¬ 2 ^ 17 ∣ x := fun h => by
    have := (sigN_at_table f (by decide : 17 ≤ N)).mpr h
    omega
  have hx_lt : x < 2 ^ 256 := by
    by_contra! hge
    have hxe : x = 2 ^ 256 := le_antisymm hx_le hge
    exact hnd17 (hxe ▸ pow_dvd_pow 2 (by decide))
  have hx_ge : 2 ^ 16 ≤ x := Nat.le_of_dvd hx_pos hd16
  -- Step 2: h = f · pairWord 1 16 has evalL N h = 2^256 - 2
  let g := pairWord 1 16
  obtain ⟨hg_sig_257, hg_1_257, hg_16_257⟩ := pair_square ⟨4, rfl⟩ (returns_tower 2)
  change sigN 257 g = 1 at hg_sig_257
  change actN 257 g 1 = 16 at hg_1_257
  change actN 257 g 16 = 256 at hg_16_257
  have hg_sig : sigN N g = 1 := by
    have hp := sigN_project (by decide : 257 ≤ N) g
    rw [hg_sig_257] at hp; omega
  have hg_1 : actN N g 1 = 16 := by
    have hp := actN_project (by decide : 257 ≤ N) g 1
    rw [hg_1_257] at hp; omega
  have hg_16 : actN N g 16 = 256 := by
    have hp := actN_project (by decide : 257 ≤ N) g 16
    rw [hg_16_257] at hp; omega
  let h := LTerm.dot f g
  have hh_sig : sigN N h = 1 := by
    rw [sigN_app, hg_sig, actN_fix (by omega : 1 < sigN N f)]
  have hh_0 : actN N h 0 = 0 := actN_fix (by omega)
  have hh_1 : actN N h 1 = 256 := by
    have ha := actN_app N f g 1
    rw [actN_fix (by omega : 1 < sigN N f), hg_1, h16] at ha
    exact ha
  have hh_256 : actN N h 256 = 65536 := by
    have ha := actN_app N f g 16
    rw [h16, hg_16, h256] at ha
    exact ha
  have hsm_h : evalL 65536 h ≤ 2 ^ 256 :=
    small_lift (N := N) (n := 8) (returns_tower 3) h (by omega) (by omega)
      (show actN N h (2 ^ 8) < N by change actN N h 256 < N; omega)
      (show actN N h (2 ^ 8) ≤ 2 ^ 8 * 2 ^ 8 by change actN N h 256 ≤ 65536; omega)
  have hh_unc : evalL N h = evalL 65536 h := unchanged (by omega) hh_256 (by decide)
  have hh_le : evalL N h ≤ 2 ^ 256 := hh_unc.trans_le hsm_h
  have hh_even : 2 ∣ evalL N h := by
    have := (sigN_at_table h (by decide : 1 ≤ N)).mp (by omega)
    simpa only [pow_one] using this
  have hh_lt : evalL N h < 2 ^ 256 := by
    by_contra! hge
    have heq : evalL N h = 2 ^ 256 := le_antisymm hh_le hge
    have h2 : 4 ∣ evalL N h := heq ▸ pow_dvd_pow 2 (by decide : 2 ≤ 256)
    have := (sigN_at_table h (by decide : 2 ≤ N)).mpr h2
    omega
  have hh_eq : evalL N h = 2 ^ 256 - 2 := by
    have hproj : actN 256 h 1 = 256 := by
      have hp := actN_project (by decide : 256 ≤ N) h 1
      rw [hh_1] at hp; exact hp
    have hres_h : evalL 256 h = evalL N h := by
      rw [← AppMovingObserver.evalL_residue (by decide : 256 ≤ N) h]
      exact positiveResidue_identity (evalL_range N h).1 hh_le
    have hcell_h : Width.cell 256 (evalL N h) 2 = 2 ^ 256 := by
      apply (hit_iff (by decide : 1 ≤ 256) ⟨(evalL_range N h).1, hh_le⟩).mpr
      have heq_w : evalL 256 (shiftWord (evalL N h - 1)) = evalL 256 h :=
        (numeral_at (evalL_range N h).1 hh_le).trans hres_h.symm
      rw [actN_eq_of_evalL_eq heq_w, hproj]
    exact even_hit_eq (by decide) (evalL_range N h).1 hh_lt hh_even hcell_h
  have hg_eval : evalL N g = 2 ^ 16 - 2 := by
    unfold g pairWord
    exact numeral_at (by decide) ((Nat.sub_le _ _).trans h2_16_le_N)
  have hcell_N : Width.cell N x (2 ^ 16 - 2) = 2 ^ 256 - 2 := by
    have : evalL N h = Width.cell N x (2 ^ 16 - 2) := by
      change value (2 ^ N) (evalL N f) (evalL N g) = _
      rw [hg_eval]
    exact this.symm.trans hh_eq
  -- Step 3: Project to level 257 and use small_lift + run_up_to to pin x = 2^256 - 2^16
  have hx_inN : In N x := ⟨hx_pos, hx_le.trans h2_256_le_N⟩
  have hg_inN : In N (2 ^ 16 - 2) := ⟨by decide, (Nat.sub_le _ _).trans h2_16_le_N⟩
  have hcell_257 : Width.cell 257 x (2 ^ 16 - 2) = 2 ^ 256 - 2 := by
    have hred := Width.reduce (m := 257) (n := N) (by decide) hx_inN hg_inN
    have hpos_m2 : 0 < 2 ^ 256 - 2 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 2 < 2 ^ 16) h2_16_le_256)
    unfold red at hred
    rw [hcell_N,
      positiveResidue_identity hpos_m2 ((Nat.sub_le _ _).trans h2_256_le_257),
      positiveResidue_identity hx_pos (hx_le.trans h2_256_le_257),
      positiveResidue_identity (by decide) ((Nat.sub_le _ _).trans (h2_16_le_256.trans h2_256_le_257))] at hred
    exact hred.symm
  have hdiv_rem : 2 ^ 16 ∣ 2 ^ 256 - x := Nat.dvd_sub (pow_dvd_pow 2 (by decide)) hd16
  have hge16_rem : 2 ^ 16 ≤ 2 ^ 256 - x := Nat.le_of_dvd (Nat.sub_pos_of_lt hx_lt) hdiv_rem
  have hx_add16 : x + 2 ^ 16 ≤ 2 ^ 256 := Nat.add_comm (2 ^ 16) x ▸ Nat.add_le_of_le_sub hx_lt.le hge16_rem
  have hhit_257 : ∀ j, 0 < j → j < 2 ^ 16 - 2 → Hit 257 (x + j) 16 := by
    intro j hj0 hjlt
    have hz_lt : x + j < 2 ^ 256 := lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hjlt (Nat.sub_le _ _)) x) hx_add16
    have hz_in : In 257 (x + j) := ⟨Nat.add_pos_left hx_pos j, hz_lt.le.trans h2_256_le_257⟩
    apply (hit_iff (by decide : 16 ≤ 257) hz_in).mpr
    let w := shiftWord (x + j - 1)
    have hw_eval : evalL 257 w = x + j := numeral_at hz_in.1 hz_in.2
    have hwsig : sigN 257 w < 16 := by
      apply lt_of_not_ge
      rw [sigN_at_table w (by decide : 16 ≤ 257), hw_eval]
      intro hd
      have : 2 ^ 16 ∣ j := (Nat.dvd_add_iff_right hd16).mpr hd
      have := Nat.le_of_dvd hj0 this
      omega
    have hw0 : actN 257 w 0 < 16 := by
      apply lt_of_not_ge
      rw [actN, sigN_at_table _ (by decide : 16 ≤ 257)]
      change ¬ 2 ^ 16 ∣ value (2 ^ 257) (evalL 257 w) 1
      rw [hw_eval, (value_source (2 ^ 257)).first hz_in.1 (hz_lt.trans h2_256_lt_257)]
      intro hd
      have : 2 ^ 16 ∣ j + 1 := (Nat.dvd_add_iff_right hd16).mpr (by rwa [Nat.add_assoc] at hd)
      have := Nat.le_of_dvd (by omega) this
      omega
    by_contra hne
    have hlt : actN 257 w 16 < 257 := lt_of_le_of_ne (sigN_le _ _) hne
    have hsm := small_lift (N := 257) (n := 4) (returns_tower 2) w hwsig hw0
      (show actN 257 w (2 ^ 4) < 257 by change actN 257 w 16 < 257; exact hlt)
      (show actN 257 w (2 ^ 4) ≤ 2 ^ 4 * 2 ^ 4 by change actN 257 w 16 ≤ 256; omega)
    change evalL 256 w ≤ 2 ^ 16 at hsm
    have he256 : evalL 256 w = x + j := numeral_at hz_in.1 hz_lt.le
    rw [he256] at hsm
    have : 2 ^ 16 < x + j := lt_of_le_of_lt hx_ge (Nat.lt_add_of_pos_right hj0)
    exact not_lt_of_ge hsm this
  have hrun_257 : Width.cell 257 x (2 ^ 16 - 2) = x + (2 ^ 16 - 2) :=
    run_up_to (m := 257) (p := 16) (x := x) (i := 2 ^ 16 - 2)
      ⟨hx_pos, hx_le.trans h2_256_le_257⟩
      hd16 ((Nat.add_le_add_left (Nat.sub_le _ _) x).trans (hx_add16.trans h2_256_le_257))
      (by decide) (by decide) hhit_257
  have hx_eq : x = 2 ^ 256 - 2 ^ 16 := by
    have h1 : x + (2 ^ 16 - 2) = 2 ^ 256 - 2 := hrun_257.symm.trans hcell_257
    have h2 : (x + (2 ^ 16 - 2)) + 2 = 2 ^ 256 := by
      rw [h1, Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 2 ^ 16) h2_16_le_256)]
    have h3 : x + 2 ^ 16 = 2 ^ 256 := by
      rw [← h2, Nat.add_assoc, Nat.sub_add_cancel (by decide : 2 ≤ 2 ^ 16)]
    exact (Nat.eq_sub_of_add_eq h3)
  -- Step 4: Strict monotonicity on [1, 2^16 - 2] at level N forces Width.cell N (2^256 - 16) (2^256 - 2^16 + 1) = 2^256 - 15
  have hbelow : ∀ j, 1 ≤ j → j < 2 ^ 16 - 2 → Width.cell N x j < 2 ^ N := by
    intro j hj1 hjlt
    have hj_inN : In N j := ⟨by omega, (le_trans (by omega : j ≤ 2 ^ 16) h2_16_le_N)⟩
    rcases (hx_inN.mul hj_inN).2.eq_or_lt with heq | hlt
    · exfalso
      have hx_ltN : x < 2 ^ N := hx_lt.trans h2_256_lt_N
      obtain ⟨m, _, hm_hit⟩ := exists_first_hit hx_pos hx_ltN
      have hbef : Width.cell N x (2 ^ (N - 1)) = 2 ^ N := hit_before hx_ltN (by decide) hx_inN
      have hm_dvd : m ∣ 2 ^ (N - 1) :=
        (hit_iff_dvd hx_pos hx_ltN.le hm_hit (Nat.two_pow_pos _)
          (Nat.pow_le_pow_right (by decide) (by decide))).mp hbef
      have hmj : m ∣ j := (hit_iff_dvd hx_pos hx_ltN.le hm_hit (by omega) hj_inN.2).mp heq
      have hm_le : m ≤ j := Nat.le_of_dvd (by omega) hmj
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨r, _, rfl⟩
      have hr_lt : r < 16 := by
        by_contra! hge
        have : 2 ^ 16 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
        omega
      have hdvd16 : 2 ^ r ∣ 2 ^ 16 := pow_dvd_pow 2 hr_lt.le
      have hsat16 : Width.cell N x (2 ^ 16) = 2 ^ N :=
        (hit_iff_dvd hx_pos hx_ltN.le hm_hit (by decide) h2_16_le_N).mpr hdvd16
      have hact16 : actN N f 16 = N := by
        rw [actN_eq_of_evalL_eq (show evalL N f = evalL N (shiftWord (x - 1)) from (numeral_at hx_inN.1 hx_inN.2).symm)]
        exact (hit_iff (by decide : 16 ≤ N) hx_inN).mp hsat16
      omega
    · exact hlt
  have hstrict := cell_strict_run (hx := hx_inN) (by decide : 1 ≤ 2 ^ 16 - 2)
    ((Nat.sub_le _ _).trans h2_16_le_N) hbelow (hcell_N.trans (hrun_257.symm.trans hcell_257).symm)
  have hstep1 : Width.cell N x (2 ^ 16 - 16) = 2 ^ 256 - 16 := by
    rw [hstrict (2 ^ 16 - 16) (by decide) (by decide), hx_eq]
    have h1 : 2 ^ 256 - 2 ^ 16 + (2 ^ 16 - 16) + 16 = 2 ^ 256 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel (by decide : 16 ≤ 2 ^ 16), Nat.sub_add_cancel h2_16_le_256]
    exact Nat.eq_sub_of_add_eq h1
  have hstep2 : Width.cell N x (2 ^ 16 - 15) = 2 ^ 256 - 15 := by
    rw [hstrict (2 ^ 16 - 15) (by decide) (by decide), hx_eq]
    have h1 : 2 ^ 256 - 2 ^ 16 + (2 ^ 16 - 15) + 15 = 2 ^ 256 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel (by decide : 15 ≤ 2 ^ 16), Nat.sub_add_cancel h2_16_le_256]
    exact Nat.eq_sub_of_add_eq h1
  have hcontra_eq : Width.cell N (2 ^ 256 - 16) (2 ^ 256 - 2 ^ 16 + 1) = 2 ^ 256 - 15 := by
    have hx_ltN : x < 2 ^ N := hx_lt.trans h2_256_lt_N
    have hnext := (value_source (2 ^ N)).next hx_pos hx_ltN (by decide : 0 < 2 ^ 16 - 16)
      (lt_of_lt_of_le (by decide : 2 ^ 16 - 16 < 2 ^ 16) h2_16_le_N)
    change Width.cell N x (2 ^ 16 - 15) = Width.cell N (Width.cell N x (2 ^ 16 - 16)) (x + 1) at hnext
    rw [hstep1, hstep2, hx_eq] at hnext
    exact hnext.symm
  -- Step 5: Contradiction with pairWord_four_tower (k = 2)
  have hp4 := pairWord_four_tower (k := 2) (by decide)
  change sigN N (pairWord 4 256) = 4 ∧ actN N (pairWord 4 256) 4 = 256 ∧
    actN N (pairWord 4 256) 16 = 65536 at hp4
  let y := 2 ^ 256 - 16
  have hy_pos : 0 < y := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 16 < 2 ^ 16) h2_16_le_256)
  have hy_inN : In N y := ⟨hy_pos, (Nat.sub_le _ _).trans h2_256_le_N⟩
  have hhit17 : Hit N y 17 := by
    apply (hit_iff (by decide : 17 ≤ N) hy_inN).mpr
    have hle : actN N (pairWord 4 256) 17 ≤ N := sigN_le _ _
    by_contra hne
    have hst := actN_strict_active (a := pairWord 4 256) (by decide : 16 < 17)
      (hp4.2.2.trans_lt (by decide))
    change actN N (pairWord 4 256) 17 ≠ N at hne
    omega
  have hcol_pos : 0 < 2 ^ 256 - 2 ^ 16 + 1 := Nat.succ_pos _
  have hcol_leN : 2 ^ 256 - 2 ^ 16 + 1 ≤ 2 ^ N :=
    ((Nat.add_le_add_left (by decide : 1 ≤ 2 ^ 16) (2 ^ 256 - 2 ^ 16)).trans
      (Nat.sub_add_cancel h2_16_le_256).le).trans h2_256_le_N
  have hred17 : red 17 (2 ^ 256 - 2 ^ 16 + 1) = 2 ^ 16 + 1 := by
    have hmod : 2 ^ 256 - 2 ^ 16 + 1 ≡ 2 ^ 16 + 1 [MOD 2 ^ 17] := by
      have hd : 2 ^ 17 ∣ 2 ^ 256 := pow_dvd_pow 2 (by decide)
      have h1 : (2 ^ 256 - 2 ^ 16 + 1) + 2 ^ 16 = 2 ^ 256 + 1 := by
        rw [Nat.add_right_comm, Nat.sub_add_cancel h2_16_le_256]
      have h2 : (2 ^ 16 + 1) + 2 ^ 16 = 2 ^ 17 + 1 := by decide
      have h3 : 2 ^ 256 + 1 ≡ 2 ^ 17 + 1 [MOD 2 ^ 17] :=
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm).add_right 1
      exact Nat.ModEq.add_right_cancel' (2 ^ 16) (by rw [h1, h2]; exact h3)
    rw [red_eq hcol_pos (by decide) hmod]
    exact positiveResidue_identity (by decide) (by decide)
  have hper := hhit17.period hy_inN ⟨hcol_pos, hcol_leN⟩
  rw [hred17] at hper
  -- Width.cell N y (2^16) = 2^65536
  have hval16 : Width.cell N y (2 ^ 16) = 2 ^ 65536 := by
    have hd65536 : 2 ^ 65536 ∣ Width.cell N y (2 ^ 16) := by
      have := (sigN_at_table (.dot (pairWord 4 256) (dyadic 16)) (by decide : 65536 ≤ N)).mp
        (by change 65536 ≤ actN N (pairWord 4 256) 16; omega)
      change 2 ^ 65536 ∣ value (2 ^ N) (evalL N (pairWord 4 256)) (evalL N (dyadic 16)) at this
      have hy_eval : evalL N (pairWord 4 256) = y := numeral_at hy_inN.1 hy_inN.2
      rw [hy_eval, dyadic_eval,
        positiveResidue_identity (Nat.two_pow_pos _) h2_16_le_N] at this
      exact this
    have hltN : Width.cell N y (2 ^ 16) < 2 ^ N := by
      rcases (hy_inN.mul (In.pow (by decide : 16 ≤ N))).2.eq_or_lt with heq | hlt
      · exfalso
        have hsat : actN N (pairWord 4 256) 16 = N := (hit_iff (by decide : 16 ≤ N) hy_inN).mp heq
        omega
      · exact hlt
    have hpos : 0 < Width.cell N y (2 ^ 16) := (hy_inN.mul (In.pow (by decide : 16 ≤ N))).1
    obtain ⟨c, hc⟩ := hd65536
    have hc1 : c = 1 := by
      have h2N : 2 ^ N = 2 ^ 65536 * 2 := pow_succ 2 65536
      have hc_pos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hp
        · exact absurd (hc.trans (Nat.mul_zero _)) hpos.ne'
        · exact hp
      have hc_lt : c < 2 := by
        by_contra! hge
        have hmul : 2 ^ 65536 * 2 ≤ 2 ^ 65536 * c := Nat.mul_le_mul_left (2 ^ 65536) hge
        rw [← h2N, ← hc] at hmul
        exact not_lt_of_ge hmul hltN
      omega
    rw [hc, hc1, mul_one]
  -- Width.cell N y (2^16 + 1) > 2^65536 > 2^256 - 15
  have hy_ltN : y < 2 ^ N := (Nat.sub_le _ _).trans_lt h2_256_lt_N
  have hnext16 := (value_source (2 ^ N)).next hy_inN.1 hy_ltN (by decide : 0 < 2 ^ 16)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  change Width.cell N y (2 ^ 16 + 1) = Width.cell N (Width.cell N y (2 ^ 16)) (y + 1) at hnext16
  rw [hval16] at hnext16
  have hbig : 2 ^ 65536 < Width.cell N y (2 ^ 16 + 1) := by
    rw [hnext16]
    exact (value_range (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) (by decide))
      (Nat.succ_pos _) (Nat.succ_le_of_lt hy_ltN)).2.2
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  have hlt256 : 2 ^ 256 - 15 < 2 ^ 65536 :=
    (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
  rw [hper] at hcontra_eq
  exact (hlt256.trans hbig).ne hcontra_eq.symm

theorem force_short_two : Force.short 2 = false := by
  by_contra h
  have ht : Force.short 2 = true := by revert h; cases Force.short 2 <;> simp
  exact not_triple_16_256_65536 ht

theorem force_start_two : Force.start 2 = 256 := by
  unfold Force.start
  rw [force_short_two]
  rfl

end CaseTwo

/-! ## Section 4: Consequences for the Raised Family at `n = 4*d` -/

section RaisedAtFourD

/-- For `d = 2` and any `Frame q 2` with `8 ≤ q` (e.g. `Range 16 2 8`), `Fork q 2 8` holds
unconditionally via `Scale.triple` applied to `triple_4_16_256`. -/
theorem fork_d2 {q : ℕ} (h : Frame q 2) (hq : 8 ≤ q) : Fork q 2 8 := by
  obtain ⟨j, hj⟩ := h.base
  have hdvd : 2 ^ 3 ∣ q := by
    rw [hj]
    exact pow_dvd_pow 2 (exp_le (by rw [← hj]; exact hq))
  have hs : Scale q 8 := Scale.divides hdvd
  have ht : Triple (2 ^ 2) (2 ^ 4) (2 ^ 8) := triple_4_16_256
  simpa [Fork] using hs.triple ht (by decide) (by decide) le_rfl

/-- For `d = 2` and any `Frame q 2` with `8 ≤ q`, the first fork is attained at `2^(q + 8)`. -/
theorem firstFork_d2 {q : ℕ} (h : Frame q 2) (hq : 8 ≤ q) : FirstFork q 2 (2 ^ (q + 8)) := by
  refine ⟨⟨pow_le (by omega), fork_d2 h hq⟩, ?_⟩
  rintro z ⟨_, htr⟩
  exact triple_ge_four h htr

/-- For `d = 2` (`Range q 2 8`), `Window q 2 8 i` holds vacuously for every `i < 2`,
because every `Slice q 2 z x` already satisfies `Base q 2 1 x` (and hence `Base q 2 0 x`). -/
theorem window_d2_vacuous {q i : ℕ} (hi : i < 2) : Window q 2 8 i := by
  intro z x _ _ lo hbad
  exact (hbad (base_mono (by omega : i ≤ 1) lo.1.2.2.1)).elim

/-- At `n = 4*d` (`4*d ≤ q`, `i < d`), any bad `Slice q d (2^(q+4*d)) x` forces
`Fork q d (4*d)`, `FirstFork q d (2^(q+4*d))`, and `Low q d (2^(q+4*d)) x`. -/
theorem bad_at_four_forces_firstFork {q d i x : ℕ} (h : Range q d (4 * d)) (H : Leveled)
    (hq : 4 * d ≤ q) (hi : i < d) (s : Slice q d (2 ^ (q + 4 * d)) x) (hbad : ¬ Base q d i x) :
    Fork q d (4 * d) ∧ FirstFork q d (2 ^ (q + 4 * d)) ∧ Low q d (2 ^ (q + 4 * d)) x := by
  have hlo : 2 ^ (q + (d + d)) ≤ 2 ^ (q + 4 * d) := pow_le (by have := h.room; omega)
  have hhi : 2 ^ (q + 4 * d) < 2 ^ (q + 8 * d) := pow_lt (by have := h.room; omega)
  have hfork : Fork q d (4 * d) := slice_triple_of_bad h H hlo hhi s hi hbad
  have hf : FirstFork q d (2 ^ (q + 4 * d)) :=
    ⟨⟨hlo, hfork⟩, fun z ⟨_, htr⟩ => triple_ge_four h.toFrame htr⟩
  have hlow : Low q d (2 ^ (q + 4 * d)) x :=
    bad_at_firstFork_is_low h H hq hf hhi s hi hbad
  exact ⟨hfork, hf, hlow⟩

/-- Single-height `Slice` characterization of `Window q d (4*d) i`: every bad `Slice`
at `2^(q+4*d)` must be beaten by a strictly smaller good `Low` row at `2^(q+4*d)`. -/
theorem window_four_iff_slice {q d i : ℕ} (h : Range q d (4 * d)) (H : Leveled)
    (hq : 4 * d ≤ q) (hi : i < d) :
    Window q d (4 * d) i ↔
      ∀ x, Slice q d (2 ^ (q + 4 * d)) x → ¬ Base q d i x →
        ∃ y < x, Low q d (2 ^ (q + 4 * d)) y ∧ Base q d i y := by
  rw [window_four_iff h H hi]
  constructor
  · intro hw x sx hbad
    obtain ⟨_, _, hlow⟩ := bad_at_four_forces_firstFork h H hq hi sx hbad
    exact hw x hlow hbad
  · intro hs x hlow hbad
    exact hs x hlow.1 hbad

end RaisedAtFourD

end LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.not_triple_2_4_16
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_zero
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.pairWord_four_tower
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.triple_4_16_256
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_one
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.not_triple_16_256_65536
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_two
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.fork_d2
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.firstFork_d2
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.window_d2_vacuous
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.bad_at_four_forces_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.window_four_iff_slice
