import LogicUnity.CrossRepo.GeminiWitnessForwardBand
import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent
import LogicUnity.CrossRepo.RealizeTapePointwiseOriginGrowth

/-!
# WITNESSES (F): Pre-Cut Ceiling, Quantitative `Triple`-Lift, and Window Lift Obstruction
  at and below `FirstFork` (`Raised` Family)

Building directly on `GeminiWitnessForwardBand`, `RealizeCompletionRaisedPersistent`,
and `RealizeTapePointwiseOriginGrowth`, this module establishes four new structural
results on the `Window q d n (d - 1)` competition (`4 * d ≤ n < 8 * d`, A-R2457):

1. **Pre-Cut Anatomy (`PreCutAnatomy`)**:
   - Below `FirstFork q d z₀` (and below `2^(q+8*d)`, with `4*d ≤ q`), **every**
     `Slice q d z x` (good or bad) has strict pre-cut ceiling
     `actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) < 2^(q + 2*d)`
     (`precut_lt_cut_below_firstFork`).
   - Conversely, any `Slice` below `2^(q+8*d)` whose pre-cut reaches `2^(q+2*d)`
     forces `Triple (2^(q+d)) (2^(q+2*d)) z` and `2^(q+4*d) ≤ z`
     (`cut_crossing_forces_triple`).
   - At `z₀ < 2^(q+8*d)`, any `Slice q d z₀ x` (good or bad) crossing `2^(q+2*d)`
     before `2^(q+d)` is automatically `Low`, hits `2^(q+2*d)` exactly at some
     `b ∈ (2^(q+1), 2^(q+d))`, and has bit `2^(q+2*d)` equal to `0`
     (`cut_crossing_at_firstFork_is_low`). If `x` is tight (`Base q d (d - 1) x`),
     `b` lies strictly in the last dyadic half `(2^(q+(d-1)), 2^(q+d))`
     (`good_cut_crossing_hits_last_half`).

2. **Quantitative `Triple`-Lift (`TripleLift`)**:
   - Strengthening `Range.before_any` to an explicit `Triple` condition: for any
     `Slice q d z x` (`2^(q+2*d) ≤ z < p`) with pre-cut `r`, whenever `Triple r z p`
     holds, there is a `Low` row `(t', y')` with `z < t' ≤ p` and `Same q d x y'`
     (`slice_lift_of_triple`, `slice_lift_low_of_triple`).
   - For the shifted seed `move (2^(q+2*d)) z (seed q d)`, the pre-cut equals a
     height-independent constant `seedPreCut q d ∈ (2^(q+d+(d-1)), 2^(q+2*d))`
     (`seedPreCut_bounds`, `move_seed_preCut`), so `Triple (seedPreCut q d) z p`
     produces a tight `Low` row strictly above `z` and `≤ p`
     (`seed_lift_low_of_triple`).

3. **Window Lift Obstruction (`WindowLiftObstruction`)**:
   - Via `Triple.far`, any `Triple r z (2^k)` with `0 < r` and `2^(k-1) < z < 2^k`
     unconditionally forces `z < 2 * r` (`window_triple_forces_half`).
   - Consequently, `seedPreCut q d` can **never** lift across any dyadic window
     `(2^(q+n-1), 2^(q+n)]` with `2*d + 2 ≤ n` (`seed_lift_blocked_in_window`), nor
     can any `Slice` below `FirstFork` (`below_firstFork_lift_blocked_in_window`).
   - At `FirstFork q d z₀` inside `(2^(q+n-1), 2^(q+n))`, lifting a tight `Slice` `y`
     via `Triple r z₀ (2^(q+n))` requires `z₀ < 2 * r`, forces `Low q d z₀ y`,
     forces an exact cut hit in `(2^(q+(d-1)), 2^(q+d))`, and forces bit `2^(q+2*d)`
     of `y` to be `0` (`good_at_firstFork_lift_requires_low_and_cut`).

4. **Top-of-Window `FirstFork` Collapse (`FirstForkBoundary`)**:
   - When `z₀ = 2^(q+n)` (`4*d ≤ n < 8*d`, `4*d ≤ q`), `Window q d n i` collapses
     to same-height competition at `z₀` (`window_at_firstFork_top_iff`).
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open AppFiniteCriticalAction RealizeFiniteOrbits AppFiniteSourceSupply
open Proofs.III25
open RealizeLaverLimit (numeral_at)
open RealizeTapePointwise (Triple triple_iff Returns PosCross Scale pow_lt pow_le exp_lt exp_le
  jump_pow returns_pow pairWord)
open LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.CrossRepo.RealizeCompletion.Raised
open LogicUnity.CrossRepo.GeminiWitnessForwardBand

section Helpers

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

private theorem frame_four_dvd_local (r : Frame q d) (hq : 4 * d ≤ q) :
    4 * d ∣ q := by
  obtain ⟨a, ha⟩ := r.base
  obtain ⟨k, hk⟩ := r.gap
  have h4 : 4 * d = 2^(k + 2) := by
    rw [hk, pow_succ, pow_succ]
    omega
  rw [ha, h4] at hq ⊢
  exact pow_dvd_pow 2 (exp_le hq)

private theorem returns_hit_cross_local {c y : ℕ} (h : Returns x c)
    (u : (initial H).act f c < y) (w : y ≤ (initial H).act f (x - 1)) :
    ∃ a b, c ≤ a ∧ a < b ∧ b < x ∧
      (initial H).act f a < y ∧ y ≤ (initial H).act f b ∧
      Triple ((initial H).act f a) ((initial H).act f b) ((initial H).act f x) := by
  induction h with
  | last =>
    rw [Nat.add_sub_cancel] at w
    exact (u.not_ge w).elim
  | @step c b x g t r ih =>
    rcases lt_or_ge ((initial H).act f b) y with e | e
    · obtain ⟨a', b', ha', hab', hbx', hau', hbu', htr'⟩ := ih e w
      exact ⟨a', b', g.le.trans ha', hab', hbx', hau', hbu', htr'⟩
    · exact ⟨c, b, le_rfl, g, r.lt, u, e, carry_triple t f⟩

private theorem slice_action_local (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (s : Slice q d z x) :
    let w := shiftWord (x - 1)
    let f := term (initial H) (root H) w
    (initial H).crit f = 2^q ∧
    (initial H).act f 0 = 0 ∧
    (initial H).act f (2^q) = 2^(q + d) ∧
    (initial H).act f (2^(q + d)) = z ∧
    ∀ j < d, Base q d j x ↔ (initial H).act f (2^(q + j)) = 2^(q + d + j) := by
  intro w f
  have hroom := h.room
  have hstart : 2^(q + d + 1) < z := h.inside.trans_le hlo
  have howner : 2^(q + d) < z := (pow_lt (Nat.lt_succ_self _)).trans hstart
  have hxz : evalL (z + 1) w = x :=
    numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have ha1 : AtBase w q d 1 :=
    (base_at (hstart.trans (Nat.lt_succ_self z))).mp (by rw [hxz]; exact s.2.2.1)
  have hfloor := h.floor.winner_ok H
  have hfl_twice := hfloor.twice h.toFrame (by omega)
  have hfl_res := hfloor.residue h.toFrame (hfl_twice 1 hroom)
  have heq : evalL (2^(q + d + 1) + 1) w =
      evalL (2^(q + d + 1) + 1) (selected q d (d + d)) :=
    Nat.add_right_cancel (ha1.trans hfl_res.symm)
  have hq_lt : 2^q < 2^(q + d + 1) + 1 := Nat.lt_succ_of_le (pow_le (by omega))
  have hcrit : (initial H).crit f = 2^q :=
    (finite_critical H (w := w) hq_lt).mp
      ((RoadWitnessRigid.same_residue heq).1.trans
        ((finite_critical H hq_lt (w := selected q d (d + d))).mpr hfloor.1.choose_spec))
  have h0 : (initial H).act f 0 = 0 :=
    (initial H).crit_fix f 0 ((Nat.two_pow_pos _).trans_eq hcrit.symm)
  have h1 : (initial H).act f (2^q) = 2^(q + d) :=
    same_image H heq hq_lt.le (Nat.lt_succ_of_le (pow_le (Nat.le_succ _))) hfloor.first
  have hact_end : actN (z + 1) w (2^(q + d)) = z :=
    (cell howner.le).mpr (by rw [hxz]; exact s.2.2.2)
  have hend : (initial H).act f (2^(q + d)) = z :=
    (finite_image H (howner.le.trans (Nat.le_succ _)) (Nat.lt_succ_self z)).mp hact_end
  refine ⟨hcrit, h0, h1, hend, fun j hj => ?_⟩
  have hbj : 2^(q + d + j) < z + 1 :=
    ((h.toFrame.below hj).trans_le hlo).trans (Nat.lt_succ_self z)
  have hqj : 2^(q + j) ≤ z + 1 :=
    (pow_le (by omega)).trans hbj.le
  rw [← hxz, h.image_iff H hj hbj ha1, finite_image H hqj hbj]

private theorem cross_to_triple_below_eight_local (r : Frame q d) (hq : 4 * d ≤ q)
    (hc : Cross (2^(q + d)) (2^(q + (d + d))) z) (hlt : z < 2^(q + 8 * d)) :
    Triple (2^(q + d)) (2^(q + (d + d))) z := by
  have hdvd : d ∣ q + d := dvd_add r.divides (dvd_refl _)
  obtain ⟨k, hk⟩ := r.gap
  have h2d : 2^(k + 1) = d + d := by rw [pow_succ, ← hk, Nat.mul_two]
  have h4dvd : 2^(k + 1 + 1) ∣ q := by
    have h4 := frame_four_dvd_local r hq
    have h4eq : 2^(k + 1 + 1) = 4 * d := by rw [pow_succ, h2d]; omega
    rwa [h4eq]
  rw [← Nat.add_assoc] at hc ⊢
  apply hc.at_cut (p := q) r.gap hdvd (Nat.le_add_right ..)
    (by rw [h2d]; have := r.room; omega) (by rw [h2d]; omega) h4dvd (Nat.zero_lt_succ k)
  have h8 : q + 2^(k + 1 + 2) = q + 8 * d := by
    rw [pow_succ, pow_succ, h2d]; omega
  rwa [h8]

/-- Finite-action pre-cut equals `initial H` pre-cut for any `Slice q d z x`. -/
private theorem slice_precut_eq (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (s : Slice q d z x) :
    actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) =
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) := by
  obtain ⟨_, _, _, hend, _⟩ := slice_action_local h H hlo s
  have hpred : 2^(q + d) - 1 < 2^(q + d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hltz : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) < z :=
    ((initial H).act_strictMono _ hpred).trans_eq hend
  have hble : 2^(q + d) - 1 ≤ z + 1 :=
    (Nat.sub_le _ _).trans ((pow_le (by omega)).trans (hlo.trans (Nat.le_succ _)))
  exact (finite_image H hble (hltz.trans (Nat.lt_succ_self _))).mpr rfl

end Helpers

/-! ## Section 1: Pre-Cut Anatomy Below and At `FirstFork` (`PreCutAnatomy`) -/

section PreCutAnatomy

variable {H : Leveled} {q d n i z z₀ x : ℕ}

/-- Any `Slice q d z x` below `2^(q+8*d)` (`4*d ≤ q`) whose pre-cut reaches `2^(q+2*d)`
forces `Triple (2^(q+d)) (2^(q+2*d)) z` and hence `2^(q+4*d) ≤ z`. -/
theorem cut_crossing_forces_triple (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (s : Slice q d z x)
    (hcross : 2^(q + (d + d)) ≤ actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) :
    Triple (2^(q + d)) (2^(q + (d + d))) z ∧ 2^(q + 4 * d) ≤ z := by
  obtain ⟨_, _, h1, hend, _⟩ := slice_action_local h H hlo s
  have hcross' : 2^(q + (d + d)) ≤
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) := by
    rwa [← slice_precut_eq h H hlo s]
  have hlt_cut : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^q) <
      2^(q + (d + d)) := by
    rw [h1]; exact pow_lt (by have := h.room; omega)
  obtain ⟨a, b, hqa, _, hbx, hau, hbu, htr⟩ :=
    returns_hit_cross_local h.toFrame.source hlt_cut hcross'
  have hact_a_ge : 2^(q + d) ≤
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) a := by
    rw [← h1]; exact ((initial H).act_strictMono _).monotone hqa
  have hact_b_lt : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) b < z :=
    ((initial H).act_strictMono _ hbx).trans_eq hend
  rw [hend] at htr
  have hcr : Cross (2^(q + d)) (2^(q + (d + d))) z :=
    ⟨_, hact_a_ge, hau, _, hbu, hact_b_lt, htr⟩
  have htr' := cross_to_triple_below_eight_local h.toFrame hq hcr hhi
  exact ⟨htr', triple_ge_four h.toFrame htr'⟩

/-- Strict pre-cut ceiling below `FirstFork`: for **every** `Slice q d z x` (good or bad)
with `2^(q+2*d) ≤ z < min z₀ (2^(q+8*d))` and `4*d ≤ q`,
`actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) < 2^(q + 2*d)`. -/
theorem precut_lt_cut_below_firstFork (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀)
    (hlo : 2^(q + (d + d)) ≤ z) (hlt0 : z < z₀) (hlt8 : z < 2^(q + 8 * d))
    (s : Slice q d z x) :
    actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) < 2^(q + (d + d)) := by
  by_contra! hge
  obtain ⟨htr, _⟩ := cut_crossing_forces_triple h H hq hlo hlt8 s hge
  exact hlt0.not_ge (hf.2 ⟨hlo, htr⟩)

/-- At `FirstFork q d z₀` (`z₀ < 2^(q+8*d)`, `4*d ≤ q`), **any** `Slice q d z₀ x`
(good or bad) whose pre-cut reaches `2^(q+2*d)` is automatically `Low`, hits `2^(q+2*d)`
exactly at some `b ∈ (2^(q+1), 2^(q+d))`, and has bit `2^(q+2*d)` equal to `0`. -/
theorem cut_crossing_at_firstFork_is_low (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (s : Slice q d z₀ x)
    (hcross : 2^(q + (d + d)) ≤ actN (z₀ + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) :
    Low q d z₀ x ∧
    (∃ b, 2^(q + 1) < b ∧ b < 2^(q + d) ∧
      actN (z₀ + 1) (shiftWord (x - 1)) b = 2^(q + (d + d))) ∧
    PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
      PositiveResidue (2^(2^(q + (d + d)))) x := by
  have h2lt : 2^(q + (d + d)) < z₀ :=
    (pow_lt (by have := h.room; omega)).trans_le (firstFork_ge_four h.toFrame hf)
  obtain ⟨_, _, h1, hend, hbase⟩ := slice_action_local h H hf.1.1 s
  have hcross' : 2^(q + (d + d)) ≤
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) := by
    rwa [← slice_precut_eq h H hf.1.1 s]
  have hroof : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d)) <
      2^(q + 8 * d) := hend.trans_lt hlt8
  obtain ⟨b, _, hbx, hbeq⟩ := bad_hits_cut_exact_pred h.toFrame hq h1 hcross' hroof
  have hact1 : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + 1)) =
      2^(q + d + 1) := (hbase 1 h.room).mp s.2.2.1
  have hb_gt1 : 2^(q + 1) < b := by
    by_contra! hle1
    have hmono := ((initial H).act_strictMono
      (term (initial H) (root H) (shiftWord (x - 1)))).monotone hle1
    rw [hact1, hbeq] at hmono
    exact h.inside.not_ge hmono
  have hbleM : b ≤ z₀ + 1 :=
    hbx.le.trans ((pow_le (by omega)).trans (hf.1.1.trans (Nat.le_succ _)))
  have hhit : actN (z₀ + 1) (shiftWord (x - 1)) b = 2^(q + (d + d)) :=
    (finite_image H hbleM (h2lt.trans (Nat.lt_succ_self _))).mpr hbeq
  have hzero := slice_zero_bit_of_cut_hit h H h2lt s ⟨b, hhit⟩
  have hlow : Low q d z₀ x := by
    obtain ⟨t, hlt, hle, y, sy, hor, hmove⟩ := s.retract h.inside h2lt.le
    rcases hle.eq_or_lt with rfl | hlt_top
    · rcases hor with heq | hly
      · exact (h2lt.ne heq.symm).elim
      · rw [move_self] at hmove; subst hmove; exact ⟨sy, hly⟩
    · exfalso
      have hpre_y := precut_lt_cut_below_firstFork h H hq hf hlt hlt_top (hlt_top.trans hlt8) sy
      have hmw : evalL (z₀ + 1) (.dot (pairWord t z₀) (shiftWord (y - 1))) = x := by
        rw [move_word hlt_top sy.1 sy.2.1.le, ← hmove]
      have hxw : evalL (z₀ + 1) (shiftWord (x - 1)) = x :=
        numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
      have hsame := (RoadWitnessRigid.same_residue (hxw.trans hmw.symm)).2 (2^(q + d) - 1)
      obtain ⟨hc_p, _⟩ := RealizeTapePointwise.pair_actions hlt_top (Nat.lt_succ_self _)
      have hpred_lt_t : 2^(q + d) - 1 < t :=
        (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans
          ((pow_lt (by have := h.room; omega)).trans_le hlt)
      have happ := actN_app (z₀ + 1) (pairWord t z₀) (shiftWord (y - 1)) (2^(q + d) - 1)
      rw [actN_fix (hpred_lt_t.trans_eq hc_p.symm)] at happ
      have hproj : actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) =
          actN (t + 1) (shiftWord (y - 1)) (2^(q + d) - 1) :=
        project_hit hlt_top.le rfl (hpre_y.le.trans hlt)
      have hpre_lt_t : actN (t + 1) (shiftWord (y - 1)) (2^(q + d) - 1) < t :=
        hpre_y.trans_le hlt
      rw [hproj, actN_fix (hpre_lt_t.trans_eq hc_p.symm)] at happ
      rw [hsame, happ] at hcross
      exact hpre_y.not_ge hcross
  exact ⟨hlow, ⟨b, hb_gt1, hbx, hhit⟩, hzero⟩

/-- If a **good** (tight) `Slice q d z₀ y` at `FirstFork q d z₀` (`z₀ < 2^(q+8*d)`, `4*d ≤ q`)
crosses `2^(q+2*d)` before `2^(q+d)`, its exact cut-hitting input `b` lies strictly in the
last dyadic half `(2^(q + (d - 1)), 2^(q + d))`. -/
theorem good_cut_crossing_hits_last_half (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (s : Slice q d z₀ x) (hgood : Base q d (d - 1) x)
    (hcross : 2^(q + (d + d)) ≤ actN (z₀ + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) :
    ∃ b, 2^(q + (d - 1)) < b ∧ b < 2^(q + d) ∧
      actN (z₀ + 1) (shiftWord (x - 1)) b = 2^(q + (d + d)) := by
  obtain ⟨_, ⟨b, _, hbx, hhit⟩, _⟩ :=
    cut_crossing_at_firstFork_is_low h H hq hf hlt8 s hcross
  refine ⟨b, ?_, hbx, hhit⟩
  have hroom := h.room
  have h2lt : 2^(q + (d + d)) < z₀ :=
    (pow_lt (by omega)).trans_le (firstFork_ge_four h.toFrame hf)
  obtain ⟨_, _, _, _, hbase⟩ := slice_action_local h H hf.1.1 s
  have hlast : (initial H).act (term (initial H) (root H) (shiftWord (x - 1)))
      (2^(q + (d - 1))) = 2^(q + d + (d - 1)) :=
    (hbase (d - 1) (by omega)).mp hgood
  have hbleM : b ≤ z₀ + 1 :=
    hbx.le.trans ((pow_le (by omega)).trans (hf.1.1.trans (Nat.le_succ _)))
  have hbeq : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) b =
      2^(q + (d + d)) :=
    (finite_image H hbleM (h2lt.trans (Nat.lt_succ_self _))).mp hhit
  by_contra! hle
  have hmono := ((initial H).act_strictMono
    (term (initial H) (root H) (shiftWord (x - 1)))).monotone hle
  rw [hbeq, hlast] at hmono
  exact (pow_lt (show q + d + (d - 1) < q + (d + d) by omega)).not_ge hmono

end PreCutAnatomy

/-! ## Section 2: Quantitative `Triple`-Lift of `Slice`s to Strictly Higher `Low` Rows (`TripleLift`) -/

section TripleLift

variable {H : Leveled} {q d n i z p x : ℕ}

/-- Quantitative strengthening of `Range.before_any`: for any `Slice q d z x`
(`2^(q+2*d) ≤ z < p`), if `Triple r z p` holds for `r := actN (z+1) (shiftWord (x-1)) (2^(q+d)-1)`,
then there exists `y` with `Slice q d p y`, `y + 2^z < 2^p`, and `Same q d x y`. -/
theorem slice_lift_of_triple (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (hzp : z < p) (s : Slice q d z x)
    (htr : Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z p) :
    ∃ y, Slice q d p y ∧ y + 2^z < 2^p ∧ Same q d x y := by
  let w := shiftWord (x - 1)
  let B := 2^(q + d)
  let r := actN (z + 1) w (B - 1)
  have room := h.room
  have start := h.inside.trans_le hlo
  have own : B < 2^(q + d + 1) := pow_lt (Nat.lt_succ_self _)
  have lo : B < z := own.trans start
  have xz : evalL (z + 1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp
    (by rw [xz]; exact s.2.2.1)
  have roof : actN (z + 1) w B = z := (cell lo.le).mpr (by rw [xz]; exact s.2.2.2)
  have cut (k : ℕ) (e : k < B) : actN (z + 1) w k < z :=
    (actN_strict_active e ((actN_mono (z + 1) w e.le).trans_lt
      (roof.trans_lt (Nat.lt_succ_self _)))).trans_eq roof
  have rlow : r < z := cut _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have below (j : ℕ) (v : j < d) : 2^(q + j) < B - 1 := by
    have b := pow_le (show q + j + 1 ≤ q + d by omega)
    rw [pow_succ] at b
    have a := pow_le (show 1 ≤ q + j by have := h.wide; omega)
    change 2 ≤ 2^(q + j) at a
    unfold B
    omega
  have i₁ := (h.image_iff H room (start.trans (Nat.lt_succ_self _)) u).mp
    (by rw [xz]; exact s.2.2.1)
  have above : 2^(q + d + 1) < r := i₁.symm.trans_lt
    (actN_strict_active (below 1 room) (i₁.trans_lt (start.trans (Nat.lt_succ_self _))))
  have v := hzp.trans (Nat.lt_succ_self _)
  obtain ⟨g, c, m, e⟩ := (triple_iff (rlow.trans v) v (Nat.lt_succ_self _)).mp htr
  have wr : actN (p + 1) w (B - 1) = r := project_hit hzp.le rfl rlow.le
  have wz := project_hit hzp.le roof le_rfl
  have b : B - 1 < r := (Nat.sub_le _ _).trans_lt (own.trans above)
  have y := (RealizeRowSolver.split_order wr wz c m e b lo rlow (Nat.lt_succ_self _)).1
  have a := above.trans_eq c.symm
  have o := own.trans a
  have roof' := actN_app (p + 1) g w B
  rw [wz, e, actN_fix o] at roof'
  have u' := dot_base a u
  refine ⟨_, ⟨(evalL_range _ _).1, Nat.lt_of_add_right_lt y,
    (base_at (start.trans v)).mpr u', (cell (lo.trans hzp).le).mp roof'⟩, y, ?_⟩
  intro j mj
  have lt := pow_lt (Nat.add_lt_add_left mj q)
  have d₀ := cut _ lt
  have a₀ := ((h.toFrame.below mj).trans_le hlo).trans (Nat.lt_succ_self _)
  have a₁ := ((h.toFrame.below mj).trans_le hlo).trans v
  have j₀ : actN (p + 1) w (2^(q + j)) = actN (z + 1) w (2^(q + j)) :=
    project_hit hzp.le rfl d₀.le
  have j₁ := actN_app (p + 1) g w (2^(q + j))
  have i₀ : actN (z + 1) w (2^(q + j)) < r :=
    actN_strict_active (below j mj) (d₀.trans (Nat.lt_succ_self _))
  rw [actN_fix (lt.trans o), j₀, actN_fix (i₀.trans_eq c.symm)] at j₁
  rw [← xz, h.image_iff H mj a₀ u, h.image_iff H mj a₁ u', j₁]

/-- Retracting the lifted `Slice` yields a `Low` row strictly above `z` and `≤ p`
with the exact same `Base q d j` pattern for all `j < d`. -/
theorem slice_lift_low_of_triple (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (hzp : z < p) (s : Slice q d z x)
    (htr : Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z p) :
    ∃ t y, z < t ∧ t ≤ p ∧ Low q d t y ∧ Same q d x y := by
  obtain ⟨y0, sy0, hsmall, hsame0⟩ := slice_lift_of_triple h H hlo hzp s htr
  obtain ⟨t, htz, htp, y, sy, hor, hmove⟩ :=
    sy0.retract (h.inside.trans_le hlo) hzp.le
  have hlt_zt : z < t := by
    rcases htz.eq_or_lt with rfl | hgt
    · exfalso
      have hge : 2^p - 2^z < y0 := by
        rw [hmove]; exact (move_interval hzp sy.1 sy.2.1).1
      omega
    · exact hgt
  have hlow : Low q d t y := by
    rcases hor with rfl | hly
    · exact (hlt_zt.ne rfl).elim
    · exact ⟨sy, hly⟩
  refine ⟨t, y, hlt_zt, htp, hlow, ?_⟩
  intro j hj
  rw [hsame0 j hj, hmove]
  rcases htp.eq_or_lt with rfl | hltp
  · rw [move_self]
  · exact base_move hltp ((h.toFrame.below hj).trans_le (hlo.trans hlt_zt.le)) sy.1

/-- If `x` is tight (`∀ j < d, Base q d j x`) and `Triple r z p` holds, then there exists
a tight `Low` row `(t, y)` in `(z, p]` strictly beating every row at height `≤ z`. -/
theorem good_lift_beats_all_le (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (hzp : z < p) (s : Slice q d z x)
    (hgood : ∀ j < d, Base q d j x)
    (htr : Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z p) :
    ∃ t y, z < t ∧ t ≤ p ∧ Low q d t y ∧ (∀ j < d, Base q d j y) ∧
      ∀ z' x', z' ≤ z → Beats t y z' x' := by
  obtain ⟨t, y, hzt, htp, hlow, hsame⟩ := slice_lift_low_of_triple h H hlo hzp s htr
  exact ⟨t, y, hzt, htp, hlow, fun j hj => (hsame j hj).mp (hgood j hj),
    fun z' _ hz' => Or.inl (hz'.trans_lt hzt)⟩

/-- If `x` has `BreakAt q d i x` (`i < d`) and `Triple r z p` holds, then there exists
a `Low` row `(t, y)` in `(z, p]` with the exact same `BreakAt q d i y`. -/
theorem bad_lift_spawns_higher_bad (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (hzp : z < p) (s : Slice q d z x)
    (hid : i < d) (hbrk : BreakAt q d i x)
    (htr : Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z p) :
    ∃ t y, z < t ∧ t ≤ p ∧ Low q d t y ∧ BreakAt q d i y := by
  obtain ⟨t, y, hzt, htp, hlow, hsame⟩ := slice_lift_low_of_triple h H hlo hzp s htr
  refine ⟨t, y, hzt, htp, hlow, ?_, ?_⟩
  · intro j hj; exact (hsame j (hj.trans hid)).mp (hbrk.1 j hj)
  · intro hy; exact hbrk.2 ((hsame i hid).mpr hy)

/-- The canonical pre-cut value of `seed q d` at height `2^(q+2*d)`. -/
def seedPreCut (q d : ℕ) : ℕ :=
  actN (2^(q + (d + d)) + 1) (shiftWord (seed q d - 1)) (2^(q + d) - 1)

/-- Strict bounds on `seedPreCut q d`: `2^(q + d + (d - 1)) < seedPreCut q d < 2^(q + 2*d)`. -/
theorem seedPreCut_bounds (h : Range q d n) (H : Leveled) :
    2^(q + d + (d - 1)) < seedPreCut q d ∧ seedPreCut q d < 2^(q + (d + d)) := by
  have hroom := h.room
  have sseed : Slice q d (2^(q + (d + d))) (seed q d) :=
    (h.bottom_row H).mpr rfl
  obtain ⟨_, _, _, hend, hbase⟩ := slice_action_local h H le_rfl sseed
  have hgood : Base q d (d - 1) (seed q d) := by
    have hfl := h.floor.winner_ok H
    have htw := hfl.twice h.toFrame (by omega) (d - 1) (by omega)
    have hres := hfl.residue h.toFrame htw
    have hsel : evalL (2^(q + (d + d)) + 1) (selected q d (d + d)) = seed q d :=
      h.only H ((h.floor.fits H).mp hfl)
    have hbi : 2^(q + d + (d - 1)) < 2^(q + (d + d)) + 1 :=
      (h.toFrame.below (by omega)).trans (Nat.lt_succ_self _)
    rw [← hsel]
    exact (base_at hbi).mpr hres
  have hlast : (initial H).act (term (initial H) (root H) (shiftWord (seed q d - 1)))
      (2^(q + (d - 1))) = 2^(q + d + (d - 1)) :=
    (hbase (d - 1) (by omega)).mp hgood
  have hlt1 : 2^(q + (d - 1)) < 2^(q + d) - 1 := by
    have h1 : 2^(q + d) = 2 * 2^(q + (d - 1)) := by
      rw [show q + d = (q + (d - 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have h2 : 2 ≤ 2^(q + (d - 1)) := by
      have := h.wide
      exact pow_le (show 1 ≤ q + (d - 1) by omega)
    omega
  have hlt2 : 2^(q + d) - 1 < 2^(q + d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have heq := slice_precut_eq h H le_rfl sseed
  unfold seedPreCut
  rw [heq]
  constructor
  · rw [← hlast]; exact (initial H).act_strictMono _ hlt1
  · rw [← hend]; exact (initial H).act_strictMono _ hlt2

/-- The shifted seed `move (2^(q+2*d)) z (seed q d)` has pre-cut equal to `seedPreCut q d`
at every height `z ≥ 2^(q+2*d)`. -/
theorem move_seed_preCut (h : Range q d n) (H : Leveled) (hlo : 2^(q + (d + d)) ≤ z) :
    actN (z + 1) (shiftWord (move (2^(q + (d + d))) z (seed q d) - 1)) (2^(q + d) - 1) =
      seedPreCut q d := by
  rcases hlo.eq_or_lt with rfl | hlt
  · rw [move_self]; rfl
  · have sseed : Slice q d (2^(q + (d + d))) (seed q d) := (h.bottom_row H).mpr rfl
    have smove : Slice q d z (move (2^(q + (d + d))) z (seed q d)) :=
      sseed.transport h.inside hlt.le
    have hmw : evalL (z + 1) (.dot (pairWord (2^(q + (d + d))) z)
        (shiftWord (seed q d - 1))) = move (2^(q + (d + d))) z (seed q d) :=
      move_word hlt sseed.1 sseed.2.1.le
    have hxw : evalL (z + 1) (shiftWord (move (2^(q + (d + d))) z (seed q d) - 1)) =
        move (2^(q + (d + d))) z (seed q d) :=
      numeral_at smove.1 (smove.2.1.le.trans (pow_le (Nat.le_succ _)))
    have hsame := (RoadWitnessRigid.same_residue (hxw.trans hmw.symm)).2 (2^(q + d) - 1)
    obtain ⟨hc_p, _⟩ := RealizeTapePointwise.pair_actions hlt (Nat.lt_succ_self _)
    have hpred_lt : 2^(q + d) - 1 < 2^(q + (d + d)) :=
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans (pow_lt (by have := h.room; omega))
    have happ := actN_app (z + 1) (pairWord (2^(q + (d + d))) z)
      (shiftWord (seed q d - 1)) (2^(q + d) - 1)
    rw [actN_fix (hpred_lt.trans_eq hc_p.symm)] at happ
    have hlt_seed : seedPreCut q d < 2^(q + (d + d)) := (seedPreCut_bounds h H).2
    have hproj : actN (z + 1) (shiftWord (seed q d - 1)) (2^(q + d) - 1) = seedPreCut q d :=
      project_hit hlt.le rfl hlt_seed.le
    rw [hproj, actN_fix (hlt_seed.trans_eq hc_p.symm)] at happ
    rw [hsame, happ]

/-- Applying `slice_lift_low_of_triple` to the shifted seed: whenever `Triple (seedPreCut q d) z p`
holds (`2^(q+2*d) ≤ z < p`), there exists a tight `Low` row `(t, y)` in `(z, p]`. -/
theorem seed_lift_low_of_triple (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (hzp : z < p)
    (htr : Triple (seedPreCut q d) z p) :
    ∃ t y, z < t ∧ t ≤ p ∧ Low q d t y ∧ ∀ j < d, Base q d j y := by
  have sseed : Slice q d (2^(q + (d + d))) (seed q d) := (h.bottom_row H).mpr rfl
  have smove : Slice q d z (move (2^(q + (d + d))) z (seed q d)) :=
    sseed.transport h.inside hlo
  have htr' : Triple (actN (z + 1)
      (shiftWord (move (2^(q + (d + d))) z (seed q d) - 1)) (2^(q + d) - 1)) z p := by
    rwa [move_seed_preCut h H hlo]
  have hgood_seed : ∀ j < d, Base q d j (seed q d) := by
    intro j hj
    have hfl := h.floor.winner_ok H
    have htw := hfl.twice h.toFrame (by omega) j hj
    have hres := hfl.residue h.toFrame htw
    have hsel : evalL (2^(q + (d + d)) + 1) (selected q d (d + d)) = seed q d :=
      h.only H ((h.floor.fits H).mp hfl)
    have hbj : 2^(q + d + j) < 2^(q + (d + d)) + 1 :=
      (h.toFrame.below hj).trans (Nat.lt_succ_self _)
    rw [← hsel]
    exact (base_at hbj).mpr hres
  have hgood_move : ∀ j < d, Base q d j (move (2^(q + (d + d))) z (seed q d)) := by
    intro j hj
    rcases hlo.eq_or_lt with rfl | hlt
    · rw [move_self]; exact hgood_seed j hj
    · rw [base_move hlt (h.toFrame.below hj) sseed.1]; exact hgood_seed j hj
  obtain ⟨t, y, hzt, htp, hlow, hgood, _⟩ :=
    good_lift_beats_all_le h H hlo hzp smove hgood_move htr'
  exact ⟨t, y, hzt, htp, hlow, hgood⟩

end TripleLift

/-! ## Section 3: Window Lift Obstruction via `Triple.far` (`WindowLiftObstruction`) -/

section WindowLiftObstruction

variable {H : Leveled} {q d n i z z₀ r k x y : ℕ}

/-- Any `Triple r z (2^k)` inside the upper half of a dyadic window (`2^(k-1) < z < 2^k`,
`0 < r`, `1 ≤ k`) unconditionally forces `z < 2 * r`. -/
theorem window_triple_forces_half (hr : 0 < r) (hk : 1 ≤ k)
    (hzlo : 2^(k - 1) < z) (hzhi : z < 2^k) (htr : Triple r z (2^k)) :
    z < 2 * r := by
  by_contra! hle
  have hfar := htr.far hr hle hzhi
  have h2k : 2^k = 2 * 2^(k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  omega

/-- Corollary: `Triple r z (2^k)` in `(2^(k-1), 2^k)` (`2 ≤ k`, `0 < r`) forces
`2^(k - 2) < r`. -/
theorem window_triple_forces_quarter (hr : 0 < r) (hk : 2 ≤ k)
    (hzlo : 2^(k - 1) < z) (hzhi : z < 2^k) (htr : Triple r z (2^k)) :
    2^(k - 2) < r := by
  have hhalf := window_triple_forces_half hr (by omega) hzlo hzhi htr
  have h2 : 2^(k - 1) = 2 * 2^(k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  omega

/-- The shifted-seed `Triple`-lift is unconditionally blocked inside every dyadic window
`(2^(q+n-1), 2^(q+n)]` with `2*d + 2 ≤ n` (in particular, all `4*d ≤ n`). -/
theorem seed_lift_blocked_in_window (h : Range q d n) (H : Leveled)
    (hn : 2 * d + 2 ≤ n) (hzlo : 2^(q + n - 1) < z) (hzhi : z < 2^(q + n)) :
    ¬ Triple (seedPreCut q d) z (2^(q + n)) := by
  intro htr
  obtain ⟨hr_lo, hr_hi⟩ := seedPreCut_bounds h H
  have hr_pos : 0 < seedPreCut q d := (Nat.two_pow_pos _).trans hr_lo
  have hhalf := window_triple_forces_half hr_pos (by omega) hzlo hzhi htr
  have h2r : 2 * seedPreCut q d ≤ 2^(q + (d + d) + 1) := by
    rw [pow_succ, Nat.mul_comm]; omega
  have hle_win : 2^(q + (d + d) + 1) ≤ 2^(q + n - 1) := pow_le (by omega)
  omega

/-- Below `FirstFork q d z₀`, no `Slice q d z x` in `(2^(q+n-1), min z₀ (2^(q+n)))`
(`4*d ≤ q`, `4*d ≤ n < 8*d`) can lift via `Triple r z (2^(q+n))`. -/
theorem below_firstFork_lift_blocked_in_window (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hf : FirstFork q d z₀) (h4n : 4 * d ≤ n) (hn8 : n < 8 * d)
    (hzlo : 2^(q + n - 1) < z) (hlt0 : z < z₀) (hzhi : z < 2^(q + n))
    (s : Slice q d z x) :
    ¬ Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z (2^(q + n)) := by
  intro htr
  have hroom := h.room
  have h2lo : 2^(q + (d + d)) ≤ z := (pow_le (by omega)).trans hzlo.le
  have hlt8 : z < 2^(q + 8 * d) := hzhi.trans (pow_lt (by omega))
  have hpre_lt := precut_lt_cut_below_firstFork h H hq hf h2lo hlt0 hlt8 s
  have hr_pos : 0 < actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) := by
    obtain ⟨_, _, h1, _, _⟩ := slice_action_local h H h2lo s
    rw [slice_precut_eq h H h2lo s]
    have hq_lt : 2^q < 2^(q + d) - 1 := by
      have hqd : 2^(q + 2) ≤ 2^(q + d) := pow_le (by omega)
      have h4 : 2^(q + 2) = 4 * 2^q := by rw [pow_succ, pow_succ]; omega
      have hqpos : 0 < 2^q := Nat.two_pow_pos _
      omega
    exact (Nat.two_pow_pos _).trans (h1 ▸ (initial H).act_strictMono _ hq_lt)
  have hhalf := window_triple_forces_half hr_pos (by omega) hzlo hzhi htr
  have h2r : 2 * actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) ≤ 2^(q + (d + d) + 1) := by
    rw [pow_succ, Nat.mul_comm]; omega
  have hle_win : 2^(q + (d + d) + 1) ≤ 2^(q + n - 1) := pow_le (by omega)
  omega

/-- At `FirstFork q d z₀` inside `(2^(q+n-1), 2^(q+n))` (`4*d ≤ q`, `4*d ≤ n < 8*d`),
a tight `Slice q d z₀ y` can satisfy `Triple r z₀ (2^(q+n))` (so `slice_lift_low_of_triple`
lifts it strictly above `z₀` in the window) **only if**:
1. `z₀ < 2 * r` (in particular `2^(q+2*d) < r`),
2. `Low q d z₀ y` (it cannot be shifted from any height `< z₀`),
3. `y` hits `2^(q+2*d)` exactly at some `b` in the last dyadic half `(2^(q+(d-1)), 2^(q+d))`,
4. bit `2^(q+2*d)` of `y` is `0`. -/
theorem good_at_firstFork_lift_requires_low_and_cut (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hf : FirstFork q d z₀) (_h4n : 4 * d ≤ n) (hn8 : n < 8 * d)
    (hz0_lo : 2^(q + n - 1) < z₀) (hz0_hi : z₀ < 2^(q + n))
    (sy : Slice q d z₀ y) (hgood : Base q d (d - 1) y)
    (htr : Triple (actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) z₀ (2^(q + n))) :
    z₀ < 2 * actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) ∧
    Low q d z₀ y ∧
    (∃ b, 2^(q + (d - 1)) < b ∧ b < 2^(q + d) ∧
      actN (z₀ + 1) (shiftWord (y - 1)) b = 2^(q + (d + d))) ∧
    PositiveResidue (2^(2^(q + (d + d)) + 1)) y =
      PositiveResidue (2^(2^(q + (d + d)))) y := by
  have hroom := h.room
  have hlt8 : z₀ < 2^(q + 8 * d) := hz0_hi.trans (pow_lt (by omega))
  have hr_pos : 0 < actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) := by
    obtain ⟨_, _, h1, _, _⟩ := slice_action_local h H hf.1.1 sy
    rw [slice_precut_eq h H hf.1.1 sy]
    have hq_lt : 2^q < 2^(q + d) - 1 := by
      have hqd : 2^(q + 2) ≤ 2^(q + d) := pow_le (by omega)
      have h4 : 2^(q + 2) = 4 * 2^q := by rw [pow_succ, pow_succ]; omega
      have hqpos : 0 < 2^q := Nat.two_pow_pos _
      omega
    exact (Nat.two_pow_pos _).trans (h1 ▸ (initial H).act_strictMono _ hq_lt)
  have hhalf := window_triple_forces_half hr_pos (by omega) hz0_lo hz0_hi htr
  have hcross : 2^(q + (d + d)) ≤ actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) := by
    have h4z : 2^(q + 4 * d) ≤ z₀ := firstFork_ge_four h.toFrame hf
    have h2cut : 2 * 2^(q + (d + d)) ≤ 2^(q + 4 * d) := by
      rw [← pow_succ']
      exact pow_le (by omega)
    omega
  obtain ⟨hlow, _, hzero⟩ := cut_crossing_at_firstFork_is_low h H hq hf hlt8 sy hcross
  have hlast := good_cut_crossing_hits_last_half h H hq hf hlt8 sy hgood hcross
  exact ⟨hhalf, hlow, hlast, hzero⟩

end WindowLiftObstruction

/-! ## Section 4: Top-of-Window `FirstFork` Collapse (`FirstForkBoundary`) -/

section FirstForkBoundary

variable {H : Leveled} {q d n i z₀ : ℕ}

/-- When `FirstFork q d z₀` lands on the top of the dyadic window (`z₀ = 2^(q+n)`,
`4*d ≤ n < 8*d`, `4*d ≤ q`, `i < d`), `Window q d n i` collapses exactly to
same-height competition at `z₀`: every bad `Slice` at `z₀` must be beaten by a
smaller good `Low` row at `z₀`. -/
theorem window_at_firstFork_top_iff (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (h4n : 4 * d ≤ n) (hn8 : n < 8 * d)
    (htop : z₀ = 2^(q + n)) (hi : i < d) :
    Window q d n i ↔
      ∀ x, Slice q d z₀ x → ¬ Base q d i x →
        ∃ y, Low q d z₀ y ∧ Base q d i y ∧ y < x := by
  have hlt8 : z₀ < 2^(q + 8 * d) := by rw [htop]; exact pow_lt (by omega)
  have hz0_lo : 2^(q + n - 1) < z₀ := by
    rw [htop]; exact pow_lt (by have := h.room; omega)
  rw [window_at_firstFork_iff h H hq hf h4n hn8 hz0_lo hi]
  constructor
  · intro hw x sx hbad
    have hlow_x : Low q d z₀ x := bad_at_firstFork_is_low h H hq hf hlt8 sx hi hbad
    obtain ⟨t, y, hzt, htp, hlow_y, hgood_y, hbeats⟩ :=
      hw z₀ x le_rfl htop.le hlow_x hbad
    have ht_eq : t = z₀ := by omega
    subst ht_eq
    rcases hbeats with hlt | ⟨_, hyx⟩
    · exact (hlt.ne rfl).elim
    · exact ⟨y, hlow_y, hgood_y, hyx⟩
  · intro hsame z x hz0 hzhi hlow_x hbad
    have hz_eq : z = z₀ := by omega
    rw [hz_eq] at hlow_x ⊢
    obtain ⟨y, hlow_y, hgood_y, hyx⟩ := hsame x hlow_x.1 hbad
    exact ⟨z₀, y, le_rfl, htop.le, hlow_y, hgood_y, Or.inr ⟨rfl, hyx⟩⟩

end FirstForkBoundary

end LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.cut_crossing_forces_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.precut_lt_cut_below_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.cut_crossing_at_firstFork_is_low
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_cut_crossing_hits_last_half
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.slice_lift_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.slice_lift_low_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_lift_beats_all_le
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.bad_lift_spawns_higher_bad
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seedPreCut_bounds
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.move_seed_preCut
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seed_lift_low_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_triple_forces_half
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_triple_forces_quarter
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seed_lift_blocked_in_window
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.below_firstFork_lift_blocked_in_window
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_at_firstFork_lift_requires_low_and_cut
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_at_firstFork_top_iff
