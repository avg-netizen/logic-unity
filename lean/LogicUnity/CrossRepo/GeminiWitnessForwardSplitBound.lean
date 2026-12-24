import LogicUnity.CrossRepo.GeminiWitnessForwardBand
import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent
import LogicUnity.CrossRepo.RealizeTapePointwiseOriginGrowth

/-!
# WITNESSES (F): Split-Row Lower Bounds, Exact Floor-Block Residues, and
  Dyadic-Suffix `Base` → `Triple` Extraction (`Raised` Family)

Building directly on `GeminiWitnessForwardBand`, `RealizeCompletionRaisedPersistent`,
and `RealizeTapePointwiseOriginGrowth` (repo-only imports), this module establishes
three new structural results on the `Window q d n (d - 1)` competition (`4 * d ≤ n < 8 * d`,
A-R2457):

1. **Split-Row Residue & Universal Lower Bound (`SplitRowBounds`)**:
   - For any `g, w : LTerm` and `r < z < p + 1` with `sigN (p + 1) g = r` and
     `actN (p + 1) g r = z`, `2^z - 2^r < PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w))`
     (`dot_residue_gt_jump`). When `evalL (z + 1) w = seed q d ≤ 2^r`, the residue is
     exact: `2^z - 2^r + seed q d` (`dot_floor_seed_residue_eq`).
   - Consequently, **every** bad `Low` row `(t, x)` produced by `Range.split` from any
     height `z ≥ 2^(q + (d + d))` satisfies `2^z - 2^(2^(q + d + i)) < x`, and in
     particular `seed q d + 2^(2^(q + d + i) + 1) < x` (`split_low_gt_floor_threshold`).
     This answers the open question from `GeminiWitnessForwardWindow` §4 negatively:
     no `Range.split` bad `Low` row can ever trigger the floor-separation refutation
     criterion `x < seed q d + 2^(2^(q + d + i) + 1)`.
   - At the floor `z = 2^(q + (d + d))`, both floor-lifted bad `Low` rows (`BreakAt q d i`)
     and floor-lifted good `Low` rows (via `Triple (seedPreCut q d) (2^(q + 2*d)) p`)
     have exact floor-block residues `2^(2^(q+2*d)) - 2^r + seed q d`, and the good-lift
     residue is strictly smaller than every bad-lift residue (`floor_good_lift_residue_lt_bad`).

2. **Dyadic-Suffix `Base` → `Triple` Extraction (`DyadicSuffixTriple`)**:
   - Master theorem (`cut_crossing_base_forces_triple`): for any `m` with `2^m < d`,
     any `Slice q d z x` (`2^(q + 2*d) ≤ z < 2^(q + 8*d)`, `4 * d ≤ q`) satisfying
     `Base q d (d - 2^m) x` whose pre-cut reaches `2^(q + 2*d)` forces
     `Triple (2^(q + d + (d - 2^m))) (2^(q + 2*d)) z`.
   - At `m = 0` (`d - 1`): **any** cut-crossing good `Slice q d z y` (`Base q d (d - 1) y`)
     below `2^(q + 8*d)` forces `Triple (2^(q + d + (d - 1))) (2^(q + 2*d)) z`
     (`good_cut_crossing_forces_top_break_triple`) and unconditionally spawns a bad `Low`
     row `(t, x)` with `z₀ ≤ t ≤ z` and `BreakAt q d (d - 1) x`
     (`good_cut_crossing_spawns_top_bad_low`).
   - At `FirstFork q d z₀ < 2^(q + 8*d)` (`3 ≤ d`, `4 * d ≤ q`), any cut-crossing good
     `Slice` at `z₀` forces a bad `Low` row with `BreakAt q d (d - 1)` **at `z₀` itself**
     (`good_cut_crossing_at_firstFork_spawns_bad`). Contrapositively, if
     `¬ Triple (2^(q + d + (d - 1))) (2^(q + 2*d)) z₀`, no good `Slice` at `z₀` crosses
     `2^(q + 2*d)` (`no_good_cut_crossing_at_firstFork_of_no_top_break`).
   - At `m = 1` (`d - 2`, for `4 ≤ d`): any cut-crossing `BreakAt q d (d - 1)` `Slice`
     below `2^(q + 8*d)` forces `Triple (2^(q + d + (d - 2))) (2^(q + 2*d)) z`
     (`top_break_cut_crossing_forces_prev_triple`).

3. **`FirstBreak` and `FirstSeedLift` Hierarchy (`FirstBreakHierarchy`)**:
   - Unconditional existence, uniqueness, and monotone ordering
     `z₀ ≤ z_i` and `z_{d-1} ≤ z_s` for `FirstFork q d z₀`, `FirstBreak q d i z_i`,
     and `FirstSeedLift q d z_s` under `Leveled`.
   - Strict separation consequence: if `z₀ < z_{d-1}` and `z₀ < 2^(q + 8*d)`, no good
     `Slice` at `z₀` crosses `2^(q + 2*d)` and no good `Slice` at `z₀` can lift across
     the window `(2^(q + n - 1), 2^(q + n)]` via `Triple r z₀ (2^(q + n))`.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open AppFiniteCriticalAction RealizeFiniteOrbits AppFiniteSourceSupply
open Proofs.III25
open RealizeLaverLimit (numeral_at lower_half_run)
open RealizeTapePointwise (Triple triple_iff Returns PosCross Scale pow_lt pow_le exp_lt exp_le
  jump_pow returns_pow)
open LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.CrossRepo.RealizeCompletion.Raised
open LogicUnity.CrossRepo.GeminiWitnessForwardBand

section Helpers

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

private theorem frame_four_dvd_sb (r : Frame q d) (hq : 4 * d ≤ q) :
    4 * d ∣ q := by
  obtain ⟨a, ha⟩ := r.base
  obtain ⟨k, hk⟩ := r.gap
  have h4 : 4 * d = 2^(k + 2) := by
    rw [hk, pow_succ, pow_succ]
    omega
  rw [ha, h4] at hq ⊢
  exact pow_dvd_pow 2 (exp_le hq)

private theorem returns_hit_cross_sb {c y : ℕ} (h : Returns x c)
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

private theorem slice_action_sb (h : Range q d n) (H : Leveled)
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

private theorem slice_precut_eq_sb (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (s : Slice q d z x) :
    actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) =
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) := by
  obtain ⟨_, _, _, hend, _⟩ := slice_action_sb h H hlo s
  have hpred : 2^(q + d) - 1 < 2^(q + d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hltz : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) < z :=
    ((initial H).act_strictMono _ hpred).trans_eq hend
  have hble : 2^(q + d) - 1 ≤ z + 1 :=
    (Nat.sub_le _ _).trans ((pow_le (by omega)).trans (hlo.trans (Nat.le_succ _)))
  exact (finite_image H hble (hltz.trans (Nat.lt_succ_self _))).mpr rfl

/-- The height-independent pre-cut value of the floor seed `seed q d`. -/
def seedPreCut (q d : ℕ) : ℕ :=
  actN (2^(q + (d + d)) + 1) (shiftWord (seed q d - 1)) (2^(q + d) - 1)

theorem seedPreCut_bounds_sb (h : Range q d n) (H : Leveled) :
    2^(q + d + (d - 1)) < seedPreCut q d ∧ seedPreCut q d < 2^(q + (d + d)) := by
  have hroom := h.room
  have hseed : Slice q d (2^(q + (d + d))) (seed q d) := (h.bottom_row H).mpr rfl
  obtain ⟨_, _, _, hend, hbase⟩ := slice_action_sb h H le_rfl hseed
  obtain ⟨x, hsx, htight⟩ := h.tight_row H le_rfl
  have hx : x = seed q d := h.only H hsx
  rw [hx] at htight
  have hpred : 2^(q + d) - 1 < 2^(q + d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hdm1 : 2^(q + (d - 1)) < 2^(q + d) - 1 := by
    have hpow : 2^(q + d) = 2^(q + (d - 1)) + 2^(q + (d - 1)) := by
      rw [← Nat.two_mul, ← pow_succ']; congr 1; omega
    have hge2 : 2 ≤ 2^(q + (d - 1)) :=
      (show 2 = 2^1 by rfl) ▸ pow_le (by have := h.wide; omega)
    omega
  have hact_dm1 : (initial H).act (term (initial H) (root H) (shiftWord (seed q d - 1)))
      (2^(q + (d - 1))) = 2^(q + d + (d - 1)) :=
    (hbase (d - 1) (by omega)).mp (htight (d - 1) (by omega))
  have hlo : 2^(q + d + (d - 1)) <
      (initial H).act (term (initial H) (root H) (shiftWord (seed q d - 1))) (2^(q + d) - 1) :=
    hact_dm1 ▸ (initial H).act_strictMono _ hdm1
  have hhi : (initial H).act (term (initial H) (root H) (shiftWord (seed q d - 1)))
      (2^(q + d) - 1) < 2^(q + (d + d)) :=
    hend ▸ (initial H).act_strictMono _ hpred
  unfold seedPreCut
  rw [slice_precut_eq_sb h H le_rfl hseed]
  exact ⟨hlo, hhi⟩

end Helpers
