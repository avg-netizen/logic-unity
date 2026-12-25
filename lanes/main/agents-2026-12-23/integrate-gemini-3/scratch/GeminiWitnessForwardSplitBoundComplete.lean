import LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork
import LogicUnity.CrossRepo.GeminiWitnessForwardWindow

/-!
# WITNESSES (F): Split-Row Lower Bounds, Exact Floor-Block Residues,
  Dyadic-Suffix `Base` → `Triple` Extraction, and `FirstBreak` Hierarchy (`Raised` Family)

Completes the three structural theorem groups planned in `GeminiWitnessForwardSplitBound.lean`
(flagged as unfinished in `N:check-witness-forward` §1.1 and `OPEN-TARGETS.md` §2) for the
`Window q d n (d - 1)` competition (`4 * d ≤ n < 8 * d`, `Raised` family, conditional on
`Leveled`):

1. **Split-Row Residue & Universal Lower Bound (`SplitRowBounds`)**:
   - `dot_residue_gt_jump`: for any `g, w : LTerm` and `r < z < p + 1` with
     `sigN (p + 1) g = r` and `actN (p + 1) g r = z`,
     `2^z - 2^r < PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w))`.
   - `dot_residue_eq_of_le` & `dot_floor_seed_residue_eq`: when `evalL (z + 1) w ≤ 2^r`
     (in particular `evalL (z + 1) w = seed q d` with `2^(q + d) ≤ r`), the residue is exact:
     `2^z - 2^r + evalL (z + 1) w`.
   - `split_dot_retract_gt_jump` & `split_low_gt_floor_threshold`: every `Range.split` bad
     `Low` row `(t, x)` retracted from any height `z ≥ 2^(q + (d + d))` satisfies
     `2^z - 2^(2^(q + d + i)) < x`, and in particular `seed q d + 2^(2^(q + d + i) + 1) < x`.
     This settles the `GeminiWitnessForwardWindow` §4 floor-separation question negatively for
     `Range.split` rows: no `Range.split` bad `Low` row can trigger `refute_universal_of_low_top_lt`.
   - `floor_good_lift_residue_lt_bad`: at the floor `z = 2^(q + (d + d))`, both floor-lifted
     good rows (via `seedPreCut q d`) and floor-lifted bad rows (via `2^(q + d + i)`) have exact
     floor-block residues `2^z - 2^r + seed q d`, and the good-lift residue is strictly smaller.

2. **Dyadic-Suffix `Base` → `Triple` Extraction (`DyadicSuffixTriple`)**:
   - `cut_crossing_base_forces_triple`: for any `m` with `2^m < d`, any cut-crossing
     `Slice q d z x` (`2^(q + 2*d) ≤ z < 2^(q + 8*d)`, `4 * d ≤ q`) satisfying
     `Base q d (d - 2^m) x` forces `Triple (2^(q + d + (d - 2^m))) (2^(q + 2*d)) z`.
   - `good_cut_crossing_forces_top_break_triple` (`m = 0`), `good_cut_crossing_spawns_top_bad_low`,
     `good_cut_crossing_at_firstFork_spawns_bad`, `no_good_cut_crossing_at_firstFork_of_no_top_break`,
     and `top_break_cut_crossing_forces_prev_triple` (`m = 1`).

3. **`FirstBreak` and `FirstSeedLift` Hierarchy (`FirstBreakHierarchy`)**:
   - `FirstBreak q d i z_i` and `FirstSeedLift q d z_s` existence & uniqueness under `Leveled`.
   - Monotone ordering: `z₀ ≤ z_i`, dyadic suffix monotonicity `z_{d - 2^m} ≤ z_i` for
     `d - 2^m ≤ i < d`, and `z_{d - 1} ≤ z_s`.
   - `strict_separation_blocks_good_firstFork_lift`: if `z₀ < z_{d - 1}` and `z₀` lies in
     `(2^(q + n - 1), 2^(q + n))` (`4 * d ≤ n < 8 * d`, `4 * d ≤ q`), then no good `Slice` at
     `z₀` crosses `2^(q + 2*d)` and no good `Slice` at `z₀` can lift across the window via
     `Triple r z₀ (2^(q + n))`.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete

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
open LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork
open LogicUnity.CrossRepo.GeminiWitnessForwardWindow

section Helpers

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

private theorem frame_four_dvd_c (r : Frame q d) (hq : 4 * d ≤ q) :
    4 * d ∣ q := by
  obtain ⟨a, ha⟩ := r.base
  obtain ⟨k, hk⟩ := r.gap
  have h4 : 4 * d = 2^(k + 2) := by
    rw [hk, pow_succ, pow_succ]
    omega
  rw [ha, h4] at hq ⊢
  exact pow_dvd_pow 2 (exp_le hq)

private theorem returns_hit_cross_c {c y : ℕ} (h : Returns x c)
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

private theorem slice_action_c (h : Range q d n) (H : Leveled)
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

private theorem slice_precut_eq_c (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (s : Slice q d z x) :
    actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) =
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) := by
  obtain ⟨_, _, _, hend, _⟩ := slice_action_c h H hlo s
  have hpred : 2^(q + d) - 1 < 2^(q + d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hltz : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) < z :=
    ((initial H).act_strictMono _ hpred).trans_eq hend
  have hble : 2^(q + d) - 1 ≤ z + 1 :=
    (Nat.sub_le _ _).trans ((pow_le (by omega)).trans (hlo.trans (Nat.le_succ _)))
  exact (finite_image H hble (hltz.trans (Nat.lt_succ_self _))).mpr rfl

private theorem pos_res_le_self {m a : ℕ} (ha : 0 < a) :
    PositiveResidue m a ≤ a := by
  unfold PositiveResidue
  have hmod : (a - 1) % m ≤ a - 1 := Nat.mod_le _ _
  omega

private theorem triple_snd_lt_thd {a b c : ℕ} (hab : a < b) (htr : Triple a b c) :
    b < c := by
  let N := max b c + 1
  have haN : a < N := hab.trans (Nat.lt_succ_of_le (le_max_left _ _))
  have hbN : b < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hcN : c < N := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨w, _, hw1, hw2⟩ := (triple_iff haN hbN hcN).mp htr
  have hlt := actN_strict_active hab (hw1.trans_lt hbN)
  rwa [hw1, hw2] at hlt

end Helpers

/-! ## Section 1: Split-Row Residue & Universal Lower Bound (`SplitRowBounds`) -/

section SplitRowBounds

variable {q d n i p z t r x : ℕ} {g w : LTerm}

/-- For any `g, w : LTerm` and `r < z < p + 1` with `sigN (p + 1) g = r` and
`actN (p + 1) g r = z`, the residue of `evalL (p + 1) (.dot g w)` modulo `2^(z + 1)`
is strictly greater than `2^z - 2^r`. -/
theorem dot_residue_gt_jump (hrz : r < z) (hzp : z < p + 1)
    (hsig : sigN (p + 1) g = r) (hact : actN (p + 1) g r = z) :
    2^z - 2^r < PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) := by
  have hres : evalL (z + 1) (.dot g w) =
      PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) :=
    (AppMovingObserver.evalL_residue hzp (.dot g w)).symm
  rw [← hres]
  have hj := RealizeRowSolver.residue_at_jump hsig hact hrz hzp
  have hne : evalL (z + 1) g ≠ 2^(z + 1) :=
    (lt_of_le_of_lt ((Nat.le_add_right _ _).trans_eq hj)
      (pow_lt (Nat.lt_succ_self z))).ne
  have hlt := active_application_depth (b := w) hne
  have hrlt : 2^r < 2^z := pow_lt hrz
  omega

/-- Exact residue formula when `evalL (z + 1) w ≤ 2^r`:
`PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) = 2^z - 2^r + evalL (z + 1) w`. -/
theorem dot_residue_eq_of_le (hrz : r < z) (hzp : z < p + 1)
    (hsig : sigN (p + 1) g = r) (hact : actN (p + 1) g r = z)
    (hw : evalL (z + 1) w ≤ 2^r) :
    PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) =
      2^z - 2^r + evalL (z + 1) w := by
  have hres : evalL (z + 1) (.dot g w) =
      PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) :=
    (AppMovingObserver.evalL_residue hzp (.dot g w)).symm
  rw [← hres]
  have hj := RealizeRowSolver.residue_at_jump hsig hact hrz hzp
  have hgp : 0 < evalL (z + 1) g := (evalL_range (z + 1) g).1
  have hwp : 0 < evalL (z + 1) w := (evalL_range (z + 1) w).1
  change value (2^(z + 1)) (evalL (z + 1) g) (evalL (z + 1) w) = _
  rw [lower_half_run hgp hj hwp hw]
  have hrlt : 2^r < 2^z := pow_lt hrz
  omega

/-- Specialization to the floor seed `seed q d`: whenever `2^(q + d) ≤ r < z < p + 1`
and `evalL (z + 1) w = seed q d`, the residue modulo `2^(z + 1)` is exactly
`2^z - 2^r + seed q d`. -/
theorem dot_floor_seed_residue_eq (hr : 2^(q + d) ≤ r) (hrz : r < z) (hzp : z < p + 1)
    (hsig : sigN (p + 1) g = r) (hact : actN (p + 1) g r = z)
    (hw : evalL (z + 1) w = seed q d) :
    PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) =
      2^z - 2^r + seed q d := by
  have hle : evalL (z + 1) w ≤ 2^r := by
    rw [hw]
    unfold seed
    exact (Nat.sub_le _ _).trans (pow_le hr)
  rw [dot_residue_eq_of_le hrz hzp hsig hact hle, hw]

/-- Any retracted `Low q d t x` row (`z < t ≤ p`) whose transport to `p` is
`evalL (p + 1) (.dot g w)` with `sigN (p + 1) g = 2^(q + d + i)` and
`actN (p + 1) g (2^(q + d + i)) = z` satisfies `2^z - 2^(2^(q + d + i)) < x` and
strictly exceeds the `GeminiWitnessForwardWindow` §4 floor-separation threshold
`seed q d + 2^(2^(q + d + i) + 1)`. -/
theorem split_dot_retract_gt_jump (h : Range q d n)
    (hz : 2^(q + (d + d)) ≤ z) (hzt : z < t) (htp : t ≤ p)
    (hi2 : 2 ≤ i) (hid : i < d)
    (hsig : sigN (p + 1) g = 2^(q + d + i))
    (hact : actN (p + 1) g (2^(q + d + i)) = z)
    (hxpos : 0 < x)
    (hmove : evalL (p + 1) (.dot g w) = move t p x) :
    2^z - 2^(2^(q + d + i)) < PositiveResidue (2^(z + 1)) x ∧
    2^z - 2^(2^(q + d + i)) < x ∧
    seed q d + 2^(2^(q + d + i) + 1) < x := by
  have hrz : 2^(q + d + i) < z := (h.toFrame.below hid).trans_le hz
  have hzp : z < p + 1 := (hzt.trans_le htp).trans (Nat.lt_succ_self p)
  have hgt := dot_residue_gt_jump (w := w) hrz hzp hsig hact
  have hpres : PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) =
      PositiveResidue (2^(z + 1)) x := by
    rw [hmove]
    rcases htp.eq_or_lt with rfl | hlt
    · rw [move_self]
    · exact move_residue hlt hzt hxpos
  rw [hpres] at hgt
  have hgx : 2^z - 2^(2^(q + d + i)) < x := hgt.trans_le (pos_res_le_self hxpos)
  have hthresh : seed q d + 2^(2^(q + d + i) + 1) ≤ 2^z - 2^(2^(q + d + i)) := by
    set R := 2^(q + d + i)
    have h2R_le : 2 * R ≤ z := by
      have h1 : 2^(q + d + i + 1) ≤ 2^(q + (d + d)) := pow_le (by omega)
      rw [pow_succ, Nat.mul_comm] at h1
      exact h1.trans hz
    have hR_ge2 : 2 ≤ R := by
      have : 2^1 ≤ 2^(q + d + i) := pow_le (by omega)
      simpa using this
    have hR2_le : R + 2 ≤ z := by omega
    have hpow_le : 2^(R + 2) ≤ 2^z := pow_le hR2_le
    have hseed_lt : seed q d < 2^R := by
      unfold seed
      have hqd_lt : 2^(q + d) < R := pow_lt (by omega)
      exact (Nat.sub_le _ _).trans_lt (pow_lt hqd_lt)
    have h4 : 2^(R + 2) = 4 * 2^R := by rw [pow_succ, pow_succ]; omega
    have h2 : 2^(R + 1) = 2 * 2^R := by rw [pow_succ]; omega
    omega
  exact ⟨hgt, hgx, hthresh.trans_lt hgx⟩

/-- Every `Range.split` bad `Low` row retracted from `z ≥ 2^(q + (d + d))` satisfies
`2^z - 2^(2^(q + d + i)) < x` and `seed q d + 2^(2^(q + d + i) + 1) < x`,
ruling out `Range.split` rows from triggering the `GeminiWitnessForwardWindow` §4
floor-separation refutation criterion. -/
theorem split_low_gt_floor_threshold (h : Range q d n) (H : Leveled)
    (hz : 2^(q + (d + d)) ≤ z) (hzp : z < p) (hi2 : 2 ≤ i) (hid : i < d)
    (htr : Triple (2^(q + d + i)) z p) :
    ∃ t, z < t ∧ t ≤ p ∧ ∃ x, Low q d t x ∧ BreakAt q d i x ∧
      2^z - 2^(2^(q + d + i)) < PositiveResidue (2^(z + 1)) x ∧
      2^z - 2^(2^(q + d + i)) < x ∧
      seed q d + 2^(2^(q + d + i) + 1) < x := by
  obtain ⟨x₀, s₀, r₀⟩ := h.tight_row H hz
  let w := shiftWord (x₀ - 1)
  let M := p + 1
  have top : p < M := Nat.lt_succ_self _
  have v := hzp.trans top
  have t₀ := (h.toFrame.below hid).trans_le hz
  have owner := (pow_lt (show q + d < q + d + i by omega)).trans t₀
  have xM : evalL M w = x₀ := numeral_at s₀.1 (s₀.2.1.le.trans (pow_le v.le))
  have xz : evalL (z + 1) w = x₀ := numeral_at s₀.1 (s₀.2.1.le.trans (pow_le (Nat.le_succ _)))
  have start := h.inside.trans_le hz
  have a₁ : AtBase w q d 1 := (base_at (start.trans v)).mp (by rw [xM]; exact s₀.2.2.1)
  have hit (j) (m : j < d) : actN M w (2^(q + j)) = 2^(q + d + j) :=
    (h.image_iff H m (((h.toFrame.below m).trans_le hz).trans v) a₁).mp
      (by rw [xM]; exact r₀ j m)
  have cut : actN (z + 1) w (2^(q + d)) = z :=
    (cell owner.le).mpr (by rw [xz]; exact s₀.2.2.2)
  have wz : actN M w (2^(q + d)) = z := by
    rw [actN_project (N := M) v] at cut
    exact (min_eq_iff.mp cut).elim (fun o => (Nat.succ_ne_self _ o.1).elim) (fun o => o.1)
  obtain ⟨g, c, f, k⟩ := (triple_iff (t₀.trans v) v top).mp htr
  have o : 2^(q + d + 1) < sigN M g :=
    (pow_lt (show q + d + 1 < q + d + i by omega)).trans_eq c.symm
  have low := (pow_lt (Nat.lt_succ_self (q + d))).trans o
  have early := (RealizeRowSolver.split_order (hit i hid) wz c f k
    (pow_lt (by omega)) owner t₀ top).1
  have act (j) (m : j ≤ d) :
      actN M (.dot g w) (2^(q + j)) = actN M g (actN M w (2^(q + j))) := by
    have e' := actN_app M g w (2^(q + j))
    rwa [actN_fix ((pow_le (Nat.add_le_add_left m q)).trans_lt low)] at e'
  have roof := act d le_rfl
  rw [wz, k] at roof
  have p₁ := dot_base (w := w) o a₁
  have t₁ := (base_at (start.trans v)).mpr p₁
  have reply := act i hid.le
  rw [hit i hid, f] at reply
  have pos := (evalL_range M (.dot g w)).1
  have hsp : Slice q d p (evalL M (.dot g w)) :=
    ⟨pos, Nat.lt_of_add_right_lt early, t₁, (cell (owner.trans hzp).le).mp roof⟩
  have hbrk_p : BreakAt q d i (evalL M (.dot g w)) := by
    refine ⟨?_, ?_⟩
    · intro j m
      apply (h.image_iff H (m.trans hid) (((h.toFrame.below (m.trans hid)).trans_le hz).trans v) p₁).mpr
      rw [act _ (m.trans hid).le, hit _ (m.trans hid)]
      exact actN_fix ((pow_lt (Nat.add_lt_add_left m _)).trans_eq c.symm)
    · intro g'
      have j := (h.image_iff H hid (t₀.trans v) p₁).mp g'
      exact t₀.ne (j.symm.trans reply)
  obtain ⟨t, hzt, htp, x, hsx, hlow_or, hmove⟩ := hsp.retract start hzp.le
  have hgt : z < t := hzt.lt_of_ne (by
    rintro rfl
    have := pow_le htp
    rw [hmove] at early
    unfold move at early
    omega)
  have hsame : Same q d (evalL M (.dot g w)) x := by
    rw [hmove]
    exact same_move (hz.trans hzt) hsx.1 htp
  have hbrk_x : BreakAt q d i x :=
    ⟨fun j hj => (hsame j (hj.trans hid)).mp (hbrk_p.1 j hj),
     fun hb => hbrk_p.2 ((hsame i hid).mpr hb)⟩
  obtain ⟨hb1, hb2, hb3⟩ :=
    split_dot_retract_gt_jump h hz hgt htp hi2 hid c f hsx.1 hmove
  exact ⟨t, hgt, htp, x, ⟨hsx, hlow_or.resolve_left hgt.ne'⟩, hbrk_x, hb1, hb2, hb3⟩

/-- At the floor `z = 2^(q + (d + d))`, both floor-lifted good rows (via `seedPreCut q d`)
and floor-lifted bad rows (via `2^(q + d + i)`) have exact floor-block residues
`2^z - 2^r + seed q d`, and the good-lift residue is strictly smaller than every
bad-lift residue (`i < d`). -/
theorem floor_good_lift_residue_lt_bad (h : Range q d n) (H : Leveled)
    (hid : i < d) (hzp : 2^(q + (d + d)) < p + 1)
    {g_good g_bad : LTerm}
    (hsig_good : sigN (p + 1) g_good = seedPreCut q d)
    (hact_good : actN (p + 1) g_good (seedPreCut q d) = 2^(q + (d + d)))
    (hsig_bad : sigN (p + 1) g_bad = 2^(q + d + i))
    (hact_bad : actN (p + 1) g_bad (2^(q + d + i)) = 2^(q + (d + d))) :
    let w_seed := shiftWord (seed q d - 1)
    let z₀ := 2^(q + (d + d))
    PositiveResidue (2^(z₀ + 1)) (evalL (p + 1) (.dot g_good w_seed)) =
      2^z₀ - 2^(seedPreCut q d) + seed q d ∧
    PositiveResidue (2^(z₀ + 1)) (evalL (p + 1) (.dot g_bad w_seed)) =
      2^z₀ - 2^(2^(q + d + i)) + seed q d ∧
    PositiveResidue (2^(z₀ + 1)) (evalL (p + 1) (.dot g_good w_seed)) <
      PositiveResidue (2^(z₀ + 1)) (evalL (p + 1) (.dot g_bad w_seed)) := by
  intro w_seed z₀
  have hroom := h.room
  have hfloor : Slice q d z₀ (seed q d) := (h.bottom_row H).mpr rfl
  have hw_seed : evalL (z₀ + 1) w_seed = seed q d :=
    numeral_at hfloor.1 (hfloor.2.1.le.trans (pow_le (Nat.le_succ _)))
  obtain ⟨hsp_lo, hsp_hi⟩ := seedPreCut_bounds h H
  have hqd_le_sp : 2^(q + d) ≤ seedPreCut q d :=
    (pow_le (by omega)).trans hsp_lo.le
  have hqd_le_bi : 2^(q + d) ≤ 2^(q + d + i) := pow_le (by omega)
  have hbi_lt_z0 : 2^(q + d + i) < z₀ := h.toFrame.below hid
  have hres_good :=
    dot_floor_seed_residue_eq hqd_le_sp hsp_hi hzp hsig_good hact_good hw_seed
  have hres_bad :=
    dot_floor_seed_residue_eq hqd_le_bi hbi_lt_z0 hzp hsig_bad hact_bad hw_seed
  have hbi_lt_sp : 2^(q + d + i) < seedPreCut q d :=
    (pow_le (by omega : q + d + i ≤ q + d + (d - 1))).trans_lt hsp_lo
  have hpow_lt1 : 2^(2^(q + d + i)) < 2^(seedPreCut q d) := pow_lt hbi_lt_sp
  have hpow_lt2 : 2^(seedPreCut q d) < 2^z₀ := pow_lt hsp_hi
  refine ⟨hres_good, hres_bad, ?_⟩
  rw [hres_good, hres_bad]
  dsimp only [z₀] at hpow_lt2 ⊢
  omega

end SplitRowBounds

/-! ## Section 2: Dyadic-Suffix `Base` → `Triple` Extraction (`DyadicSuffixTriple`) -/

section DyadicSuffixTriple

variable {H : Leveled} {q d n m z z₀ x y : ℕ}

/-- Master dyadic-suffix extraction theorem: for any `m` with `2^m < d`, any
cut-crossing `Slice q d z x` (`2^(q + 2*d) ≤ z < 2^(q + 8*d)`, `4 * d ≤ q`)
satisfying `Base q d (d - 2^m) x` forces `Triple (2^(q + d + (d - 2^m))) (2^(q + 2*d)) z`. -/
theorem cut_crossing_base_forces_triple (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hm : 2^m < d)
    (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (s : Slice q d z x) (hbase_m : Base q d (d - 2^m) x)
    (hcross : 2^(q + (d + d)) ≤ actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) :
    Triple (2^(q + d + (d - 2^m))) (2^(q + (d + d))) z := by
  set f := term (initial H) (root H) (shiftWord (x - 1))
  obtain ⟨_, _, _, hend, hbase⟩ := slice_action_c h H hlo s
  have hcross_f : 2^(q + (d + d)) ≤ (initial H).act f (2^(q + d) - 1) := by
    rwa [slice_precut_eq_c h H hlo s] at hcross
  have hact_m : (initial H).act f (2^(q + (d - 2^m))) = 2^(q + d + (d - 2^m)) :=
    (hbase (d - 2^m) (by have := Nat.two_pow_pos m; omega)).mp hbase_m
  -- Build Returns (2^(q + d)) (2^(q + (d - 2^m))) via Scale.divides
  obtain ⟨k, hk⟩ := h.toFrame.gap
  have hmk : m < k := exp_lt (hk ▸ hm)
  have h2m_dvd_d : 2^m ∣ d := hk ▸ pow_dvd_pow 2 hmk.le
  have h2m_dvd_q : 2^m ∣ q := h2m_dvd_d.trans h.toFrame.divides
  have h2m_dvd_sub : 2^m ∣ d - 2^m := Nat.dvd_sub h2m_dvd_d (dvd_refl _)
  have h2m_dvd_exp : 2^m ∣ q + (d - 2^m) := dvd_add h2m_dvd_q h2m_dvd_sub
  have hret : Returns (2^(q + d)) (2^(q + (d - 2^m))) := by
    have hsc := (Scale.divides h2m_dvd_exp).returns
    rwa [show q + (d - 2^m) + 2^m = q + d by omega] at hsc
  have hlt_cut : (initial H).act f (2^(q + (d - 2^m))) < 2^(q + (d + d)) := by
    rw [hact_m]
    exact pow_lt (by have := Nat.two_pow_pos m; omega)
  obtain ⟨a, b, hma, hab, hbx, hau, hbu, htr⟩ :=
    returns_hit_cross_c hret hlt_cut hcross_f
  rw [hend] at htr
  -- Prove (initial H).act f b = 2^(q + (d + d)) (exact hit, else z ≥ 2^(q + 8*d))
  have hact_a_ge_m : 2^(q + d + (d - 2^m)) ≤ (initial H).act f a := by
    rw [← hact_m]
    exact ((initial H).act_strictMono f).monotone hma
  have hact_b_eq : (initial H).act f b = 2^(q + (d + d)) := by
    rcases hbu.eq_or_lt with heq | hgt
    · exact heq.symm
    · exfalso
      have hact_a_ge : 2^(q + d) ≤ (initial H).act f a :=
        (pow_le (by omega)).trans hact_a_ge_m
      have ha_pos : 0 < (initial H).act f a := (Nat.two_pow_pos _).trans_le hact_a_ge
      let c := (initial H).act f a
      have hl : 2^c.log2 ≤ c := Nat.log2_self_le ha_pos.ne'
      have hu : c < 2^(c.log2 + 1) := Nat.lt_log2_self
      have hr : c.log2 < q + (d + d) := exp_lt (hl.trans_lt hau)
      have he : q + d ≤ c.log2 := Nat.le_of_lt_succ (exp_lt (hact_a_ge.trans_lt hu))
      have hact_b_lt : (initial H).act f b < z := by
        rw [← hend]; exact (initial H).act_strictMono f hbx
      have hp : 2^(c.log2 + 1) ≤ (initial H).act f b := (pow_le hr).trans hbu
      rw [pow_succ, Nat.mul_two] at hp hu
      have hj := htr.back_interval (dvd_refl _) hl hu hp hact_b_lt
      have hdvd : d ∣ q + d := dvd_add h.toFrame.divides (dvd_refl _)
      have hbu' : 2^(q + d + 2^k) ≤ (initial H).act f b := by
        rwa [← hk, Nat.add_assoc]
      have hr' : c.log2 < q + d + 2^k := by
        rw [← hk, Nat.add_assoc]; exact hr
      have hm_tr := hj.back_exp (hk ▸ hdvd) he hr' hbu' hact_b_lt
      have h2d : 2^(k + 1) = d + d := by rw [pow_succ, ← hk, Nat.mul_two]
      have h4dvd : 2^(k + 2) ∣ q := by
        have h4 := frame_four_dvd_c h.toFrame hq
        have h4eq : 2^(k + 2) = 4 * d := by rw [pow_succ, pow_succ, hk]; omega
        rwa [h4eq]
      have h2dvd : 2^(k + 1) ∣ q := (pow_dvd_pow 2 (Nat.le_succ _)).trans h4dvd
      have hw := hm_tr.back_exp h2dvd (Nat.le_add_right q d)
        (by rw [h2d]; omega) (by rw [h2d]; exact hgt.le) hact_b_lt
      have hsharp := (hw.sharp_price hact_b_lt h4dvd (Nat.zero_lt_succ k)
        (by rw [h2d]; exact hgt)).1
      have h8eq : q + 2^(k + 1 + 2) = q + 8 * d := by
        rw [pow_succ, pow_succ, h2d]; omega
      rw [h8eq] at hsharp
      exact hhi.not_ge hsharp
  rw [hact_b_eq] at htr
  -- Now round c = (initial H).act f a down to 2^(q + d + (d - 2^m))
  have hcut_lt_z : 2^(q + (d + d)) < z := by
    rw [← hact_b_eq, ← hend]
    exact (initial H).act_strictMono f hbx
  let c := (initial H).act f a
  have hc_pos : 0 < c := (Nat.two_pow_pos _).trans_le hact_a_ge_m
  have hl : 2^c.log2 ≤ c := Nat.log2_self_le hc_pos.ne'
  have hu : c < 2^(c.log2 + 1) := Nat.lt_log2_self
  have hr : c.log2 < q + (d + d) := exp_lt (hl.trans_lt hau)
  have he : q + d + (d - 2^m) ≤ c.log2 :=
    Nat.le_of_lt_succ (exp_lt (hact_a_ge_m.trans_lt hu))
  have hp : 2^(c.log2 + 1) ≤ 2^(q + (d + d)) := pow_le hr
  rw [pow_succ, Nat.mul_two] at hp hu
  have htr_pow : Triple (2^c.log2) (2^(q + (d + d))) z :=
    htr.back_interval (dvd_refl _) hl hu hp hcut_lt_z
  have h2m_dvd_base : 2^m ∣ q + d + (d - 2^m) :=
    dvd_add (dvd_add h2m_dvd_q h2m_dvd_d) h2m_dvd_sub
  have hr_eq : q + d + (d - 2^m) + 2^m = q + (d + d) := by omega
  exact htr_pow.back_exp h2m_dvd_base he (by omega) (by rw [hr_eq]) hcut_lt_z

/-- `m = 0` corollary: any cut-crossing good `Slice q d z y` (`Base q d (d - 1) y`)
below `2^(q + 8 * d)` forces `Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z`. -/
theorem good_cut_crossing_forces_top_break_triple (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (sy : Slice q d z y) (hgood : Base q d (d - 1) y)
    (hcross : 2^(q + (d + d)) ≤ actN (z + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) :
    Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z := by
  have hm : 2^0 < d := by have := h.room; omega
  simpa using cut_crossing_base_forces_triple h H hq hm hlo hhi sy hgood hcross

/-- Any cut-crossing good `Slice q d z y` below `2^(q + 8 * d)` (`3 ≤ d`, `4 * d ≤ q`)
unconditionally spawns a bad `Low` row `(t, x)` with `z₀ ≤ t ≤ z` and `BreakAt q d (d - 1) x`. -/
theorem good_cut_crossing_spawns_top_bad_low (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hd : 3 ≤ d) (hf : FirstFork q d z₀)
    (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (sy : Slice q d z y) (hgood : Base q d (d - 1) y)
    (hcross : 2^(q + (d + d)) ≤ actN (z + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) :
    ∃ t, z₀ ≤ t ∧ t ≤ z ∧ ∃ x, Low q d t x ∧ BreakAt q d (d - 1) x := by
  have htr := good_cut_crossing_forces_top_break_triple h H hq hlo hhi sy hgood hcross
  have hgt : 2^(q + (d + d)) < z :=
    triple_snd_lt_thd (pow_lt (by omega)) htr
  obtain ⟨t, ht_gt, ht_le, x, hlow, hbrk⟩ :=
    Range.bad_jump_of_triple h H le_rfl hgt (by omega) (by omega) htr
  have hz0_le : z₀ ≤ t := by
    by_contra! hlt0
    have htight := slice_tight_below_firstFork h H hq hf ht_gt.le hlt0
      (ht_le.trans_lt hhi) hlow.1 (d - 1) (by omega)
    exact hbrk.2 htight
  exact ⟨t, hz0_le, ht_le, x, hlow, hbrk⟩

/-- At `FirstFork q d z₀ < 2^(q + 8 * d)` (`3 ≤ d`, `4 * d ≤ q`), any cut-crossing
good `Slice` at `z₀` forces a bad `Low` row with `BreakAt q d (d - 1)` at `z₀` itself. -/
theorem good_cut_crossing_at_firstFork_spawns_bad (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hd : 3 ≤ d) (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (sy : Slice q d z₀ y) (hgood : Base q d (d - 1) y)
    (hcross : 2^(q + (d + d)) ≤ actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) :
    ∃ x, Low q d z₀ x ∧ BreakAt q d (d - 1) x := by
  obtain ⟨t, hge, hle, x, hlow, hbrk⟩ :=
    good_cut_crossing_spawns_top_bad_low h H hq hd hf hf.1.1 hlt8 sy hgood hcross
  have hteq : t = z₀ := le_antisymm hle hge
  subst hteq
  exact ⟨x, hlow, hbrk⟩

/-- Contrapositive at `FirstFork q d z₀ < 2^(q + 8 * d)`: if
`¬ Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z₀`, then no good `Slice` at `z₀`
crosses `2^(q + (d + d))`. -/
theorem no_good_cut_crossing_at_firstFork_of_no_top_break (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (hno : ¬ Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z₀)
    (sy : Slice q d z₀ y) (hgood : Base q d (d - 1) y) :
    actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) < 2^(q + (d + d)) := by
  by_contra! hcross
  exact hno (good_cut_crossing_forces_top_break_triple h H hq hf.1.1 hlt8 sy hgood hcross)

/-- `m = 1` corollary (`3 ≤ d`): any cut-crossing `BreakAt q d (d - 1)` `Slice` below
`2^(q + 8 * d)` forces `Triple (2^(q + d + (d - 2))) (2^(q + (d + d))) z`. -/
theorem top_break_cut_crossing_forces_prev_triple (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hd : 3 ≤ d)
    (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (sx : Slice q d z x) (hbrk : BreakAt q d (d - 1) x)
    (hcross : 2^(q + (d + d)) ≤ actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) :
    Triple (2^(q + d + (d - 2))) (2^(q + (d + d))) z := by
  have hm : 2^1 < d := by omega
  have hb : Base q d (d - 2^1) x := hbrk.1 (d - 2) (by omega)
  simpa using cut_crossing_base_forces_triple h H hq hm hlo hhi sx hb hcross

end DyadicSuffixTriple

/-! ## Section 3: `FirstBreak` and `FirstSeedLift` Hierarchy (`FirstBreakHierarchy`) -/

section FirstBreakHierarchy

variable {H : Leveled} {q d n i m z₀ z_i z_j z_top z_s y : ℕ}

/-- `z_i` is the least height `≥ 2^(q + 2*d)` at which
`Triple (2^(q + d + i)) (2^(q + 2*d)) z_i` holds. -/
def FirstBreak (q d i z_i : ℕ) : Prop :=
  IsLeast {z | 2^(q + (d + d)) ≤ z ∧ Triple (2^(q + d + i)) (2^(q + (d + d))) z} z_i

/-- `z_s` is the least height `≥ 2^(q + 2*d)` at which
`Triple (seedPreCut q d) (2^(q + 2*d)) z_s` holds. -/
def FirstSeedLift (q d z_s : ℕ) : Prop :=
  IsLeast {z | 2^(q + (d + d)) ≤ z ∧ Triple (seedPreCut q d) (2^(q + (d + d))) z} z_s

/-- Existence and uniqueness of `FirstBreak q d i` under `Leveled` (for `i < d`). -/
theorem exists_firstBreak (r : Frame q d) (H : Leveled) (hid : i < d) :
    ∃! z_i, FirstBreak q d i z_i := by
  classical
  have hlt : 2^(q + d + i) < 2^(q + (d + d)) := r.below hid
  obtain ⟨K, hK⟩ := triple_above H hlt
  have hne : {z | 2^(q + (d + d)) ≤ z ∧ Triple (2^(q + d + i)) (2^(q + (d + d))) z}.Nonempty := by
    refine ⟨max K (2^(q + (d + d))) + 1, by omega, hK _ (Nat.lt_succ_of_le (le_max_left _ _))⟩
  let z_i := Nat.find hne
  refine ⟨z_i, ⟨Nat.find_spec hne, fun z hz => Nat.find_min' hne hz⟩, ?_⟩
  intro z₁ hz₁
  exact le_antisymm (hz₁.2 (Nat.find_spec hne)) (Nat.find_min' hne hz₁.1)

/-- Existence and uniqueness of `FirstSeedLift q d` under `Leveled`. -/
theorem exists_firstSeedLift (h : Range q d n) (H : Leveled) :
    ∃! z_s, FirstSeedLift q d z_s := by
  classical
  have hlt : seedPreCut q d < 2^(q + (d + d)) := (seedPreCut_bounds h H).2
  obtain ⟨K, hK⟩ := triple_above H hlt
  have hne : {z | 2^(q + (d + d)) ≤ z ∧ Triple (seedPreCut q d) (2^(q + (d + d))) z}.Nonempty := by
    refine ⟨max K (2^(q + (d + d))) + 1, by omega, hK _ (Nat.lt_succ_of_le (le_max_left _ _))⟩
  let z_s := Nat.find hne
  refine ⟨z_s, ⟨Nat.find_spec hne, fun z hz => Nat.find_min' hne hz⟩, ?_⟩
  intro z₁ hz₁
  exact le_antisymm (hz₁.2 (Nat.find_spec hne)) (Nat.find_min' hne hz₁.1)

/-- Every `FirstBreak q d i z_i` (`i < d`) satisfies `z₀ ≤ z_i`. -/
theorem firstFork_le_firstBreak (r : Frame q d)
    (hf : FirstFork q d z₀) (hb : FirstBreak q d i z_i) (hid : i < d) :
    z₀ ≤ z_i := by
  have hgt : 2^(q + (d + d)) < z_i := triple_snd_lt_thd (r.below hid) hb.1.2
  exact triple_break_ge_firstFork r hf hid hgt hb.1.2

/-- Dyadic-suffix monotonicity: for `2^m < d` and `d - 2^m ≤ i < d`,
`z_{d - 2^m} ≤ z_i`. -/
theorem firstBreak_dyadic_suffix_le (r : Frame q d)
    (hm : 2^m < d) (hmi : d - 2^m ≤ i) (hid : i < d)
    (hbm : FirstBreak q d (d - 2^m) z_j) (hbi : FirstBreak q d i z_i) :
    z_j ≤ z_i := by
  obtain ⟨k, hk⟩ := r.gap
  have hmk : m < k := exp_lt (hk ▸ hm)
  have h2m_dvd_d : 2^m ∣ d := hk ▸ pow_dvd_pow 2 hmk.le
  have h2m_dvd_q : 2^m ∣ q := h2m_dvd_d.trans r.divides
  have h2m_dvd_sub : 2^m ∣ d - 2^m := Nat.dvd_sub h2m_dvd_d (dvd_refl _)
  have h2m_dvd_base : 2^m ∣ q + d + (d - 2^m) :=
    dvd_add (dvd_add h2m_dvd_q h2m_dvd_d) h2m_dvd_sub
  have hgt : 2^(q + (d + d)) < z_i := triple_snd_lt_thd (r.below hid) hbi.1.2
  have hbase_eq : q + d + (d - 2^m) + 2^m = q + (d + d) := by omega
  have htr_m : Triple (2^(q + d + (d - 2^m))) (2^(q + (d + d))) z_i :=
    hbi.1.2.back_exp h2m_dvd_base (by omega) (by omega) (by rw [hbase_eq]) hgt
  exact hbm.2 ⟨hgt.le, htr_m⟩

/-- `FirstBreak q d (d - 1) z_top` always precedes `FirstSeedLift q d z_s`: `z_top ≤ z_s`. -/
theorem firstBreak_top_le_firstSeedLift (h : Range q d n) (H : Leveled)
    (htop : FirstBreak q d (d - 1) z_top) (hs : FirstSeedLift q d z_s) :
    z_top ≤ z_s := by
  obtain ⟨hsp_lo, hsp_hi⟩ := seedPreCut_bounds h H
  have hgt : 2^(q + (d + d)) < z_s := triple_snd_lt_thd hsp_hi hs.1.2
  have hpow : 2^(q + d + (d - 1)) + 2^(q + d + (d - 1)) = 2^(q + (d + d)) := by
    rw [← Nat.two_mul, ← pow_succ']
    congr 1
    have := h.room
    omega
  have htr_top : Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z_s :=
    hs.1.2.back_interval (dvd_refl _) hsp_lo.le (by omega) (by omega) hgt
  exact htop.2 ⟨hgt.le, htr_top⟩

/-- Strict separation consequence: if `z₀ < z_top` (where `FirstFork q d z₀` and
`FirstBreak q d (d - 1) z_top`) and `z₀` lies in `(2^(q + n - 1), 2^(q + n))`
(`4 * d ≤ n < 8 * d`, `4 * d ≤ q`), then every good `Slice q d z₀ y`
(`Base q d (d - 1) y`):
1. stays strictly below `2^(q + (d + d))` at its pre-cut `2^(q + d) - 1`, and
2. cannot lift across the window via `Triple (actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) z₀ (2^(q + n))`. -/
theorem strict_separation_blocks_good_firstFork_lift (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (h4n : 4 * d ≤ n) (hn8 : n < 8 * d)
    (hf : FirstFork q d z₀) (htop : FirstBreak q d (d - 1) z_top) (hsep : z₀ < z_top)
    (hz0_lo : 2^(q + n - 1) < z₀) (hz0_hi : z₀ < 2^(q + n))
    (sy : Slice q d z₀ y) (hgood : Base q d (d - 1) y) :
    actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1) < 2^(q + (d + d)) ∧
    ¬ Triple (actN (z₀ + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) z₀ (2^(q + n)) := by
  have hlt8 : z₀ < 2^(q + 8 * d) := hz0_hi.trans (pow_lt (by omega))
  have hno_top : ¬ Triple (2^(q + d + (d - 1))) (2^(q + (d + d))) z₀ := fun htr =>
    hsep.not_ge (htop.2 ⟨hf.1.1, htr⟩)
  have hpre_lt :=
    no_good_cut_crossing_at_firstFork_of_no_top_break h H hq hf hlt8 hno_top sy hgood
  refine ⟨hpre_lt, fun htr => ?_⟩
  have hreq :=
    (good_at_firstFork_lift_requires_low_and_cut h H hq hf h4n hn8 hz0_lo hz0_hi sy hgood htr).1
  have h4z : 2^(q + 4 * d) ≤ z₀ := firstFork_ge_four h.toFrame hf
  have h2cut : 2 * 2^(q + (d + d)) ≤ 2^(q + 4 * d) := by
    rw [← pow_succ']
    exact pow_le (by have := h.room; omega)
  omega

end FirstBreakHierarchy

end LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_residue_gt_jump
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_residue_eq_of_le
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_floor_seed_residue_eq
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.split_dot_retract_gt_jump
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.split_low_gt_floor_threshold
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.floor_good_lift_residue_lt_bad
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.cut_crossing_base_forces_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_forces_top_break_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_spawns_top_bad_low
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_at_firstFork_spawns_bad
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.no_good_cut_crossing_at_firstFork_of_no_top_break
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.top_break_cut_crossing_forces_prev_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.exists_firstBreak
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.exists_firstSeedLift
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstFork_le_firstBreak
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstBreak_dyadic_suffix_le
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstBreak_top_le_firstSeedLift
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.strict_separation_blocks_good_firstFork_lift
