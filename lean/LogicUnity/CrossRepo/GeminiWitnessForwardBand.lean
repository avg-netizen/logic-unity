import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow

/-!
# WITNESSES (F): Full `< 8d` Band Dichotomy, First Fork Height `FirstFork`,
  `BreakAt` Action Cascade, and Residue-Quotient Separation (`Raised` Family)

Extending the `RealizeCompletion.Raised` analysis (`RealizeCompletionRaisedWindow`,
A-R2457) across the full open band `4 * d ≤ n < 8 * d` and to arbitrary heights
`z ≥ 2^(q + 2*d)`:

1. **Full `< 8*d` Band Dichotomy (`BandBelowEight`)**:
   - Every `Triple (2^(q+d)) (2^(q+2*d)) z` satisfies `2^(q+4*d) ≤ z` unconditionally
     for any `Frame q d` (`triple_ge_four`).
   - Any non-tight action `f` with `act f (2^(q+d)) < 2^(q+8*d)` either hits
     `2^(q+2*d)` **exactly** at some `b ∈ (2^q, 2^(q+d))` (yielding a zero bit at
     coordinate `2^(q+2*d)` for any `Slice`), or satisfies `act f (2^(q+d) - 1) < 2^(q+2*d)`
     and forces a strictly smaller fork height `z' < act f (2^(q+d))` with
     `2^(q+4*d) ≤ z' ∧ Triple (2^(q+d)) (2^(q+2*d)) z'` (`bad_below_eight_dichotomy`,
     `bad_slice_below_eight_dichotomy`).

2. **First Fork Height `FirstFork q d z₀` (`FirstForkTheory`)**:
   - At the least height `z₀` where `Triple (2^(q+d)) (2^(q+2*d)) z₀` holds
     (assuming `z₀ < 2^(q+8*d)`):
     * Every `Slice` below `z₀` is tight (`slice_tight_below_firstFork`), so
       `Every H q d n` and `Window q d n i` hold for all `n < 8*d` with `2^(q+n) < z₀`
       (`every_below_firstFork`, `window_below_firstFork`).
     * At `z₀` itself, every bad `Slice q d z₀ x` hits `2^(q+2*d)` at some
       `b ∈ (2^(q+1), 2^(q+d-1)]`, has bit `2^(q+2*d)` equal to `0`, and is
       automatically `Low q d z₀ x` (`bad_at_firstFork_hits_cut`,
       `bad_at_firstFork_zero_bit`, `bad_at_firstFork_is_low`).
     * In the window `(2^(q+n-1), 2^(q+n)]` containing `z₀`, `Window q d n i`
       reduces to bad `Low` rows in `[z₀, 2^(q+n)]` (`window_at_firstFork_iff`).

3. **`BreakAt` Action Cascade (`BreakAtAnatomy`)**:
   - Every bad `Slice q d z x` (`¬ Base q d (d - 1) x`, `3 ≤ d`) has a unique
     first-failure index `i ∈ [2, d)` (`exists_unique_breakAt`), at which the
     action matches `2^(q+d+j)` for all `j < i` and is strictly above `2^(q+d+j)`
     for all `i ≤ j < d` (`breakAt_act_profile`).

4. **Residue-Quotient Separation (`ResidueSeparation`)**:
   - For every `Slice q d z x` and `1 ≤ i < d`,
     `seed q d ≤ PositiveResidue (2^(2^(q+d+i)+1)) x`, with equality iff
     `Base q d i x` (`slice_residue_ge_seed`, `slice_residue_eq_seed_iff`).
   - Every good `Slice` has strictly smaller residue modulo `2^(2^(q+d+i)+1)` than
     every bad `Slice` (`good_residue_lt_bad_residue`), and a `BreakAt q d i x`
     row jumps by at least `2^(2^(q+d+(i-1))+1)` above `seed q d`
     (`breakAt_residue_lower`).
   - Consequently, a bad `Low` row `x` at height `z` can beat a good `Low` row `y`
     at the same height `z` (`x < y`) only if its high-bit quotient is strictly
     smaller: `(x - 1) / 2^(2^(q+d+i)+1) < (y - 1) / 2^(2^(q+d+i)+1)`
     (`good_lt_bad_of_quot_le`, `bad_beats_good_same_height_quot_lt`).
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardBand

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
  jump_pow returns_pow)
open LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.CrossRepo.RealizeCompletion.Raised

section Helpers

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

private theorem frame_returns_double (r : Frame q d) :
    Returns (2^(q + (d + d))) (2^q) := by
  have t := r.aligned
  obtain ⟨k, e⟩ := r.gap
  rw [e, ← Nat.mul_two, ← pow_succ] at t ⊢
  exact (Scale.divides t).returns

private theorem frame_four_dvd (r : Frame q d) (hq : 4 * d ≤ q) :
    4 * d ∣ q := by
  obtain ⟨a, ha⟩ := r.base
  obtain ⟨k, hk⟩ := r.gap
  have h4 : 4 * d = 2^(k + 2) := by
    rw [hk, pow_succ, pow_succ]
    omega
  rw [ha, h4] at hq ⊢
  exact pow_dvd_pow 2 (exp_le hq)

private theorem returns_hit_cross {c y : ℕ} (h : Returns x c)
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

private theorem slice_action (h : Range q d n) (H : Leveled)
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

private theorem bad_act_cross (r : Frame q d)
    (h0 : (initial H).act f 0 = 0)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hntight : ¬ Tight H q d f) :
    Cross (2^(q + d)) (2^(q + (d + d))) ((initial H).act f (2^(q + d))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := r.room; omega)
  have u := growth h0 h1 m
  have w := u.eq_or_lt.resolve_left (fun e =>
    hntight fun j l => fill h0 h1 e.symm (Nat.le_of_lt_succ l))
  have g := end_cross (a := q + m) r.source h0
    (h1.trans_le (pow_le (Nat.le_add_right _ m))) w
  rw [h1, show q + (m + 1) + m + 1 = q + (m + 1 + (m + 1)) by omega] at g
  exact g

private theorem cross_to_triple_below_eight (r : Frame q d) (hq : 4 * d ≤ q)
    (hc : Cross (2^(q + d)) (2^(q + (d + d))) z) (hlt : z < 2^(q + 8 * d)) :
    Triple (2^(q + d)) (2^(q + (d + d))) z := by
  have hdvd : d ∣ q + d := dvd_add r.divides (dvd_refl _)
  obtain ⟨k, hk⟩ := r.gap
  have h2d : 2^(k + 1) = d + d := by rw [pow_succ, ← hk, Nat.mul_two]
  have h4dvd : 2^(k + 1 + 1) ∣ q := by
    have h4 := frame_four_dvd r hq
    have h4eq : 2^(k + 1 + 1) = 4 * d := by rw [pow_succ, h2d]; omega
    rwa [h4eq]
  rw [← Nat.add_assoc] at hc ⊢
  apply hc.at_cut (p := q) r.gap hdvd (Nat.le_add_right ..)
    (by rw [h2d]; have := r.room; omega) (by rw [h2d]; omega) h4dvd (Nat.zero_lt_succ k)
  have h8 : q + 2^(k + 1 + 2) = q + 8 * d := by
    rw [pow_succ, pow_succ, h2d]; omega
  rwa [h8]

end Helpers

/-! ## Section 1: Full `< 8*d` Band Dichotomy (`BandBelowEight`) -/

section BandBelowEight

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

/-- Any triple `Triple (2^(q+d)) (2^(q+2*d)) z` forces `2^(q+4*d) ≤ z`
unconditionally for any `Frame q d` (no `4*d ≤ q` hypothesis needed). -/
theorem triple_ge_four (r : Frame q d) (htr : Triple (2^(q + d)) (2^(q + (d + d))) z) :
    2^(q + 4 * d) ≤ z := by
  have hlt1 : 2^(q + d) < 2^(q + (d + d)) := pow_lt (by have := r.room; omega)
  have hlt2 : 2^(q + (d + d)) < z := by
    let N := max (2^(q + (d + d))) z + 1
    have h1N : 2^(q + d) < N := hlt1.trans (Nat.lt_succ_of_le (le_max_left _ _))
    have h2N : 2^(q + (d + d)) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hzN : z < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨w, _, hw1, hw2⟩ := (triple_iff h1N h2N hzN).mp htr
    have hlt := actN_strict_active hlt1 (hw1.trans_lt h2N)
    rwa [hw1, hw2] at hlt
  have hpc : PosCross (2^(q + (d + d))) z :=
    ⟨2^(q + d), Nat.two_pow_pos _, hlt1, 2^(q + (d + d)), le_rfl, hlt2, htr⟩
  have hb := hpc.band (frame_returns_double r)
  rwa [show q + (d + d) + (d + d) = q + 4 * d by omega] at hb

/-- Generalized exact cut-hitting: if `f` maps `2^q ↦ 2^(q+d)`, crosses `2^(q+2*d)`
by `2^(q+d) - 1`, and ends strictly below `2^(q+8*d)`, then `f` hits `2^(q+2*d)`
**exactly** at some input `b` with `2^q < b < 2^(q+d)`. -/
theorem bad_hits_cut_exact_pred (r : Frame q d) (hq : 4 * d ≤ q)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hcross : 2^(q + (d + d)) ≤ (initial H).act f (2^(q + d) - 1))
    (hroof : (initial H).act f (2^(q + d)) < 2^(q + 8 * d)) :
    ∃ b, 2^q < b ∧ b < 2^(q + d) ∧ (initial H).act f b = 2^(q + (d + d)) := by
  have hroom := r.room
  have hlt_cut : (initial H).act f (2^q) < 2^(q + (d + d)) := by
    rw [h1]; exact pow_lt (by omega)
  obtain ⟨a, b, hqa, hab, hbx, hau, hbu, htr⟩ :=
    returns_hit_cross r.source hlt_cut hcross
  have hqb : 2^q < b := hqa.trans_lt hab
  refine ⟨b, hqb, hbx, ?_⟩
  rcases hbu.eq_or_lt with heq | hgt
  · exact heq.symm
  · exfalso
    have hact_a_ge : 2^(q + d) ≤ (initial H).act f a := by
      rw [← h1]; exact ((initial H).act_strictMono f).monotone hqa
    have ha_pos : 0 < (initial H).act f a := (Nat.two_pow_pos _).trans_le hact_a_ge
    let c := (initial H).act f a
    have hl : 2^c.log2 ≤ c := Nat.log2_self_le ha_pos.ne'
    have hu : c < 2^(c.log2 + 1) := Nat.lt_log2_self
    have hr : c.log2 < q + (d + d) := exp_lt (hl.trans_lt hau)
    have he : q + d ≤ c.log2 := Nat.le_of_lt_succ (exp_lt (hact_a_ge.trans_lt hu))
    have hact_b_lt : (initial H).act f b < (initial H).act f (2^(q + d)) :=
      (initial H).act_strictMono f hbx
    have hp : 2^(c.log2 + 1) ≤ (initial H).act f b := (pow_le hr).trans hbu
    rw [pow_succ, Nat.mul_two] at hp hu
    have hj := htr.back_interval (dvd_refl _) hl hu hp hact_b_lt
    have hdvd : d ∣ q + d := dvd_add r.divides (dvd_refl _)
    obtain ⟨k, hk⟩ := r.gap
    have hbu' : 2^(q + d + 2^k) ≤ (initial H).act f b := by
      rwa [← hk, Nat.add_assoc]
    have hr' : c.log2 < q + d + 2^k := by
      rw [← hk, Nat.add_assoc]; exact hr
    have hm := hj.back_exp (hk ▸ hdvd) he hr' hbu' hact_b_lt
    have h2d : 2^(k + 1) = d + d := by rw [pow_succ, ← hk, Nat.mul_two]
    have h4dvd : 2^(k + 2) ∣ q := by
      have h4 := frame_four_dvd r hq
      have h4eq : 2^(k + 2) = 4 * d := by rw [pow_succ, pow_succ, hk]; omega
      rwa [h4eq]
    have h2dvd : 2^(k + 1) ∣ q := (pow_dvd_pow 2 (Nat.le_succ _)).trans h4dvd
    have hw := hm.back_exp h2dvd (Nat.le_add_right q d)
      (by rw [h2d]; omega) (by rw [h2d]; exact hgt.le) hact_b_lt
    have hsharp := (hw.sharp_price hact_b_lt h4dvd (Nat.zero_lt_succ k)
      (by rw [h2d]; exact hgt)).1
    have h8eq : q + 2^(k + 1 + 2) = q + 8 * d := by
      rw [pow_succ, pow_succ, h2d]; omega
    rw [h8eq] at hsharp
    exact hroof.not_ge hsharp

/-- Full `< 8*d` dichotomy for non-tight actions: every non-tight `f` with
endpoint strictly below `2^(q+8*d)` either hits `2^(q+2*d)` exactly in
`(2^q, 2^(q+d))`, or stays strictly below `2^(q+2*d)` at `2^(q+d) - 1` and
forces a strictly smaller fork height `z' < act f (2^(q+d))`. -/
theorem bad_below_eight_dichotomy (r : Frame q d) (hq : 4 * d ≤ q)
    (h0 : (initial H).act f 0 = 0)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hroof : (initial H).act f (2^(q + d)) < 2^(q + 8 * d))
    (hntight : ¬ Tight H q d f) :
    (∃ b, 2^q < b ∧ b < 2^(q + d) ∧ (initial H).act f b = 2^(q + (d + d))) ∨
    ((initial H).act f (2^(q + d) - 1) < 2^(q + (d + d)) ∧
      ∃ z' < (initial H).act f (2^(q + d)),
        2^(q + 4 * d) ≤ z' ∧ Triple (2^(q + d)) (2^(q + (d + d))) z') := by
  rcases le_or_gt (2^(q + (d + d))) ((initial H).act f (2^(q + d) - 1)) with hge | hlt
  · exact Or.inl (bad_hits_cut_exact_pred r hq h1 hge hroof)
  · right
    refine ⟨hlt, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := r.room; omega)
    have hgrow := growth h0 h1 m
    have hgt : 2^(q + (m + 1) + m) < (initial H).act f (2^(q + m)) :=
      hgrow.eq_or_lt.resolve_left (fun e =>
        hntight fun j l => fill h0 h1 e.symm (Nat.le_of_lt_succ l))
    have hmid_lt : (initial H).act f (2^(q + m)) < 2^(q + (m + 1) + m + 1) := by
      have hsub : 2^(q + m) ≤ 2^(q + (m + 1)) - 1 :=
        Nat.le_sub_one_of_lt (pow_lt (by omega))
      have hmono := ((initial H).act_strictMono f).monotone hsub
      exact hmono.trans_lt (by rwa [show q + (m + 1) + m + 1 = q + (m + 1 + (m + 1)) by omega])
    have htr0 : Triple 0 ((initial H).act f (2^(q + m))) ((initial H).act f (2^(q + (m + 1)))) := by
      have t := carry_triple (jump_pow (q + m)) f
      rwa [h0, show q + m + 1 = q + (m + 1) by omega] at t
    obtain ⟨z', hz'lt, hcr⟩ := over_cross H htr0 hgt hmid_lt
    have hcr' : Cross (2^(q + (m + 1))) (2^(q + (m + 1 + (m + 1)))) z' := by
      have hlo : 2^(q + (m + 1)) ≤ (initial H).act f (2^(q + m)) :=
        (pow_le (by omega)).trans hgt.le
      rw [show q + (m + 1) + m + 1 = q + (m + 1 + (m + 1)) by omega] at hcr
      exact hcr.lower hlo
    have htr' := cross_to_triple_below_eight r hq hcr' (hz'lt.trans hroof)
    exact ⟨z', hz'lt, triple_ge_four r htr', htr'⟩

/-- General zero-bit law: any `Slice q d z x` (`2^(q+2*d) < z`) whose action
hits `2^(q+2*d)` at some input `b` has bit `2^(q+2*d)` equal to `0`. -/
theorem slice_zero_bit_of_cut_hit (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) < z) (s : Slice q d z x)
    (hhit : ∃ b, actN (z + 1) (shiftWord (x - 1)) b = 2^(q + (d + d))) :
    PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
      PositiveResidue (2^(2^(q + (d + d)))) x := by
  obtain ⟨b, hb⟩ := hhit
  let R := 2^(q + (d + d))
  let w := shiftWord (x - 1)
  obtain ⟨hc, _, _, _, _⟩ := slice_action h H hlo.le s
  have hqM : 2^q < z + 1 := (pow_lt (by have := h.room; omega)).trans (hlo.trans (Nat.lt_succ_self _))
  have hsig : sigN (z + 1) w = 2^q := (finite_critical H (w := w) hqM).mpr hc
  have hsig_lt : sigN (z + 1) w < R := by
    rw [hsig]; exact pow_lt (by have := h.room; omega)
  have hunch : evalL (R + 1) w = evalL R w :=
    RealizeTapePointwise.unchanged hsig_lt hb (hlo.trans (Nat.lt_succ_self _))
  have hx : evalL (z + 1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have h1 : evalL (R + 1) w = PositiveResidue (2^(R + 1)) x := by
    rw [← hx, AppMovingObserver.evalL_residue (hlo.trans (Nat.lt_succ_self _))]
  have h2 : evalL R w = PositiveResidue (2^R) x := by
    have hRpos : 0 < R := Nat.two_pow_pos _
    have hRpred : R - 1 + 1 = R := by omega
    rw [← hx, ← hRpred, AppMovingObserver.evalL_residue (by omega : R - 1 < z + 1)]
  rw [← h1, ← h2, hunch]

/-- Slice-level `< 8*d` dichotomy: every bad `Slice q d z x` in `[2^(q+2*d), 2^(q+8*d))`
either hits `2^(q+2*d)` exactly at some `b ∈ (2^(q+1), 2^(q+d))` and has zero bit at
`2^(q+2*d)`, or forces a strictly smaller fork height `z' < z` with `2^(q+4*d) ≤ z'`. -/
theorem bad_slice_below_eight_dichotomy (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hlo : 2^(q + (d + d)) ≤ z) (hhi : z < 2^(q + 8 * d))
    (s : Slice q d z x) (hi : i < d) (hbad : ¬ Base q d i x) :
    ((∃ b, 2^(q + 1) < b ∧ b < 2^(q + d) ∧
        actN (z + 1) (shiftWord (x - 1)) b = 2^(q + (d + d))) ∧
      PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
        PositiveResidue (2^(2^(q + (d + d)))) x) ∨
    (∃ z' < z, 2^(q + 4 * d) ≤ z' ∧ Triple (2^(q + d)) (2^(q + (d + d))) z') := by
  obtain ⟨_, h0, h1, hend, hbase⟩ := slice_action h H hlo s
  have hntight : ¬ Tight H q d (term (initial H) (root H) (shiftWord (x - 1))) := by
    intro ht; exact hbad ((hbase i hi).mpr (ht i hi))
  have hroof : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d)) <
      2^(q + 8 * d) := hend.trans_lt hhi
  rcases bad_below_eight_dichotomy h.toFrame hq h0 h1 hroof hntight with
    ⟨b, _, hbx, hbeq⟩ | ⟨_, z', hz'lt, h4z', htr'⟩
  · left
    have hact1 : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + 1)) =
        2^(q + d + 1) := (hbase 1 h.room).mp s.2.2.1
    have hb_gt1 : 2^(q + 1) < b := by
      by_contra! hle1
      have hmono := ((initial H).act_strictMono
        (term (initial H) (root H) (shiftWord (x - 1)))).monotone hle1
      rw [hact1, hbeq] at hmono
      exact h.inside.not_ge hmono
    have hRltz : 2^(q + (d + d)) < z := by
      have hlt := ((initial H).act_strictMono
        (term (initial H) (root H) (shiftWord (x - 1)))) hbx
      rwa [hbeq, hend] at hlt
    have hbleM : b ≤ z + 1 :=
      hbx.le.trans ((pow_le (by omega)).trans (hlo.trans (Nat.le_succ _)))
    have hRltM : 2^(q + (d + d)) < z + 1 := hRltz.trans (Nat.lt_succ_self _)
    have hhit : actN (z + 1) (shiftWord (x - 1)) b = 2^(q + (d + d)) :=
      (finite_image H hbleM hRltM).mpr hbeq
    exact ⟨⟨b, hb_gt1, hbx, hhit⟩, slice_zero_bit_of_cut_hit h H hRltz s ⟨b, hhit⟩⟩
  · right
    rw [hend] at hz'lt
    exact ⟨z', hz'lt, h4z', htr'⟩

end BandBelowEight

/-! ## Section 2: First Fork Height `FirstFork q d z₀` (`FirstForkTheory`) -/

section FirstForkTheory

variable {H : Leveled} {q d n i z z₀ x : ℕ}

/-- `z₀` is the least height `≥ 2^(q+2*d)` at which `Triple (2^(q+d)) (2^(q+2*d)) z₀` holds. -/
def FirstFork (q d z₀ : ℕ) :=
  IsLeast {z | 2^(q + (d + d)) ≤ z ∧ Triple (2^(q + d)) (2^(q + (d + d))) z} z₀

/-- The first fork height always lies at or above `2^(q + 4*d)`. -/
theorem firstFork_ge_four (r : Frame q d) (hf : FirstFork q d z₀) :
    2^(q + 4 * d) ≤ z₀ :=
  triple_ge_four r hf.1.2

/-- Every `Slice` at height `z < min z₀ (2^(q+8*d))` is tight (`∀ j < d, Base q d j x`). -/
theorem slice_tight_below_firstFork (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀)
    (hlo : 2^(q + (d + d)) ≤ z) (hlt0 : z < z₀) (hlt8 : z < 2^(q + 8 * d))
    (s : Slice q d z x) :
    ∀ j < d, Base q d j x := by
  intro j hj
  by_contra hbad
  obtain ⟨_, h0, h1, hend, hbase⟩ := slice_action h H hlo s
  have hntight : ¬ Tight H q d (term (initial H) (root H) (shiftWord (x - 1))) := by
    intro ht; exact hbad ((hbase j hj).mpr (ht j hj))
  have hcr := bad_act_cross h.toFrame h0 h1 hntight
  rw [hend] at hcr
  have htr := cross_to_triple_below_eight h.toFrame hq hcr hlt8
  exact hlt0.not_ge (hf.2 ⟨hlo, htr⟩)

/-- For every `n < 8*d` with `2^(q+n) < z₀`, `Every H q d n` holds unconditionally
(strictly extending `Range.four` whenever `2^(q+4*d) < z₀`). -/
theorem every_below_firstFork (h : Range q d n) (H : Leveled)
    (hf : FirstFork q d z₀) (hn8 : n < 8 * d) (hlt0 : 2^(q + n) < z₀) :
    Every H q d n := by
  apply h.no_fork H hn8
  intro hfork
  exact hlt0.not_ge (hf.2 ⟨pow_le (by have := h.bottom; omega), hfork⟩)

/-- For every `d + d < n < 8*d` with `2^(q+n) < z₀`, `Window q d n i` holds vacuously. -/
theorem window_below_firstFork (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hd2 : d + d < n) (hn8 : n < 8 * d)
    (hlt0 : 2^(q + n) < z₀) (hi : i < d) :
    Window q d n i := by
  intro z x hzlo hzhi hx hbad
  have hlo : 2^(q + (d + d)) ≤ z :=
    (pow_le (by omega)).trans hzlo.le
  exfalso
  exact hbad (slice_tight_below_firstFork h H hq hf hlo (hzhi.trans_lt hlt0)
    (hzhi.trans_lt (pow_lt (by omega))) hx.1 i hi)

/-- At `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` hits `2^(q+2*d)` at some
`b ∈ (2^(q+1), 2^(q+d))`. -/
theorem bad_at_firstFork_hits_cut (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (s : Slice q d z₀ x) (hi : i < d) (hbad : ¬ Base q d i x) :
    ∃ b, 2^(q + 1) < b ∧ b < 2^(q + d) ∧
      actN (z₀ + 1) (shiftWord (x - 1)) b = 2^(q + (d + d)) := by
  rcases bad_slice_below_eight_dichotomy h H hq hf.1.1 hlt8 s hi hbad with
    ⟨hhit, _⟩ | ⟨z', hz'lt, h4z', htr'⟩
  · exact hhit
  · exfalso
    have hlo' : 2^(q + (d + d)) ≤ z' := (pow_le (by have := h.room; omega)).trans h4z'
    exact hz'lt.not_ge (hf.2 ⟨hlo', htr'⟩)

/-- At `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` has bit `2^(q+2*d)` equal to `0`. -/
theorem bad_at_firstFork_zero_bit (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (s : Slice q d z₀ x) (hi : i < d) (hbad : ¬ Base q d i x) :
    PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
      PositiveResidue (2^(2^(q + (d + d)))) x := by
  have hRlt : 2^(q + (d + d)) < z₀ :=
    (pow_lt (by have := h.room; omega)).trans_le (firstFork_ge_four h.toFrame hf)
  obtain ⟨b, _, _, hb⟩ := bad_at_firstFork_hits_cut h H hq hf hlt8 s hi hbad
  exact slice_zero_bit_of_cut_hit h H hRlt s ⟨b, hb⟩

/-- At `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` is automatically lower-half
(`Low q d z₀ x`): no upper-half bad `Slice` exists at `z₀`. -/
theorem bad_at_firstFork_is_low (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (hlt8 : z₀ < 2^(q + 8 * d))
    (s : Slice q d z₀ x) (hi : i < d) (hbad : ¬ Base q d i x) :
    Low q d z₀ x := by
  have h2lt : 2^(q + (d + d)) < z₀ :=
    (pow_lt (by have := h.room; omega)).trans_le (firstFork_ge_four h.toFrame hf)
  obtain ⟨t, hlt, hle, y, sy, hor, hmove⟩ := s.retract h.inside h2lt.le
  rcases hle.eq_or_lt with rfl | hlt_top
  · rcases hor with heq | hlow
    · exact (h2lt.ne heq.symm).elim
    · rw [move_self] at hmove; subst hmove; exact ⟨sy, hlow⟩
  · exfalso
    have hbi : 2^(q + d + i) < t := (h.toFrame.below hi).trans_le hlt
    have hbad_y : ¬ Base q d i y := by
      rwa [hmove, base_move hlt_top hbi sy.1] at hbad
    exact hbad_y (slice_tight_below_firstFork h H hq hf hlt hlt_top (hlt_top.trans hlt8) sy i hi)

/-- In the window `(2^(q+n-1), 2^(q+n)]` containing `z₀` (`4*d ≤ n < 8*d`),
`Window q d n i` reduces to bad `Low` rows in `[z₀, 2^(q+n)]`. -/
theorem window_at_firstFork_iff (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hf : FirstFork q d z₀) (h4n : 4 * d ≤ n) (hn8 : n < 8 * d)
    (hz0_lo : 2^(q + n - 1) < z₀) (hi : i < d) :
    Window q d n i ↔
      ∀ z x, z₀ ≤ z → z ≤ 2^(q + n) → Low q d z x → ¬ Base q d i x →
        ∃ t y, z ≤ t ∧ t ≤ 2^(q + n) ∧ Low q d t y ∧ Base q d i y ∧ Beats t y z x := by
  constructor
  · intro hw z x hz0 hzhi hx hbad
    exact hw z x (hz0_lo.trans_le hz0) hzhi hx hbad
  · intro hcond z x hzlo hzhi hx hbad
    rcases lt_or_ge z z₀ with hlt0 | hge0
    · exfalso
      have hlo : 2^(q + (d + d)) ≤ z :=
        (pow_le (by have := h.room; omega)).trans hzlo.le
      have hlt8 : z < 2^(q + 8 * d) := hzhi.trans_lt (pow_lt (by omega))
      exact hbad (slice_tight_below_firstFork h H hq hf hlo hlt0 hlt8 hx.1 i hi)
    · exact hcond z x hge0 hzhi hx hbad

end FirstForkTheory

/-! ## Section 3: `BreakAt` Action Cascade (`BreakAtAnatomy`) -/

section BreakAtAnatomy

variable {H : Leveled} {q d n i z x : ℕ}

private theorem base_mono_aux {a b : ℕ} (hab : a ≤ b) (hb : Base q d b x) : Base q d a x := by
  unfold Base at hb ⊢
  have hdvd : 2^(2^(q + d + a) + 1) ∣ 2^(2^(q + d + b) + 1) :=
    pow_dvd_pow 2 (Nat.succ_le_succ (pow_le (by omega)))
  have h1 : PositiveResidue (2^(2^(q + d + a) + 1)) (PositiveResidue (2^(2^(q + d + b) + 1)) x) =
      PositiveResidue (2^(2^(q + d + a) + 1)) x := by
    unfold PositiveResidue
    have hpos : 0 < 2^(2^(q + d + b) + 1) := Nat.two_pow_pos _
    have hsub : (x - 1) % 2^(2^(q + d + b) + 1) + 1 - 1 = (x - 1) % 2^(2^(q + d + b) + 1) := by omega
    rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hsmall : PositiveResidue (2^(2^(q + d + b) + 1)) x < 2^(2^(q + d + a) + 1) := by
    have hlt : 2^(2^(q + d)) < 2^(2^(q + d + a) + 1) :=
      pow_lt (Nat.lt_succ_of_le (pow_le (by omega)))
    have hle : PositiveResidue (2^(2^(q + d + b) + 1)) x ≤ 2^(2^(q + d)) :=
      Nat.le.intro hb
    exact hle.trans_lt hlt
  have hpos' : 0 < PositiveResidue (2^(2^(q + d + b) + 1)) x := by
    unfold PositiveResidue; omega
  have hid := positiveResidue_identity hpos' hsmall.le
  rw [hid] at h1
  rw [← h1]
  exact hb

/-- Every bad `Slice q d z x` (`¬ Base q d (d - 1) x`, `3 ≤ d`) has a unique
first-break index `i` with `2 ≤ i < d` and `BreakAt q d i x`. -/
theorem exists_unique_breakAt (hd : 3 ≤ d) (s : Slice q d z x)
    (hbad : ¬ Base q d (d - 1) x) :
    ∃! i, 2 ≤ i ∧ i < d ∧ BreakAt q d i x := by
  have hex : ∃ i, ¬ Base q d i x := ⟨d - 1, hbad⟩
  classical
  let i := Nat.find hex
  have hi_bad : ¬ Base q d i x := Nat.find_spec hex
  have hi_min : ∀ j < i, Base q d j x := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hi_le : i ≤ d - 1 := Nat.find_min' hex hbad
  have hi_lt : i < d := by omega
  have hi_ge2 : 2 ≤ i := by
    by_contra! hlt2
    have hle1 : i ≤ 1 := by omega
    exact hi_bad (base_mono_aux hle1 s.2.2.1)
  refine ⟨i, ⟨hi_ge2, hi_lt, hi_min, hi_bad⟩, ?_⟩
  rintro j ⟨_, _, hj_min, hj_bad⟩
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · exact (hj_bad (hi_min j hlt)).elim
  · rfl
  · exact (hi_bad (hj_min i hgt)).elim

/-- Full action profile of `BreakAt q d i x`: the action matches `2^(q+d+j)`
for every `j < i` and is strictly above `2^(q+d+j)` for every `i ≤ j < d`. -/
theorem breakAt_act_profile (h : Range q d n) (H : Leveled)
    (hlo : 2^(q + (d + d)) ≤ z) (s : Slice q d z x)
    (hid : i < d) (hbrk : BreakAt q d i x) :
    let f := term (initial H) (root H) (shiftWord (x - 1))
    (∀ j < i, (initial H).act f (2^(q + j)) = 2^(q + d + j)) ∧
    (∀ j, i ≤ j → j < d → 2^(q + d + j) < (initial H).act f (2^(q + j))) := by
  intro f
  obtain ⟨_, h0, h1, _, hbase⟩ := slice_action h H hlo s
  refine ⟨fun j hj => (hbase j (hj.trans hid)).mp (hbrk.1 j hj), fun j hij hjd => ?_⟩
  have hge : 2^(q + d + j) ≤ (initial H).act f (2^(q + j)) := growth h0 h1 j
  rcases hge.eq_or_lt with heq | hgt
  · exfalso
    have hi_eq : (initial H).act f (2^(q + i)) = 2^(q + d + i) :=
      fill h0 h1 heq.symm hij
    exact hbrk.2 ((hbase i hid).mpr hi_eq)
  · exact hgt

end BreakAtAnatomy

/-! ## Section 4: Residue-Quotient Separation (`ResidueSeparation`) -/

section ResidueSeparation

variable {q d i z z' x y : ℕ}

private theorem pos_res_decomp {m a : ℕ} (ha : 0 < a) :
    a = (a - 1) / m * m + PositiveResidue m a := by
  unfold PositiveResidue
  have hdiv := Nat.div_add_mod (a - 1) m
  have hmul : m * ((a - 1) / m) = (a - 1) / m * m := Nat.mul_comm _ _
  omega

/-- For every `Slice q d z x` and `1 ≤ i`, `PositiveResidue (2^(2^(q+d+i)+1)) x`
is at least `seed q d`. -/
theorem slice_residue_ge_seed (hi1 : 1 ≤ i) (s : Slice q d z x) :
    seed q d ≤ PositiveResidue (2^(2^(q + d + i) + 1)) x := by
  have hb1 : Base q d 1 x := s.2.2.1
  set M1 := 2^(2^(q + d + 1) + 1)
  set Mi := 2^(2^(q + d + i) + 1)
  have hdvd : M1 ∣ Mi := pow_dvd_pow 2 (Nat.succ_le_succ (pow_le (by omega)))
  have hr1 : PositiveResidue M1 x = seed q d := by
    unfold Base at hb1; unfold seed; exact Nat.eq_sub_of_add_eq hb1
  have hmod : PositiveResidue M1 (PositiveResidue Mi x) = PositiveResidue M1 x := by
    unfold PositiveResidue
    have hsub : (x - 1) % Mi + 1 - 1 = (x - 1) % Mi := by omega
    rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hpos_i : 0 < PositiveResidue Mi x := by unfold PositiveResidue; omega
  have hdec := pos_res_decomp (m := M1) hpos_i
  rw [hmod, hr1] at hdec
  omega

/-- For every `Slice q d z x` (`1 ≤ i < d`), `PositiveResidue (2^(2^(q+d+i)+1)) x = seed q d`
if and only if `Base q d i x`. -/
theorem slice_residue_eq_seed_iff (hroom : 1 < d) :
    PositiveResidue (2^(2^(q + d + i) + 1)) x = seed q d ↔ Base q d i x := by
  have hlt : 2^(2^q) < 2^(2^(q + d)) := pow_lt (pow_lt (by omega))
  unfold seed Base
  omega

/-- Every good `Slice` has strictly smaller residue modulo `2^(2^(q+d+i)+1)` than
every bad `Slice` (`1 ≤ i < d`), at any heights `z, z'`. -/
theorem good_residue_lt_bad_residue (hroom : 1 < d) (hi1 : 1 ≤ i)
    (sx : Slice q d z' x)
    (hgood : Base q d i y) (hbad : ¬ Base q d i x) :
    PositiveResidue (2^(2^(q + d + i) + 1)) y <
      PositiveResidue (2^(2^(q + d + i) + 1)) x := by
  have hy := (slice_residue_eq_seed_iff (q := q) (d := d) (i := i) hroom).mpr hgood
  have hge := slice_residue_ge_seed hi1 sx
  have hne : PositiveResidue (2^(2^(q + d + i) + 1)) x ≠ seed q d :=
    fun heq => hbad ((slice_residue_eq_seed_iff hroom).mp heq)
  rw [hy]
  omega

/-- Any `BreakAt q d i x` row (`2 ≤ i < d`) jumps by at least `2^(2^(q+d+(i-1))+1)`
above `seed q d` modulo `2^(2^(q+d+i)+1)`. -/
theorem breakAt_residue_lower (hroom : 1 < d) (hi2 : 2 ≤ i)
    (hbrk : BreakAt q d i x) :
    seed q d + 2^(2^(q + d + (i - 1)) + 1) ≤
      PositiveResidue (2^(2^(q + d + i) + 1)) x := by
  set Mp := 2^(2^(q + d + (i - 1)) + 1)
  set Mi := 2^(2^(q + d + i) + 1)
  have hdvd : Mp ∣ Mi := pow_dvd_pow 2 (Nat.succ_le_succ (pow_le (by omega)))
  have hbp : Base q d (i - 1) x := hbrk.1 (i - 1) (by omega)
  have hrp : PositiveResidue Mp x = seed q d :=
    (slice_residue_eq_seed_iff hroom).mpr hbp
  have hmod : PositiveResidue Mp (PositiveResidue Mi x) = PositiveResidue Mp x := by
    unfold PositiveResidue
    have hsub : (x - 1) % Mi + 1 - 1 = (x - 1) % Mi := by omega
    rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
  have hpos_i : 0 < PositiveResidue Mi x := by unfold PositiveResidue; omega
  have hdec := pos_res_decomp (m := Mp) hpos_i
  rw [hmod, hrp] at hdec
  have hq_ne : (PositiveResidue Mi x - 1) / Mp ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul, Nat.zero_add] at hdec
    exact hbrk.2 ((slice_residue_eq_seed_iff hroom).mp hdec)
  have hq_ge1 : 1 ≤ (PositiveResidue Mi x - 1) / Mp := Nat.pos_of_ne_zero hq_ne
  have hmul : Mp ≤ (PositiveResidue Mi x - 1) / Mp * Mp :=
    Nat.le_mul_of_pos_left Mp hq_ge1
  omega

/-- If a good `Slice` `y` and a bad `Slice` `x` satisfy
`(y - 1) / 2^(2^(q+d+i)+1) ≤ (x - 1) / 2^(2^(q+d+i)+1)`, then `y < x`. -/
theorem good_lt_bad_of_quot_le (hroom : 1 < d) (hi1 : 1 ≤ i)
    (sy : Slice q d z y) (sx : Slice q d z' x)
    (hgood : Base q d i y) (hbad : ¬ Base q d i x)
    (hquot : (y - 1) / 2^(2^(q + d + i) + 1) ≤ (x - 1) / 2^(2^(q + d + i) + 1)) :
    y < x := by
  set M := 2^(2^(q + d + i) + 1)
  have hy := pos_res_decomp (m := M) sy.1
  have hx := pos_res_decomp (m := M) sx.1
  have hres : PositiveResidue M y < PositiveResidue M x :=
    good_residue_lt_bad_residue hroom hi1 sx hgood hbad
  have hmul : (y - 1) / M * M ≤ (x - 1) / M * M := Nat.mul_le_mul_right M hquot
  omega

/-- Contrapositive at a fixed height `z`: a bad `Low` row `x` can beat a good `Low`
row `y` at the same height `z` (`x < y`) only if its high-bit quotient is strictly
smaller: `(x - 1) / 2^(2^(q+d+i)+1) < (y - 1) / 2^(2^(q+d+i)+1)`. -/
theorem bad_beats_good_same_height_quot_lt (hroom : 1 < d) (hi1 : 1 ≤ i)
    (sy : Slice q d z y) (sx : Slice q d z x)
    (hgood : Base q d i y) (hbad : ¬ Base q d i x)
    (hxy : x < y) :
    (x - 1) / 2^(2^(q + d + i) + 1) < (y - 1) / 2^(2^(q + d + i) + 1) := by
  by_contra! hge
  exact hxy.not_gt (good_lt_bad_of_quot_le hroom hi1 sy sx hgood hbad hge)

end ResidueSeparation

end LogicUnity.CrossRepo.GeminiWitnessForwardBand

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.triple_ge_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_hits_cut_exact_pred
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_below_eight_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_zero_bit_of_cut_hit
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_slice_below_eight_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.firstFork_ge_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_tight_below_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.every_below_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.window_below_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_hits_cut
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_zero_bit
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_is_low
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.window_at_firstFork_iff
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.exists_unique_breakAt
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.breakAt_act_profile
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_residue_ge_seed
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_residue_eq_seed_iff
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.good_residue_lt_bad_residue
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.breakAt_residue_lower
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.good_lt_bad_of_quot_le
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_beats_good_same_height_quot_lt
