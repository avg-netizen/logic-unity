import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow

/-!
# Exact cut-hitting, zero-bit, and lower-half laws at the 4d boundary

In the raised family (`RealizeCompletion.Raised`), the barrier below `4 * d`
forces every `Slice` strictly below `2^(q + 4*d)` to be tight. Here we analyze
what happens to non-tight actions and bad `Slice` rows at and above the
critical threshold `z = 2^(q + 4*d)` (and below `2^(q + 8*d)`):

1. Below `2^(q + 4*d)`, every `Slice` has `act f (2^(q+d) - 1) < 2^(q+2*d)`.
2. Any non-tight action `f` either jumps across `2^(q+2*d)` already at
   `2^(q+d-1)` or has endpoint strictly above `2^(q+4*d)`. At `z = 2^(q+4*d)`
   itself, every non-tight `f` satisfies
   `2^(q+2*d) ≤ act f (2^(q+d-1)) ≤ 2^(q+4*d-1)`.
3. Whenever a non-tight action reaches `2^(q+2*d)` by `2^(q+d-1)` and ends
   strictly below `2^(q+8*d)`, it must hit the cut `2^(q+2*d)` **exactly** at
   some input `b` with `2^q < b ≤ 2^(q+d-1)` (and `2^(q+1) < b` for a `Slice`).
4. Consequently, every bad `Slice` at `z = 2^(q+4*d)` has a zero bit at
   coordinate `2^(q+2*d)`:
   `PositiveResidue (2^(2^(q+2*d)+1)) x = PositiveResidue (2^(2^(q+2*d))) x`.
5. Every bad `Slice` at `z = 2^(q+4*d)` is automatically lower-half
   (`Low q d (2^(q+4*d)) x`): no upper-half bad `Slice` exists at the `4*d`
   boundary. Combined with `Range.split`, any triple
   `Triple (2^(q+d+i)) (2^(q+2*d)) (2^(q+4*d))` produces a bad `Low` row with
   `BreakAt q d i y`.
6. This yields a sharpened equivalence for `Window q d (4*d) i` restricting
   bad competitors to zero-bit, cut-hitting `Low` rows at `2^(q+4*d)`.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardRaised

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
open RealizeTapePointwise (Triple Returns PosCross Scale pow_lt pow_le exp_lt exp_le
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
  obtain ⟨b, hb⟩ := r.gap
  have h1 : 2^(b + 2) ≤ 2^a := by
    rw [pow_succ, pow_succ, ← hb, ← ha]
    omega
  have h2 : 2^(b + 2) ∣ 2^a := pow_dvd_pow 2 (exp_le h1)
  rw [← ha] at h2
  rwa [show 4 * d = 2^(b + 2) by rw [pow_succ, pow_succ, ← hb]; omega]

private theorem tight_below_four (r : Frame q d)
    (h0 : (initial H).act f 0 = 0)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hz : (initial H).act f (2^(q + d)) < 2^(q + 4 * d)) :
    Tight H q d f := by
  intro j hj
  have hz' : (initial H).act f (2^(q + d)) < 2^(q + (d + d) + (d + d)) := by
    have : q + 4 * d = q + (d + d) + (d + d) := by omega
    rwa [← this]
  exact agreement (frame_returns_double r) r.source (Nat.add_assoc q d d) h0 h1 hz' hj

/-- Extract the `initial H` action and exact endpoint/base identities from a `Slice`. -/
theorem slice_to_action (h : Range q d n) (H : Leveled)
    (hl : 2^(q + (d + d)) ≤ z) (s : Slice q d z x) :
    let w := shiftWord (x - 1)
    let f := term (initial H) (root H) w
    (initial H).crit f = 2^q ∧
    (initial H).act f 0 = 0 ∧
    (initial H).act f (2^q) = 2^(q + d) ∧
    (initial H).act f (2^(q + d)) = z ∧
    (∀ j < d, Base q d j x ↔ (initial H).act f (2^(q + j)) = 2^(q + d + j)) := by
  intro w f
  let M := z + 1
  have xz : evalL M w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have hqdz : 2^(q + d) < z := (pow_lt (show q + d < q + (d + d) by have := h.room; omega)).trans_le hl
  have hqd1z : 2^(q + d + 1) < z := h.inside.trans_le hl
  have hqdM : 2^(q + d) < M := hqdz.trans (Nat.lt_succ_self _)
  have hqd1M : 2^(q + d + 1) < M := hqd1z.trans (Nat.lt_succ_self _)
  have a1 : AtBase w q d 1 := (base_at hqd1M).mp (by rw [xz]; exact s.2.2.1)
  have r := h.floor.winner_ok H
  have j1 := r.twice h.toFrame (by omega) 1 h.room
  have e1 := r.residue h.toFrame j1
  have l1 := Nat.add_right_cancel (a1.trans e1.symm)
  have hp : 2^q < 2^(q + d + 1) + 1 := Nat.lt_succ_of_le (pow_le (by omega))
  have hc : (initial H).crit f = 2^q := (finite_critical H (w := w) hp).mp
    ((RoadWitnessRigid.same_residue l1).1.trans
      ((finite_critical H hp (w := selected q d (d + d))).mpr r.1.choose_spec))
  have h0 : (initial H).act f 0 = 0 :=
    (initial H).crit_fix f 0 ((Nat.two_pow_pos _).trans_eq hc.symm)
  have hfirst : (initial H).act f (2^q) = 2^(q + d) :=
    same_image H l1 hp.le (Nat.lt_succ_of_le (pow_le (Nat.le_succ _))) r.first
  have hactz : actN M w (2^(q + d)) = z :=
    (cell hqdz.le).mpr (by rw [xz]; exact s.2.2.2)
  have hend : (initial H).act f (2^(q + d)) = z :=
    (finite_image H hqdM.le (Nat.lt_succ_self z)).mp hactz
  refine ⟨hc, h0, hfirst, hend, ?_⟩
  intro j hj
  have hlt : 2^(q + d + j) < M := ((h.toFrame.below hj).trans_le hl).trans (Nat.lt_succ_self _)
  have hle : 2^(q + j) ≤ 2^(q + d + j) := pow_le (by omega)
  rw [← xz, h.image_iff H hj hlt a1, finite_image H (hle.trans hlt.le) hlt]

end Helpers

section BarrierAndJump

variable {H : Leveled} {q d n i z x : ℕ} {f : (initial H).A}

/-- Below `2^(q + 4*d)`, no action matching the raised frame can reach `2^(q + 2*d)`
at `2^(q + d) - 1`. -/
theorem act_pred_lt_cut_below_four (r : Frame q d) (hq : 4 * d ≤ q)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hz : (initial H).act f (2^(q + d)) < 2^(q + 4 * d)) :
    (initial H).act f (2^(q + d) - 1) < 2^(q + (d + d)) := by
  by_contra! hw
  have hl : 0 < (initial H).act f (2^q) := (Nat.two_pow_pos _).trans_eq h1.symm
  have hu : (initial H).act f (2^q) < 2^(q + (d + d)) :=
    h1.trans_lt (pow_lt (by have := r.room; omega))
  have hpc : PosCross (2^(q + (d + d))) ((initial H).act f (2^(q + d))) :=
    transported_cross r.source hl hu hw
  obtain ⟨k, hk⟩ := r.gap
  have hdvd : 2^((k + 1) + 1) ∣ q := by
    have h4 := frame_four_dvd r hq
    rwa [show 2^((k + 1) + 1) = 4 * d by rw [pow_succ, pow_succ, ← hk]; omega]
  have hpow : 2^(q + 2^(k + 1)) = 2^(q + (d + d)) := by
    congr 1; rw [pow_succ, ← hk]; omega
  rw [← hpow] at hpc
  have hmin := (PosCross.power_min hdvd).mp hpc
  have h4eq : 2^(q + 2^((k + 1) + 1)) = 2^(q + 4 * d) := by
    congr 1; rw [pow_succ, pow_succ, ← hk]; omega
  rw [h4eq] at hmin
  exact hz.not_ge hmin

/-- Slice-level version: below `2^(q + 4*d)`, every `Slice` keeps `actN` at
`2^(q + d) - 1` strictly below `2^(q + 2*d)`. -/
theorem slice_pred_lt_cut_below_four (h : Range q d n) (H : Leveled) (hq : 4 * d ≤ q)
    (hl : 2^(q + (d + d)) ≤ z) (hu : z < 2^(q + 4 * d)) (s : Slice q d z x) :
    actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) < 2^(q + (d + d)) := by
  obtain ⟨_, _, h1, hend, _⟩ := slice_to_action h H hl s
  have hlt := act_pred_lt_cut_below_four (H := H) h.toFrame hq h1 (hend.trans_lt hu)
  have hqd : 2^(q + d) - 1 ≤ z + 1 := by
    have := pow_lt (show q + d < q + (d + d) by have := h.room; omega)
    omega
  have hact_eq : actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) =
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d) - 1) :=
    (finite_image H hqd ((hlt.trans_le hl).trans (Nat.lt_succ_self _))).mpr rfl
  rwa [hact_eq]

/-- For any non-tight action matching the raised frame, either it already crosses
`2^(q + 2*d)` at `2^(q + d - 1)`, or its endpoint is strictly above `2^(q + 4*d)`. -/
theorem bad_gap_jump_or_over_four (r : Frame q d)
    (h0 : (initial H).act f 0 = 0)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hbad : ¬ Tight H q d f) :
    2^(q + (d + d)) ≤ (initial H).act f (2^(q + d - 1)) ∨
    2^(q + 4 * d) < (initial H).act f (2^(q + d)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := r.room; omega)
  have hmid_gt : 2^(q + d + m) < (initial H).act f (2^(q + m)) := by
    have hg := growth h0 h1 m
    rcases hg.eq_or_lt with heq | hlt
    · exfalso
      apply hbad
      intro j hj
      exact fill h0 h1 heq.symm (by omega)
    · exact hlt
  have hqm : q + m = q + d - 1 := by omega
  rw [hqm] at hmid_gt
  rcases le_or_gt (2^(q + (d + d))) ((initial H).act f (2^(q + d - 1))) with hge | hlt
  · exact Or.inl hge
  · right
    have htri := carry_triple (jump_pow (q + d - 1)) f
    rw [h0] at htri
    have hsucc : q + d - 1 + 1 = q + d := by have := r.room; omega
    have hlt_pow : 2^(q + d - 1) < 2^(q + d) := pow_lt (by omega)
    have hmono : (initial H).act f (2^(q + d - 1)) < (initial H).act f (2^(q + d)) :=
      (initial H).act_strictMono f hlt_pow
    have hover_half : 2^(q + (d + d)) < 2 * (initial H).act f (2^(q + d - 1)) := by
      have : 2^(q + (d + d)) = 2 * 2^(q + d + m) := by
        rw [← pow_succ']
        congr 1; omega
      omega
    have hstrict := htri.over (by rw [hsucc]; exact hmono) (frame_returns_double r) hlt hover_half
    rw [hsucc] at hstrict
    have h4eq : q + (d + d) + (d + d) = q + 4 * d := by omega
    rwa [h4eq] at hstrict

/-- At the critical boundary `z = 2^(q + 4*d)`, every non-tight action jumps the
entire open interval `(2^(q+2*d-1), 2^(q+2*d))` at `2^(q+d-1)` and stays at most
`2^(q + 4*d - 1)`. -/
theorem bad_act_at_four_bounds (r : Frame q d)
    (h0 : (initial H).act f 0 = 0)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hz : (initial H).act f (2^(q + d)) = 2^(q + 4 * d))
    (hbad : ¬ Tight H q d f) :
    2^(q + (d + d)) ≤ (initial H).act f (2^(q + d - 1)) ∧
    (initial H).act f (2^(q + d - 1)) ≤ 2^(q + 4 * d - 1) := by
  constructor
  · rcases bad_gap_jump_or_over_four r h0 h1 hbad with hge | hgt
    · exact hge
    · omega
  · have htri := carry_triple (jump_pow (q + d - 1)) f
    rw [h0] at htri
    have hsucc : q + d - 1 + 1 = q + d := by have := r.room; omega
    rw [hsucc, hz] at htri
    have hpos : 0 < (initial H).act f (2^(q + d - 1)) := by
      have := (Nat.two_pow_pos (q + d)).trans_eq h1.symm
      exact this.trans_le ((initial H).act_strictMono f |>.monotone (pow_le (by have := r.room; omega)))
    have hgap := RealizeTapeGaps.triple hpos htri
    have h2 : 2 * 2^(q + 4 * d - 1) = 2^(q + 4 * d) := by
      rw [← pow_succ']
      congr 1; have := r.room; omega
    omega

end BarrierAndJump

section ExactCutHit

variable {H : Leveled} {q d n i z x y c : ℕ} {f : (initial H).A}

/-- Witness-preserving version of `cross_from`: locates the exact step `a < b < x`
in a return chain where `act f` crosses `y`. -/
theorem returns_hit_cross (h : Returns x c)
    (hu : (initial H).act f c < y)
    (hw : y ≤ (initial H).act f (x - 1)) :
    ∃ a b, c ≤ a ∧ a < b ∧ b < x ∧
      (initial H).act f a < y ∧ y ≤ (initial H).act f b ∧
      Triple ((initial H).act f a) ((initial H).act f b) ((initial H).act f x) := by
  induction h with
  | last =>
    rw [Nat.add_sub_cancel] at hw
    exact (hu.not_ge hw).elim
  | @step c b x g t r ih =>
    rcases lt_or_ge ((initial H).act f b) y with hlt | hge
    · obtain ⟨a', b', hca, hab, hbx, ha', hb', htri⟩ := ih hlt hw
      exact ⟨a', b', g.le.trans hca, hab, hbx, ha', hb', htri⟩
    · exact ⟨c, b, le_rfl, g, r.lt, hu, hge, carry_triple t f⟩

/-- Any action matching the raised frame that reaches `2^(q + 2*d)` by `2^(q + d - 1)`
and finishes strictly below `2^(q + 8*d)` must hit `2^(q + 2*d)` **exactly** at some
input `b` with `2^q < b ≤ 2^(q + d - 1)`. -/
theorem bad_hits_cut_exact (r : Frame q d) (hq : 4 * d ≤ q)
    (h1 : (initial H).act f (2^q) = 2^(q + d))
    (hcross : 2^(q + (d + d)) ≤ (initial H).act f (2^(q + d - 1)))
    (hroof : (initial H).act f (2^(q + d)) < 2^(q + 8 * d)) :
    ∃ b, 2^q < b ∧ b ≤ 2^(q + d - 1) ∧ (initial H).act f b = 2^(q + (d + d)) := by
  have hu : (initial H).act f (2^q) < 2^(q + (d + d)) :=
    h1.trans_lt (pow_lt (by have := r.room; omega))
  have hle_pred : 2^(q + d - 1) ≤ 2^(q + d) - 1 :=
    Nat.le_sub_one_of_lt (pow_lt (by have := r.room; omega))
  have hw : 2^(q + (d + d)) ≤ (initial H).act f (2^(q + d) - 1) :=
    hcross.trans (((initial H).act_strictMono f).monotone hle_pred)
  obtain ⟨a, b, hca, hab, hbx, ha_lt, hb_ge, htri⟩ := returns_hit_cross r.source hu hw
  have ha_ge : 2^(q + d) ≤ (initial H).act f a :=
    h1.symm.trans_le (((initial H).act_strictMono f).monotone hca)
  have hb_lt_z : (initial H).act f b < (initial H).act f (2^(q + d)) :=
    (initial H).act_strictMono f hbx
  -- Round `act f a` down to `2^(q + d)` and then to `2^q` via `back_interval` and `back_exp`
  have hfa_pos : 0 < (initial H).act f a := (Nat.two_pow_pos _).trans_le ha_ge
  let m := ((initial H).act f a).log2
  have hm_le : 2^m ≤ (initial H).act f a := Nat.log2_self_le hfa_pos.ne'
  have hm_lt : (initial H).act f a < 2^(m + 1) := Nat.lt_log2_self
  have hm_hi : m + 1 ≤ q + (d + d) := exp_lt (hm_le.trans_lt ha_lt)
  have hm_lo : q + d ≤ m := Nat.le_of_lt_succ (exp_lt (ha_ge.trans_lt hm_lt))
  have hp2 : 2^(m + 1) ≤ (initial H).act f b := (pow_le hm_hi).trans hb_ge
  rw [pow_succ, Nat.mul_two] at hp2 hm_lt
  have htri_pow : Triple (2^m) ((initial H).act f b) ((initial H).act f (2^(q + d))) :=
    htri.back_interval (dvd_refl _) hm_le hm_lt hp2 hb_lt_z
  obtain ⟨k, hk⟩ := r.gap
  have hd_dvd_qd : d ∣ q + d := dvd_add r.divides (dvd_refl d)
  have htri_qd : Triple (2^(q + d)) ((initial H).act f b) ((initial H).act f (2^(q + d))) := by
    have : 2^k ∣ q + d := by rwa [← hk]
    exact htri_pow.back_exp this hm_lo (by omega)
      (by rwa [← hk, Nat.add_assoc]) hb_lt_z
  have h2k1 : 2^(k + 1) = d + d := by rw [pow_succ, ← hk, Nat.mul_two]
  have hdvd4 : 2^((k + 1) + 1) ∣ q := by
    have h4 := frame_four_dvd r hq
    rwa [show 2^((k + 1) + 1) = 4 * d by rw [pow_succ, h2k1]; omega]
  have htri_q : Triple (2^q) ((initial H).act f b) ((initial H).act f (2^(q + d))) := by
    have h2k1_dvd : 2^(k + 1) ∣ q := (pow_dvd_pow 2 (Nat.le_succ (k + 1))).trans hdvd4
    exact htri_qd.back_exp h2k1_dvd (Nat.le_add_right q d)
      (by rw [h2k1]; have := r.room; omega) (by rw [h2k1]; exact hb_ge) hb_lt_z
  have hb_eq : (initial H).act f b = 2^(q + (d + d)) := by
    rcases hb_ge.eq_or_lt with heq | hgt
    · exact heq.symm
    · exfalso
      have hgt' : 2^(q + 2^(k + 1)) < (initial H).act f b := by rwa [h2k1]
      have hsp := (htri_q.sharp_price hb_lt_z hdvd4 (Nat.zero_lt_succ k) hgt').1
      have h8eq : q + 2^((k + 1) + 2) = q + 8 * d := by
        rw [pow_succ, pow_succ, h2k1]; omega
      rw [h8eq] at hsp
      exact hroof.not_ge hsp
  have hb_le : b ≤ 2^(q + d - 1) := by
    by_contra! hgt
    have := (initial H).act_strictMono f hgt
    omega
  exact ⟨b, hca.trans_lt hab, hb_le, hb_eq⟩

/-- At `z = 2^(q + 4*d)`, every bad `Slice` hits `2^(q + 2*d)` exactly at some
input `b` in `(2^(q + 1), 2^(q + d - 1)]`. -/
theorem bad_slice_hits_cut_at_four (h : Range q d (4 * d)) (H : Leveled)
    (s : Slice q d (2^(q + 4 * d)) x) (hi : i < d) (hbad : ¬ Base q d i x) :
    ∃ b, 2^(q + 1) < b ∧ b ≤ 2^(q + d - 1) ∧
      actN (2^(q + 4 * d) + 1) (shiftWord (x - 1)) b = 2^(q + (d + d)) := by
  have h4le : 4 * d ≤ q := by have := h.top; omega
  have h2le4 : 2^(q + (d + d)) ≤ 2^(q + 4 * d) := pow_le (by omega)
  obtain ⟨_, h0, h1, hend, hbase⟩ := slice_to_action h H h2le4 s
  have hntight : ¬ Tight H q d (term (initial H) (root H) (shiftWord (x - 1))) := by
    intro ht
    exact hbad ((hbase i hi).mpr (ht i hi))
  have hcross := (bad_act_at_four_bounds h.toFrame h0 h1 hend hntight).1
  have hroof : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + d)) <
      2^(q + 8 * d) := hend.trans_lt (pow_lt (by have := h.room; omega))
  obtain ⟨b, _, hble, hbeq⟩ := bad_hits_cut_exact h.toFrame h4le h1 hcross hroof
  have hact1 : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2^(q + 1)) =
      2^(q + d + 1) := (hbase 1 h.room).mp s.2.2.1
  have hb_gt1 : 2^(q + 1) < b := by
    by_contra! hle1
    have hmono := ((initial H).act_strictMono (term (initial H) (root H) (shiftWord (x - 1)))).monotone hle1
    rw [hact1, hbeq] at hmono
    exact (h.inside).not_ge hmono
  have hbleM : b ≤ 2^(q + 4 * d) + 1 :=
    hble.trans ((pow_le (by have := h.room; omega)).trans (Nat.le_succ _))
  have hRltM : 2^(q + (d + d)) < 2^(q + 4 * d) + 1 :=
    (pow_lt (by have := h.room; omega)).trans (Nat.lt_succ_self _)
  exact ⟨b, hb_gt1, hble, (finite_image H hbleM hRltM).mpr hbeq⟩

/-- Every bad `Slice` at `z = 2^(q + 4*d)` has a zero bit at coordinate `2^(q + 2*d)`:
reducing `x` modulo `2^(2^(q + 2*d) + 1)` equals reducing `x` modulo `2^(2^(q + 2*d))`. -/
theorem bad_slice_zero_bit_at_four (h : Range q d (4 * d)) (H : Leveled)
    (s : Slice q d (2^(q + 4 * d)) x) (hi : i < d) (hbad : ¬ Base q d i x) :
    PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
      PositiveResidue (2^(2^(q + (d + d)))) x := by
  obtain ⟨b, _, _, hhit⟩ := bad_slice_hits_cut_at_four h H s hi hbad
  let z := 2^(q + 4 * d)
  let R := 2^(q + (d + d))
  let w := shiftWord (x - 1)
  have h2le4 : R ≤ z := pow_le (by omega)
  obtain ⟨hc, _, _, _, _⟩ := slice_to_action h H h2le4 s
  have hRz : R < z := pow_lt (by have := h.room; omega)
  have hR1 : R + 1 ≤ z + 1 := Nat.succ_le_succ hRz.le
  have hqM : 2^q < z + 1 := (pow_lt (by have := h.room; omega)).trans (Nat.lt_succ_self _)
  have hsig : sigN (z + 1) w = 2^q := (finite_critical H (w := w) hqM).mpr hc
  have hsig_lt : sigN (z + 1) w < R := by
    rw [hsig]; exact pow_lt (by have := h.room; omega)
  have hunch : evalL (R + 1) w = evalL R w :=
    RealizeTapePointwise.unchanged hsig_lt hhit (hRz.trans (Nat.lt_succ_self _))
  have hx : evalL (z + 1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have h1 : evalL (R + 1) w = PositiveResidue (2^(R + 1)) x := by
    rw [← hx, AppMovingObserver.evalL_residue (hRz.trans (Nat.lt_succ_self _))]
  have h2 : evalL R w = PositiveResidue (2^R) x := by
    have hRpos : 0 < R := Nat.two_pow_pos _
    have hRpred : R - 1 + 1 = R := by omega
    rw [← hx, ← hRpred, AppMovingObserver.evalL_residue (by omega : R - 1 < z + 1)]
  rw [← h1, ← h2, hunch]

end ExactCutHit

section LowerHalfAtFour

variable {H : Leveled} {q d n i z x : ℕ}

/-- Every bad `Slice` at the critical boundary `z = 2^(q + 4*d)` is automatically
a lower-half row (`Low q d (2^(q + 4*d)) x`). No upper-half bad `Slice` exists
at `2^(q + 4*d)`. -/
theorem bad_slice_is_low_at_four (h : Range q d (4 * d)) (H : Leveled)
    (s : Slice q d (2^(q + 4 * d)) x) (hi : i < d) (hbad : ¬ Base q d i x) :
    Low q d (2^(q + 4 * d)) x := by
  have h2lt4 : 2^(q + (d + d)) < 2^(q + 4 * d) := pow_lt (by have := h.room; omega)
  obtain ⟨t, hlt, hle, y, sy, hor, hmove⟩ := s.retract h.inside h2lt4.le
  rcases hle.eq_or_lt with rfl | hlt_top
  · rcases hor with heq | hlow
    · exact (h2lt4.ne heq.symm).elim
    · rw [move_self] at hmove
      subst hmove
      exact ⟨sy, hlow⟩
  · exfalso
    have hbi : 2^(q + d + i) < t := (h.toFrame.below hi).trans_le hlt
    have hbad_y : ¬ Base q d i y := by
      rw [hmove, base_move hlt_top hbi sy.1] at hbad
      exact hbad
    obtain ⟨_, h0, h1, hend, hbase⟩ := slice_to_action h H hlt sy
    have htight := tight_below_four h.toFrame h0 h1 (hend.trans_lt hlt_top)
    exact hbad_y ((hbase i hi).mpr (htight i hi))

/-- Upgrading `Range.split` at `n = 4*d`: any triple
`Triple (2^(q+d+i)) (2^(q+2*d)) (2^(q+4*d))` produces a **lower-half** (`Low`)
bad witness with `BreakAt q d i y` and exact cut image `2^(q+2*d)` at `2^(q+i)`. -/
theorem split_low_at_four (h : Range q d (4 * d)) (H : Leveled)
    (ha : 2 ≤ i) (hb : i < d)
    (he : Triple (2^(q + d + i)) (2^(q + (d + d))) (2^(q + 4 * d))) :
    ∃ y, Low q d (2^(q + 4 * d)) y ∧
      y + 2^(2^(q + (d + d))) < 2^(2^(q + 4 * d)) ∧
      BreakAt q d i y ∧
      actN (2^(q + 4 * d) + 1) (shiftWord (y - 1)) (2^(q + i)) = 2^(q + (d + d)) := by
  have hlt : 2^(q + (d + d)) < 2^(q + 4 * d) := pow_lt (by have := h.room; omega)
  obtain ⟨y, sy, hgap, hbrk, hact⟩ := h.split H le_rfl hlt ha hb he
  exact ⟨y, bad_slice_is_low_at_four h H sy hb hbrk.2, hgap, hbrk, hact⟩

/-- Sharpened equivalence for `Window q d (4*d) i`: bad competitors only exist
at the top height `2^(q + 4*d)`, and every such bad competitor automatically has
a zero bit at `2^(q + 2*d)` and hits `2^(q + 2*d)` exactly at some
`b ∈ (2^(q + 1), 2^(q + d - 1)]`. -/
theorem window_four_iff_zero_bit_low (h : Range q d (4 * d)) (H : Leveled) (hi : i < d) :
    Window q d (4 * d) i ↔
      ∀ x, Low q d (2^(q + 4 * d)) x → ¬ Base q d i x →
        PositiveResidue (2^(2^(q + (d + d)) + 1)) x =
          PositiveResidue (2^(2^(q + (d + d)))) x →
        (∃ b, 2^(q + 1) < b ∧ b ≤ 2^(q + d - 1) ∧
          actN (2^(q + 4 * d) + 1) (shiftWord (x - 1)) b = 2^(q + (d + d))) →
        ∃ y < x, Low q d (2^(q + 4 * d)) y ∧ Base q d i y := by
  constructor
  · intro hw x hx hbad _ _
    have hlt : 2^(q + 4 * d - 1) < 2^(q + 4 * d) := pow_lt (by have := h.room; omega)
    obtain ⟨t, y, hzt, htq, hy, hby, hbeats⟩ := hw (2^(q + 4 * d)) x hlt le_rfl hx hbad
    have hteq : t = 2^(q + 4 * d) := le_antisymm htq hzt
    subst hteq
    rcases hbeats with hgt | ⟨_, hylt⟩
    · exact (lt_irrefl _ hgt).elim
    · exact ⟨y, hylt, hy, hby⟩
  · intro hcond z x hzlo hzhi hx hbad
    rcases hzhi.eq_or_lt with rfl | hzlt
    · have hzb := bad_slice_zero_bit_at_four h H hx.1 hi hbad
      have hhit := bad_slice_hits_cut_at_four h H hx.1 hi hbad
      obtain ⟨y, hylt, hy, hby⟩ := hcond x hx hbad hzb hhit
      exact ⟨2^(q + 4 * d), y, le_rfl, le_rfl, hy, hby, Or.inr ⟨rfl, hylt⟩⟩
    · exfalso
      have h2le : 2^(q + (d + d)) ≤ z :=
        (pow_le (by have := h.room; omega)).trans hzlo.le
      obtain ⟨_, h0, h1, hend, hbase⟩ := slice_to_action h H h2le hx.1
      have htight := tight_below_four h.toFrame h0 h1 (hend.trans_lt hzlt)
      exact hbad ((hbase i hi).mpr (htight i hi))

end LowerHalfAtFour

end LogicUnity.CrossRepo.GeminiWitnessForwardRaised

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.slice_to_action
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.act_pred_lt_cut_below_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.slice_pred_lt_cut_below_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_gap_jump_or_over_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_act_at_four_bounds
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.returns_hit_cross
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_hits_cut_exact
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_hits_cut_at_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_zero_bit_at_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_is_low_at_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.split_low_at_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardRaised.window_four_iff_zero_bit_low
