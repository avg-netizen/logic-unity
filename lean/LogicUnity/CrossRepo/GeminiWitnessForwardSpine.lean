import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow

/-!
# Raised Dyadic Spine Pinning, 8d Threshold Dichotomy, and Window Peak Reduction

This module establishes three structural results on the `Raised` family for
WITNESSES (`F`), extending `RealizeCompletionRaisedNecessary.lean` and
`RealizeCompletionRaisedWindow.lean`:

1. **Exact `8*d` threshold dichotomy** (`cross_at_cut_le`, `fork_at_eight`,
   `no_fork_at_eight`): extends `Cross.at_cut` and `Range.no_fork` from `n < 8*d`
   to the exact boundary `n = 8*d`, showing that any non-tight `Holds H q d (8*d) f`
   forces `Fork q d (8*d) ∨ Triple (2^(q+d)) (2^(q+4*d)) (2^(q+8*d))`.
2. **Midpoint ceiling and exact dyadic spine pinning below `8*d`**
   (`act_midpoint_le_below_eight`, `act_midpoint_at_eight_dichotomy`,
   `act_dyadic_step`, `act_dyadic_spine_lower`, `act_dyadic_spine_exact`,
   `slice_dyadic_spine_exact`, `slice_dyadic_spine_zero_bit`):
   every `Raised` action with `act f (2^(q+d)) < 2^(q+8*d)` satisfies
   `act f (2^(q + d / 2)) ≤ 2^(q + 2 * d)`; any break at `i ≤ 2^s ≤ d / 4`
   (`d = 2^k ≥ 8`) pins `act f (2^(q + 2^m)) = 2^(q + d + 2^(m+1))` for all
   `s ≤ m ≤ k - 1`, forcing a corresponding zero-bit residue bound on the
   Laver-table numeral `x`.
3. **Purely combinatorial `Window` peak-height reduction**
   (`beats_irrefl`, `beats_trans`, `beats_trichotomy`, `window_of_top_good`,
   `window_iff_peak_good`, `window_of_no_good_in_window`):
   reduces `Window q d n i` to a single-height same-table comparison whenever
   a good `Low` exists at `2^(q+n)`, and to a two-part peak criterion in general.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardSpine

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos Triple triple_iff pow_lt pow_le
  Returns PosCross returns_pow exp_lt exp_le Scale geometric_iff)
open Proofs.III25 AppDyadicCritical AppFiniteSourceSupply
open RealizeLaverLimit (numeral_at lower_half_run)
open AppFiniteCriticalAction RealizeFiniteOrbits
open AppMovingObserver (evalL_residue)
open RealizeCompletion
open RealizeCompletion.Raised

section EightThreshold

variable {a d p j y q n : ℕ} {H : Leveled} {f : (initial H).A}

/-- Generalization of `Cross.at_cut` to the equality boundary `y ≤ 2^(p + 2^(j+2))`. -/
theorem cross_at_cut_le (v : Cross (2 ^ a) (2 ^ (a + d)) y) (g : ∃ k : ℕ, d = 2 ^ k)
    (s : d ∣ a) (l : p ≤ a) (u : a < p + 2 ^ j)
    (t : p + 2 ^ j = a + d) (r : 2 ^ (j + 1) ∣ p) (o : 0 < j)
    (b : y ≤ 2 ^ (p + 2 ^ (j + 2))) :
    Triple (2 ^ a) (2 ^ (a + d)) y ∨
      (y = 2 ^ (p + 2 ^ (j + 2)) ∧ Triple (2 ^ a) (2 ^ (p + 2 ^ (j + 1))) y) := by
  obtain ⟨x, h, e, m⟩ := v.round g s
  rcases h.eq_or_lt with rfl | h
  · exact Or.inl m
  rw [← t] at h
  have w := m.back_exp ((pow_dvd_pow 2 (Nat.le_succ j)).trans r) l u h.le e
  have sp := w.sharp_price e r o h
  have hy : y = 2 ^ (p + 2 ^ (j + 2)) := le_antisymm b sp.1
  have hx : x = 2 ^ (p + 2 ^ (j + 1)) := sp.2 hy
  exact Or.inr ⟨hy, hx ▸ m⟩

/-- Any `Frame q d` with `4 * d ≤ q` has `4 * d ∣ q`. -/
theorem frame_four_mul_dvd (r : Frame q d) (hw : 4 * d ≤ q) : 4 * d ∣ q := by
  obtain ⟨j, hj⟩ := r.base
  obtain ⟨k, hk⟩ := r.gap
  have h4 : 2 ^ (k + 2) = 4 * d := by rw [pow_succ, pow_succ, ← hk]; omega
  rw [← h4, hj]
  exact pow_dvd_pow 2 (exp_le (by rw [h4, ← hj]; exact hw))

/-- Exact two-triple dichotomy at the boundary `n = 8 * d`. -/
theorem fork_at_eight (h : Range q d (8 * d)) (w : Holds H q d (8 * d) f)
    (v : ¬ Tight H q d f) :
    Fork q d (8 * d) ∨ Triple (2 ^ (q + d)) (2 ^ (q + 4 * d)) (2 ^ (q + 8 * d)) := by
  have g := w.cross h.toFrame v
  have t : d ∣ q + d := dvd_add h.divides (dvd_refl _)
  obtain ⟨k, e⟩ := h.gap
  have z : 2 ^ (k + 1) = d + d := by rw [pow_succ, ← e, Nat.mul_two]
  have b : 2 ^ (k + 1 + 1) ∣ q := by
    have h4 := frame_four_mul_dvd h.toFrame (by have := h.top; omega)
    rwa [show 4 * d = 2 ^ (k + 1 + 1) by rw [pow_succ, z]; omega] at h4
  rw [← Nat.add_assoc] at g
  have res := cross_at_cut_le (p := q) (j := k + 1) g h.gap t (Nat.le_add_right ..)
    (by rw [z]; have := h.room; omega) (by rw [z]; omega) b (Nat.zero_lt_succ k)
    (by rw [pow_succ _ (k + 1 + 1), pow_succ _ (k + 1), z]; exact le_of_eq (by congr 1; omega))
  rcases res with h1 | ⟨_, h2⟩
  · left
    unfold Fork
    rwa [← Nat.add_assoc]
  · right
    have h4eq : q + 2 ^ (k + 1 + 1) = q + 4 * d := by rw [pow_succ, z]; omega
    rwa [h4eq] at h2

/-- Extension of `Range.no_fork` to the exact boundary `n = 8 * d`. -/
theorem no_fork_at_eight (h : Range q d (8 * d)) (H : Leveled)
    (t1 : ¬ Fork q d (8 * d))
    (t2 : ¬ Triple (2 ^ (q + d)) (2 ^ (q + 4 * d)) (2 ^ (q + 8 * d))) :
    Every H q d (8 * d) := by
  have g : Tight H q d (winner H q d (8 * d)) := by
    by_contra v
    rcases fork_at_eight h (h.winner_ok H) v with f1 | f2
    · exact t1 f1
    · exact t2 f2
  intro L p z
  exact (h.all_hits H p z).mpr fun i m => g i (p.2 i m).2

end EightThreshold

section DyadicSpine

variable {q d n z x i k s m : ℕ} {H : Leveled} {f : (initial H).A}

/-- Any `Raised` action with `4 * d ≤ q` and `act f (2^(q+d)) ≤ 2^(q+8*d)` has its midpoint
`act f (2^(q + d / 2))` either at most `2^(q + 2 * d)` or pinned to `2^(q + 4 * d)`
(with `act f (2^(q+d)) = 2^(q+8*d)`). -/
theorem act_midpoint_at_eight_dichotomy (r : Frame q d) (hw4 : 4 * d ≤ q)
    (hq : (initial H).act f (2 ^ q) = 2 ^ (q + d))
    (hd : (initial H).act f (2 ^ (q + d)) ≤ 2 ^ (q + 8 * d)) :
    (initial H).act f (2 ^ (q + d / 2)) ≤ 2 ^ (q + 2 * d) ∨
      ((initial H).act f (2 ^ (q + d)) = 2 ^ (q + 8 * d) ∧
        (initial H).act f (2 ^ (q + d / 2)) = 2 ^ (q + 4 * d)) := by
  rcases le_or_gt ((initial H).act f (2 ^ (q + d / 2))) (2 ^ (q + 2 * d)) with hle | hgt
  · exact Or.inl hle
  right
  obtain ⟨k, hk⟩ := r.gap
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · have := r.room; omega
    · exact hp
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hd_half : d / 2 = 2 ^ k' := by rw [hk, pow_succ]; omega
  have hdiv_q : 2 ^ (k' + 1) ∣ q := hk ▸ r.divides
  have ht : Triple (2 ^ q) (2 ^ (q + 2 ^ k')) (2 ^ (q + 2 ^ (k' + 1))) := by
    have g := (geometric_iff (c := q) (Nat.two_pow_pos k')).mpr ⟨k', rfl, hdiv_q⟩
    rwa [Nat.mul_comm, ← pow_succ] at g
  have hm := carry_triple ht f
  rw [hq, ← hd_half, ← hk] at hm
  have hlt_in : 2 ^ (q + d / 2) < 2 ^ (q + d) := pow_lt (by have := r.room; omega)
  have he : (initial H).act f (2 ^ (q + d / 2)) < (initial H).act f (2 ^ (q + d)) :=
    (initial H).act_strictMono f hlt_in
  have h2d : 2 ^ (k' + 1 + 1) = 2 * d := by rw [hk, pow_succ]; omega
  have h4d : 2 ^ (k' + 1 + 1 + 1) = 4 * d := by rw [pow_succ, h2d]; omega
  have h8d : 2 ^ (k' + 1 + 1 + 2) = 8 * d := by rw [pow_succ, h4d]; omega
  have h4dvd : 2 ^ (k' + 1 + 1 + 1) ∣ q := by
    have h4 := frame_four_mul_dvd r hw4
    rwa [← h4d] at h4
  have h2dvd : 2 ^ (k' + 1 + 1) ∣ q := (pow_dvd_pow 2 (Nat.le_succ _)).trans h4dvd
  have hgt' : 2 ^ (q + 2 ^ (k' + 1 + 1)) < (initial H).act f (2 ^ (q + d / 2)) := by
    rwa [h2d]
  have hw := hm.back_exp h2dvd (Nat.le_add_right q d)
    (by rw [h2d]; have := r.room; omega) hgt'.le he
  have sp := hw.sharp_price he h4dvd (Nat.zero_lt_succ _) hgt'
  rw [h8d, h4d] at sp
  have hy : (initial H).act f (2 ^ (q + d)) = 2 ^ (q + 8 * d) := le_antisymm hd sp.1
  exact ⟨hy, sp.2 hy⟩

/-- Midpoint ceiling below `8*d`: every `Raised` action with `4 * d ≤ q` and
`act f (2^(q+d)) < 2^(q+8*d)` satisfies `act f (2^(q + d / 2)) ≤ 2^(q + 2 * d)`. -/
theorem act_midpoint_le_below_eight (r : Frame q d) (hw4 : 4 * d ≤ q)
    (hq : (initial H).act f (2 ^ q) = 2 ^ (q + d))
    (hd : (initial H).act f (2 ^ (q + d)) < 2 ^ (q + 8 * d)) :
    (initial H).act f (2 ^ (q + d / 2)) ≤ 2 ^ (q + 2 * d) := by
  rcases act_midpoint_at_eight_dichotomy r hw4 hq hd.le with hle | ⟨heq, _⟩
  · exact hle
  · exact (hd.ne heq).elim

/-- Single dyadic doubling step along the spine `2^(q + 2^m)` (`1 ≤ m < k`, `d = 2^k`). -/
theorem act_dyadic_step (r : Frame q d) (hk : d = 2 ^ k)
    (hm_lo : 1 ≤ m) (hm_hi : m < k)
    (hq : (initial H).act f (2 ^ q) = 2 ^ (q + d))
    (hgt : 2 ^ (q + d + 2 ^ m) < (initial H).act f (2 ^ (q + 2 ^ m))) :
    2 ^ (q + d + 2 ^ (m + 2)) ≤ (initial H).act f (2 ^ (q + 2 ^ (m + 1))) ∧
      ((initial H).act f (2 ^ (q + 2 ^ (m + 1))) = 2 ^ (q + d + 2 ^ (m + 2)) →
        (initial H).act f (2 ^ (q + 2 ^ m)) = 2 ^ (q + d + 2 ^ (m + 1))) := by
  have hdiv_d : 2 ^ (m + 1) ∣ d := hk ▸ pow_dvd_pow 2 hm_hi
  have hdiv_q : 2 ^ (m + 1) ∣ q := hdiv_d.trans r.divides
  have hdiv_qd : 2 ^ (m + 1) ∣ q + d := dvd_add hdiv_q hdiv_d
  have ht : Triple (2 ^ q) (2 ^ (q + 2 ^ m)) (2 ^ (q + 2 ^ (m + 1))) := by
    have g := (geometric_iff (c := q) (Nat.two_pow_pos m)).mpr ⟨m, rfl, hdiv_q⟩
    rwa [Nat.mul_comm, ← pow_succ] at g
  have hm := carry_triple ht f
  rw [hq] at hm
  have he : (initial H).act f (2 ^ (q + 2 ^ m)) < (initial H).act f (2 ^ (q + 2 ^ (m + 1))) :=
    (initial H).act_strictMono f (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self m)) q))
  exact hm.sharp_price he hdiv_qd hm_lo hgt

/-- Upward dyadic spine lower bound: a strict break at `2^s` (`1 ≤ s < k`) forces
`2^(q + d + 2^(m+1)) ≤ act f (2^(q + 2^m))` for all `s < m ≤ k`. -/
theorem act_dyadic_spine_lower (r : Frame q d) (hk : d = 2 ^ k)
    (hs_lo : 1 ≤ s)
    (hq : (initial H).act f (2 ^ q) = 2 ^ (q + d))
    (hgt : 2 ^ (q + d + 2 ^ s) < (initial H).act f (2 ^ (q + 2 ^ s)))
    (hm_lo : s < m) (hm_hi : m ≤ k) :
    2 ^ (q + d + 2 ^ (m + 1)) ≤ (initial H).act f (2 ^ (q + 2 ^ m)) := by
  induction m, hm_lo using Nat.le_induction with
  | base =>
    exact (act_dyadic_step r hk hs_lo hm_hi hq hgt).1
  | succ j hj ih =>
    have hj_hi : j < k := hm_hi
    have prev := ih hj_hi.le
    have hstep_gt : 2 ^ (q + d + 2 ^ j) < (initial H).act f (2 ^ (q + 2 ^ j)) :=
      (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self j)) (q + d))).trans_le prev
    exact (act_dyadic_step r hk (hs_lo.trans (Nat.le_of_succ_le hj)) hj_hi hq hstep_gt).1

/-- Exact dyadic spine pinning: if `d = 2^k ≥ 8`, `act f (2^(q+2^s)) > 2^(q+d+2^s)`
for some `1 ≤ s` with `s + 1 < k` (i.e., `2^s ≤ d / 4`), and
`act f (2^(q + d / 2)) ≤ 2^(q + 2 * d)`, then `act f (2^(q + 2^m))` is pinned
to `2^(q + d + 2^(m+1))` for every `s ≤ m ≤ k - 1`. -/
theorem act_dyadic_spine_exact (r : Frame q d) (hk : d = 2 ^ k)
    (hs_lo : 1 ≤ s) (hs_hi : s + 1 < k)
    (hq : (initial H).act f (2 ^ q) = 2 ^ (q + d))
    (hgt : 2 ^ (q + d + 2 ^ s) < (initial H).act f (2 ^ (q + 2 ^ s)))
    (hmid : (initial H).act f (2 ^ (q + d / 2)) ≤ 2 ^ (q + 2 * d))
    (hm_lo : s ≤ m) (hm_hi : m ≤ k - 1) :
    (initial H).act f (2 ^ (q + 2 ^ m)) = 2 ^ (q + d + 2 ^ (m + 1)) := by
  have htop : (initial H).act f (2 ^ (q + 2 ^ (k - 1))) = 2 ^ (q + d + 2 ^ (k - 1 + 1)) := by
    have hd_half : d / 2 = 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk, this, pow_succ]
      omega
    have h2d : q + d + 2 ^ (k - 1 + 1) = q + 2 * d := by
      have : k - 1 + 1 = k := by omega
      rw [this, ← hk]; omega
    have hlo := act_dyadic_spine_lower r hk hs_lo hq hgt (by omega : s < k - 1) (by omega)
    rw [← hd_half, h2d] at hlo ⊢
    exact le_antisymm hmid hlo
  suffices ∀ t, m + t = k - 1 →
      (initial H).act f (2 ^ (q + 2 ^ m)) = 2 ^ (q + d + 2 ^ (m + 1)) from
    this (k - 1 - m) (by omega)
  intro t
  induction t generalizing m with
  | zero =>
    intro heq
    have hm_eq : m = k - 1 := by omega
    subst hm_eq
    exact htop
  | succ t ih =>
    intro heq
    have hm_next : (m + 1) + t = k - 1 := by omega
    have hnext := ih (by omega) (by omega) hm_next
    have hm_gt : 2 ^ (q + d + 2 ^ m) < (initial H).act f (2 ^ (q + 2 ^ m)) := by
      rcases hm_lo.eq_or_lt with rfl | hlt
      · exact hgt
      · exact (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self m)) (q + d))).trans_le
          (act_dyadic_spine_lower r hk hs_lo hq hgt hlt (by omega))
    exact (act_dyadic_step r hk (hs_lo.trans hm_lo) (by omega) hq hm_gt).2 hnext

/-- Bridge from an arbitrary-height `Slice q d z x` (`z ≥ 2^(q+(d+d))`) to the
corresponding algebra action `f = term (initial H) (root H) (shiftWord (x - 1))`. -/
private theorem slice_act_bridge (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (sl : Slice q d z x) :
    let w := shiftWord (x - 1)
    let f := term (initial H) (root H) w
    (initial H).crit f = 2 ^ q ∧
    (initial H).act f 0 = 0 ∧
    (initial H).act f (2 ^ q) = 2 ^ (q + d) ∧
    (initial H).act f (2 ^ (q + d)) = z ∧
    ∀ j < d, Base q d j x ↔ (initial H).act f (2 ^ (q + j)) = 2 ^ (q + d + j) := by
  let w := shiftWord (x - 1)
  let f := term (initial H) (root H) w
  have room := h.room
  have start : 2 ^ (q + d + 1) < z := h.inside.trans_le l
  have own : 2 ^ (q + d) < 2 ^ (q + d + 1) := pow_lt (Nat.lt_succ_self _)
  have lo : 2 ^ (q + d) < z := own.trans start
  have xz : evalL (z + 1) w = x := numeral_at sl.1 (sl.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp
    (by rw [xz]; exact sl.2.2.1)
  have roofN : actN (z + 1) w (2 ^ (q + d)) = z := (cell lo.le).mpr (by rw [xz]; exact sl.2.2.2)
  have r := h.floor.winner_ok H
  have j1 := r.twice h.toFrame (by omega) 1 room
  have e1 := r.residue h.toFrame j1
  have same1 : evalL (2 ^ (q + d + 1) + 1) w = evalL (2 ^ (q + d + 1) + 1) (selected q d (d + d)) :=
    Nat.add_right_cancel (u.trans e1.symm)
  have p0 : 2 ^ q < 2 ^ (q + d + 1) + 1 := Nat.lt_succ_of_le (pow_le (by omega))
  have hcrit : (initial H).crit f = 2 ^ q :=
    (finite_critical H (w := w) p0).mp
      ((RoadWitnessRigid.same_residue same1).1.trans
        ((finite_critical H p0 (w := selected q d (d + d))).mpr r.1.choose_spec))
  have hzero : (initial H).act f 0 = 0 :=
    (initial H).crit_fix f 0 ((Nat.two_pow_pos _).trans_eq hcrit.symm)
  have hfirst : (initial H).act f (2 ^ q) = 2 ^ (q + d) :=
    same_image H same1 p0.le (Nat.lt_succ_of_le (pow_le (Nat.le_succ _))) r.first
  have hroof : (initial H).act f (2 ^ (q + d)) = z :=
    (finite_image H (lo.le.trans (Nat.le_succ _)) (Nat.lt_succ_self z)).mp roofN
  refine ⟨hcrit, hzero, hfirst, hroof, ?_⟩
  intro j hj
  have tj : 2 ^ (q + d + j) < z + 1 := ((h.toFrame.below hj).trans_le l).trans (Nat.lt_succ_self _)
  have bj : 2 ^ (q + j) ≤ 2 ^ (q + d + j) := pow_le (by omega)
  have himg := h.image_iff H hj tj u
  rw [xz] at himg
  rw [himg, finite_image H (bj.trans tj.le) tj]

/-- Exact dyadic spine pinning for any bad `Slice q d z x` below `2^(q + 8*d)`
with `4 * d ≤ q` and an early break `¬ Base q d i x` (`i ≤ 2^s ≤ d / 4`, `d = 2^k ≥ 8`). -/
theorem slice_dyadic_spine_exact (h : Range q d n) (H : Leveled) (hw4 : 4 * d ≤ q)
    (hk : d = 2 ^ k) (hs_lo : 1 ≤ s) (hs_hi : s + 1 < k)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < 2 ^ (q + 8 * d))
    (sl : Slice q d z x) (hi : i ≤ 2 ^ s) (bad : ¬ Base q d i x) :
    ∀ m, s ≤ m → m ≤ k - 1 →
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2 ^ (q + 2 ^ m)) =
        2 ^ (q + d + 2 ^ (m + 1)) := by
  obtain ⟨_, h0, hq, hroof, hiff⟩ := slice_act_bridge h H l sl
  have h2s_lt : 2 ^ s < d := hk ▸ pow_lt (by omega)
  have hnot : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2 ^ (q + 2 ^ s)) ≠
      2 ^ (q + d + 2 ^ s) := by
    intro heq
    apply bad
    exact (hiff i (hi.trans_lt h2s_lt)).mpr (fill h0 hq heq hi)
  have hgt : 2 ^ (q + d + 2 ^ s) <
      (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2 ^ (q + 2 ^ s)) :=
    (growth h0 hq (2 ^ s)).lt_of_ne' hnot
  have hmid := act_midpoint_le_below_eight h.toFrame hw4 hq (hroof.trans_lt u)
  intro m hm_lo hm_hi
  exact act_dyadic_spine_exact h.toFrame hk hs_lo hs_hi hq hgt hmid hm_lo hm_hi

/-- Pure arithmetic zero-bit residue consequence of dyadic spine pinning:
for any bad `Slice q d z x` below `2^(q + 8*d)` with `4 * d ≤ q`, `¬ Base q d i x`, and
`i ≤ 2^s ≤ d / 4`, the Laver-table numeral `x` satisfies
`PositiveResidue (2^(2^(q + d + 2^(m+1)) + 1)) x ≤ 2^(2^(q + d + 2^(m+1)))`
for every `s ≤ m ≤ k - 1`. -/
theorem slice_dyadic_spine_zero_bit (h : Range q d n) (H : Leveled) (hw4 : 4 * d ≤ q)
    (hk : d = 2 ^ k) (hs_lo : 1 ≤ s) (hs_hi : s + 1 < k)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < 2 ^ (q + 8 * d))
    (sl : Slice q d z x) (hi : i ≤ 2 ^ s) (bad : ¬ Base q d i x)
    (hm_lo : s ≤ m) (hm_hi : m ≤ k - 1) :
    PositiveResidue (2 ^ (2 ^ (q + d + 2 ^ (m + 1)) + 1)) x ≤
      2 ^ (2 ^ (q + d + 2 ^ (m + 1))) := by
  let w := shiftWord (x - 1)
  obtain ⟨hcrit, _, _, _, _⟩ := slice_act_bridge h H l sl
  have hpin := slice_dyadic_spine_exact h H hw4 hk hs_lo hs_hi l u sl hi bad m hm_lo hm_hi
  have h2m_le : 2 ^ (m + 1) ≤ d := hk ▸ pow_le (by omega)
  have hy_le_z : 2 ^ (q + d + 2 ^ (m + 1)) ≤ z :=
    (pow_le (show q + d + 2 ^ (m + 1) ≤ q + (d + d) by omega)).trans l
  have hy_lt : 2 ^ (q + d + 2 ^ (m + 1)) < z + 1 := Nat.lt_succ_of_le hy_le_z
  have hfin_le : q + 2 ^ m ≤ q + d + 2 ^ (m + 1) := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((pow_le (Nat.le_succ m)).trans (Nat.le_add_left _ _)) q
  have hfin : actN (z + 1) w (2 ^ (q + 2 ^ m)) = 2 ^ (q + d + 2 ^ (m + 1)) :=
    (finite_image H ((pow_le hfin_le).trans hy_lt.le) hy_lt).mpr hpin
  have hsig : sigN (z + 1) w < 2 ^ (q + d + 2 ^ (m + 1)) := by
    have hq_lt : 2 ^ q < 2 ^ (q + d + 2 ^ (m + 1)) :=
      pow_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by have := h.room; omega))
        (Nat.le_add_right _ _))
    have hcs := (finite_critical H (w := w) (hq_lt.trans hy_lt)).mpr hcrit
    exact hcs.trans_lt hq_lt
  have hunch := RealizeTapePointwise.unchanged hsig hfin hy_lt
  have xz : evalL (z + 1) w = x := numeral_at sl.1 (sl.2.1.le.trans (pow_le (Nat.le_succ _)))
  have hres := evalL_residue (Nat.succ_le_of_lt hy_lt) w
  rw [xz, Nat.succ_eq_add_one] at hres
  rw [hres, hunch]
  exact (evalL_range _ w).2

end DyadicSpine

section WindowPeak

variable {q d n i z t x y z' x' : ℕ}

theorem beats_irrefl : ¬ Beats z x z x := by
  unfold Beats; omega

theorem beats_asymm (h : Beats t y z x) : ¬ Beats z x t y := by
  unfold Beats at *; omega

theorem beats_trans (h1 : Beats t y z x) (h2 : Beats z x z' x') : Beats t y z' x' := by
  unfold Beats at *; omega

theorem beats_trichotomy (t y z x : ℕ) :
    Beats t y z x ∨ (t = z ∧ y = x) ∨ Beats z x t y := by
  unfold Beats; omega

/-- If a good `Low` exists at the top height `2^(q+n)` of the window, then
`Window q d n i` collapses to a single-height same-table comparison at `2^(q+n)`. -/
theorem window_of_top_good
    (htop : ∃ y, Low q d (2 ^ (q + n)) y ∧ Base q d i y) :
    Window q d n i ↔
      ∀ x, Low q d (2 ^ (q + n)) x → ¬ Base q d i x →
        ∃ y < x, Low q d (2 ^ (q + n)) y ∧ Base q d i y := by
  constructor
  · intro w x lo bad
    by_cases hpos : 0 < q + n
    · have hlt : 2 ^ (q + n - 1) < 2 ^ (q + n) := pow_lt (by omega)
      obtain ⟨t, y, ht1, ht2, ly, gy, hb⟩ := w (2 ^ (q + n)) x hlt le_rfl lo bad
      have hteq : t = 2 ^ (q + n) := le_antisymm ht2 ht1
      subst hteq
      rcases hb with hlt' | ⟨_, hyx⟩
      · exact (lt_irrefl _ hlt').elim
      · exact ⟨y, hyx, ly, gy⟩
    · exfalso
      have h0 : q + n = 0 := by omega
      rw [h0, pow_zero] at lo
      have := lo.1.1
      have := lo.2
      omega
  · intro single z x _ hhi lo bad
    rcases hhi.eq_or_lt with rfl | hlt
    · obtain ⟨y, hyx, ly, gy⟩ := single x lo bad
      exact ⟨2 ^ (q + n), y, le_rfl, le_rfl, ly, gy, Or.inr ⟨rfl, hyx⟩⟩
    · obtain ⟨y, ly, gy⟩ := htop
      exact ⟨2 ^ (q + n), y, hlt.le, le_rfl, ly, gy, Or.inl hlt⟩

/-- Peak-good-height characterization of `Window q d n i`: if `t_g` is the highest
level in `(2^(q+n-1), 2^(q+n)]` admitting a good `Low`, then `Window q d n i` holds
iff (1) no `Low` exists at any strictly higher level `t_g < z ≤ 2^(q+n)`, and
(2) every bad `Low` at height `t_g` is beaten by a smaller good `Low` at `t_g`. -/
theorem window_iff_peak_good {tg : ℕ}
    (htg_lo : 2 ^ (q + n - 1) < tg) (htg_hi : tg ≤ 2 ^ (q + n))
    (hgood : ∃ y, Low q d tg y ∧ Base q d i y)
    (hmax : ∀ t y, tg < t → t ≤ 2 ^ (q + n) → Low q d t y → ¬ Base q d i y) :
    Window q d n i ↔
      (∀ z x, tg < z → z ≤ 2 ^ (q + n) → ¬ Low q d z x) ∧
      (∀ x, Low q d tg x → ¬ Base q d i x → ∃ y < x, Low q d tg y ∧ Base q d i y) := by
  constructor
  · intro w
    refine ⟨?_, ?_⟩
    · intro z x hgt hhi lo
      have bad : ¬ Base q d i x := hmax z x hgt hhi lo
      obtain ⟨t, y, hzt, hthi, ly, gy, _⟩ := w z x (htg_lo.trans hgt) hhi lo bad
      exact hmax t y (hgt.trans_le hzt) hthi ly gy
    · intro x lo bad
      obtain ⟨t, y, hzt, hthi, ly, gy, hb⟩ := w tg x htg_lo htg_hi lo bad
      rcases hzt.eq_or_lt with rfl | hlt
      · rcases hb with hlt' | ⟨_, hyx⟩
        · exact (lt_irrefl _ hlt').elim
        · exact ⟨y, hyx, ly, gy⟩
      · exact (hmax t y hlt hthi ly gy).elim
  · rintro ⟨hnone, hsame⟩ z x _ hhi lo bad
    rcases lt_trichotomy z tg with hlt | rfl | hgt
    · obtain ⟨y, ly, gy⟩ := hgood
      exact ⟨tg, y, hlt.le, htg_hi, ly, gy, Or.inl hlt⟩
    · obtain ⟨y, hyx, ly, gy⟩ := hsame x lo bad
      exact ⟨z, y, le_rfl, htg_hi, ly, gy, Or.inr ⟨rfl, hyx⟩⟩
    · exact (hnone z x hgt hhi lo).elim

/-- If no good `Low` exists anywhere in `(2^(q+n-1), 2^(q+n)]`, then `Window q d n i`
holds iff no `Low` exists at all in `(2^(q+n-1), 2^(q+n)]`. -/
theorem window_of_no_good_in_window
    (hnone : ∀ t y, 2 ^ (q + n - 1) < t → t ≤ 2 ^ (q + n) → Low q d t y → ¬ Base q d i y) :
    Window q d n i ↔ ∀ z x, 2 ^ (q + n - 1) < z → z ≤ 2 ^ (q + n) → ¬ Low q d z x := by
  constructor
  · intro w z x hlo hhi lo
    obtain ⟨t, y, hzt, hthi, ly, gy, _⟩ := w z x hlo hhi lo (hnone z x hlo hhi lo)
    exact hnone t y (hlo.trans_le hzt) hthi ly gy
  · intro hall z x hlo hhi lo _
    exact (hall z x hlo hhi lo).elim

end WindowPeak

end LogicUnity.CrossRepo.GeminiWitnessForwardSpine

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.cross_at_cut_le
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.frame_four_mul_dvd
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.fork_at_eight
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.no_fork_at_eight
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_midpoint_at_eight_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_midpoint_le_below_eight
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_step
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_spine_lower
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.act_dyadic_spine_exact
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.slice_dyadic_spine_exact
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.slice_dyadic_spine_zero_bit
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_of_top_good
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_iff_peak_good
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardSpine.window_of_no_good_in_window
