import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow
import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent

/-!
# Structural Laws for the Raised-Contest Window Criterion (WITNESSES F)

This module proves general laws governing `Window q d n i`, `Contest q d p i`,
and `Slice q d z x` / `Low q d z x` at arbitrary integer heights `z` (not only
dyadic endpoints `z = 2^(q+n)`):

1. **Arbitrary-height semantic bridge** (`Slice.to_act`): every `Slice q d z x`
   with `2^(q+(d+d)) ≤ z` induces an algebra element `f = term (initial H) (root H) (shiftWord (x-1))`
   with `crit f = 2^q`, `act f 0 = 0`, `act f (2^q) = 2^(q+d)`, `act f (2^(q+d)) = z`,
   and `Base q d i x ↔ act f (2^(q+i)) = 2^(q+d+i)` for all `i < d`.
2. **Universal height barrier & single-height collapse at `4*d`**
   (`Slice.tight_below_four`, `window_four_iff`): no bad `Slice` exists at any
   integer height `z < 2^(q+4*d)`, so `Window q d (4*d) i` collapses to a
   single-height, same-table comparison `y < x` at `z = 2^(q+4*d)`.
3. **Arbitrary-height crossing and `Triple` necessity below `8*d`**
   (`Slice.cross_of_bad`, `Slice.triple_of_bad`, `window_restricted_below_eight`):
   any bad `Slice q d z x` forces `Cross (2^(q+d)) (2^(q+(d+d))) z`, and when
   `z < 2^(q+8*d)` it forces `Triple (2^(q+d)) (2^(q+(d+d))) z`.
4. **Hierarchy monotonicity & early-slice retraction** (`Base.mono`, `Window.anti`,
   `Contest.anti`, `Slice.retract_early`, `good_low_of_triple`, `bad_low_of_triple`):
   juxtaposes the `Triple r z p` good-row lifter against the `Triple (2^(q+d+i)) z p`
   bad-row lifter inside `Window` / `Contest`.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardContest

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos Triple triple_iff pow_lt pow_le
  Returns PosCross returns_pow exp_lt exp_le Scale)
open Proofs.III25 AppDyadicCritical AppFiniteSourceSupply
open RealizeLaverLimit (numeral_at lower_half_run)
open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeCompletion
open RealizeCompletion.Raised

section Monotonicity

/-- `Base q d i x` is antitone in `i`: stronger congruences imply weaker ones. -/
theorem base_mono {q d i j x : ℕ} (h : j ≤ i) (b : Base q d i x) : Base q d j x := by
  unfold Base PositiveResidue at b ⊢
  let m := 2 ^ (2 ^ (q + d + j) + 1)
  let M := 2 ^ (2 ^ (q + d + i) + 1)
  have hdvd : m ∣ M :=
    pow_dvd_pow 2 (Nat.add_le_add_right (pow_le (Nat.add_le_add_left h (q + d))) 1)
  have hlt : 2 ^ (2 ^ (q + d)) ≤ m :=
    pow_le ((pow_le (Nat.le_add_right (q + d) j)).trans (Nat.le_succ _))
  have hrem : (x - 1) % M < m := by
    have hpos : 0 < 2 ^ (2 ^ q) := Nat.two_pow_pos _
    change (x - 1) % M + 1 + 2 ^ (2 ^ q) = 2 ^ (2 ^ (q + d)) at b
    omega
  have hmod : (x - 1) % m = (x - 1) % M := by
    calc (x - 1) % m
        = ((x - 1) % M) % m := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (x - 1) % M := Nat.mod_eq_of_lt hrem
  change (x - 1) % m + 1 + 2 ^ (2 ^ q) = 2 ^ (2 ^ (q + d))
  rw [hmod]
  exact b

theorem contest_anti {q d p i j : ℕ} (h : j ≤ i) (c : Contest q d p i) :
    Contest q d p j := by
  intro z x r u a bad
  obtain ⟨t, y, l, m, lo, g, w⟩ := c z x r u a (fun bi => bad (base_mono h bi))
  exact ⟨t, y, l, m, lo, base_mono h g, w⟩

theorem window_anti {q d n i j : ℕ} (h : j ≤ i) (w : Window q d n i) :
    Window q d n j := by
  intro z x l u a bad
  obtain ⟨t, y, r, m, lo, g, b⟩ := w z x l u a (fun bi => bad (base_mono h bi))
  exact ⟨t, y, r, m, lo, base_mono h g, b⟩

end Monotonicity

section ArbitraryHeight

variable {q d n z x i : ℕ} {H : Leveled}

/-- Semantic bridge for an arbitrary-height `Slice q d z x`: the corresponding
algebra element `f = term (initial H) (root H) (shiftWord (x - 1))` has critical
point `2^q`, sends `2^q ↦ 2^(q+d)` and `2^(q+d) ↦ z`, and satisfies
`Base q d i x ↔ act f (2^(q+i)) = 2^(q+d+i)` for every `i < d`. -/
theorem slice_to_act (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (s : Slice q d z x) :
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
  have xz : evalL (z + 1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp (by rw [xz]; exact s.2.2.1)
  have roofN : actN (z + 1) w (2 ^ (q + d)) = z := (cell lo.le).mpr (by rw [xz]; exact s.2.2.2)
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

/-- Universal height barrier: no bad `Slice q d z x` exists at any integer height
`z` with `2^(q+(d+d)) ≤ z < 2^(q+4*d)` (not merely powers of two). -/
theorem slice_tight_below_four (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < 2 ^ (q + 4 * d))
    (s : Slice q d z x) : ∀ j < d, Base q d j x := by
  obtain ⟨_, hzero, hfirst, hroof, hiff⟩ := slice_to_act h H l s
  have r : Returns (2 ^ (q + (d + d))) (2 ^ q) := by
    have t := h.toFrame.aligned
    obtain ⟨k, e⟩ := h.gap
    rw [e, ← Nat.mul_two, ← pow_succ] at t ⊢
    exact (Scale.divides t).returns
  have v : Returns (2 ^ (q + d)) (2 ^ q) := h.toFrame.source
  have roof' : (initial H).act (term (initial H) (root H) (shiftWord (x - 1))) (2 ^ (q + d)) <
      2 ^ (q + (d + d) + (d + d)) := by
    rw [hroof]
    exact u.trans_eq (by congr 1; omega)
  intro j hj
  exact (hiff j hj).mpr (agreement r v (Nat.add_assoc q d d) hzero hfirst roof' hj)

/-- At the first open window `n = 4*d`, `Window q d (4*d) i` collapses to a
single-height, same-table comparison at `z = 2^(q+4*d)`. -/
theorem window_four_iff (h : Range q d (4 * d)) (H : Leveled) (hi : i < d) :
    Window q d (4 * d) i ↔
      ∀ x, Low q d (2 ^ (q + 4 * d)) x → ¬ Base q d i x →
        ∃ y < x, Low q d (2 ^ (q + 4 * d)) y ∧ Base q d i y := by
  constructor
  · intro w x lo bad
    have hlt : 2 ^ (q + 4 * d - 1) < 2 ^ (q + 4 * d) := pow_lt (by have := h.room; omega)
    obtain ⟨t, y, ht1, ht2, ly, gy, beats⟩ := w (2 ^ (q + 4 * d)) x hlt le_rfl lo bad
    have hteq : t = 2 ^ (q + 4 * d) := le_antisymm ht2 ht1
    subst hteq
    rcases beats with hlt' | ⟨_, hyx⟩
    · exact (lt_irrefl _ hlt').elim
    · exact ⟨y, hyx, ly, gy⟩
  · intro single z x hlo hhi lo bad
    rcases hhi.eq_or_lt with rfl | hlt
    · obtain ⟨y, hyx, ly, gy⟩ := single x lo bad
      exact ⟨2 ^ (q + 4 * d), y, le_rfl, le_rfl, ly, gy, Or.inr ⟨rfl, hyx⟩⟩
    · have hz : 2 ^ (q + (d + d)) ≤ z :=
        (pow_le (by have := h.room; omega)).trans hlo.le
      exact (bad (slice_tight_below_four h H hz hlt lo.1 i hi)).elim

/-- Any bad `Slice q d z x` at height `z ≥ 2^(q+(d+d))` forces a dyadic crossing
`Cross (2^(q+d)) (2^(q+(d+d))) z`. -/
theorem slice_cross_of_bad (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (s : Slice q d z x)
    (hi : i < d) (bad : ¬ Base q d i x) :
    Cross (2 ^ (q + d)) (2 ^ (q + (d + d))) z := by
  obtain ⟨_, hzero, hfirst, hroof, hiff⟩ := slice_to_act h H l s
  let f := term (initial H) (root H) (shiftWord (x - 1))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by have := h.room; omega)
  have hnot_tight : ¬ Tight H q d f := fun ht => bad ((hiff i hi).mpr (ht i hi))
  have u := growth hzero hfirst m
  have w : 2 ^ (q + d + m) < (initial H).act f (2 ^ (q + m)) := by
    rcases u.eq_or_lt with heq | hlt
    · exfalso
      apply hnot_tight
      intro j hj
      exact fill hzero hfirst heq.symm (by omega)
    · exact hlt
  have hsrc : Returns (2 ^ (q + (m + 1))) (2 ^ q) := by
    simpa [hm] using h.toFrame.source
  have g := end_cross (a := q + m) hsrc hzero
    (hfirst.trans_le (pow_le (Nat.le_add_right _ m))) w
  rw [hfirst] at g
  have h1 : q + d + m + 1 = q + (d + d) := by omega
  have h2 : q + m + 1 = q + d := by omega
  rw [h1, h2, hroof] at g
  exact g

/-- Any bad `Slice q d z x` at height `z` below `2^(q+8*d)` forces the exact
`Triple (2^(q+d)) (2^(q+(d+d))) z`. -/
theorem slice_triple_of_bad (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < 2 ^ (q + 8 * d))
    (s : Slice q d z x) (hi : i < d) (bad : ¬ Base q d i x) :
    Triple (2 ^ (q + d)) (2 ^ (q + (d + d))) z := by
  have g := slice_cross_of_bad h H l s hi bad
  have t : d ∣ q + d := dvd_add h.divides (dvd_refl _)
  obtain ⟨k, e⟩ := h.gap
  have z2 : 2 ^ (k + 1) = d + d := by rw [pow_succ, ← e, Nat.mul_two]
  have b : 2 ^ (k + 1 + 1) ∣ q := by
    obtain ⟨j, hj⟩ := h.base
    rw [hj]
    have hlt : 2 ^ (k + 1) < 2 ^ j := by
      have := h.top
      have := h.bottom
      rw [z2, ← hj]
      omega
    exact pow_dvd_pow 2 (Nat.succ_le_of_lt (exp_lt hlt))
  rw [← Nat.add_assoc] at g ⊢
  apply g.at_cut (p := q) h.gap t (Nat.le_add_right ..)
    (by rw [z2]; have := h.room; omega) (by rw [z2]; omega) b (Nat.zero_lt_succ k)
  exact u.trans_eq (by
    congr 1
    rw [pow_succ _ (k + 1 + 1), pow_succ _ (k + 1), z2]
    omega)

/-- Below `8*d`, `Window q d n i` only needs to be checked at heights `z` in
`(2^(q+n-1), 2^(q+n)]` that satisfy `Triple (2^(q+d)) (2^(q+(d+d))) z`. -/
theorem window_restricted_below_eight (h : Range q d n) (H : Leveled)
    (hn : 4 * d ≤ n) (u : n < 8 * d) (hi : i < d) :
    Window q d n i ↔
      ∀ z x, 2 ^ (q + n - 1) < z → z ≤ 2 ^ (q + n) →
        Triple (2 ^ (q + d)) (2 ^ (q + (d + d))) z →
        Low q d z x → ¬ Base q d i x →
        ∃ t y, z ≤ t ∧ t ≤ 2 ^ (q + n) ∧ Low q d t y ∧ Base q d i y ∧ Beats t y z x := by
  constructor
  · intro w z x hlo hhi _ lo bad
    exact w z x hlo hhi lo bad
  · intro w z x hlo hhi lo bad
    have hz_lo : 2 ^ (q + (d + d)) ≤ z :=
      (pow_le (by have := h.room; omega)).trans hlo.le
    have hz_hi : z < 2 ^ (q + 8 * d) := hhi.trans_lt (pow_lt (by omega))
    exact w z x hlo hhi (slice_triple_of_bad h H hz_lo hz_hi lo.1 hi bad) lo bad

end ArbitraryHeight

section EarlySlices

variable {q d n z p x y i : ℕ} {H : Leveled}

/-- Any `Slice q d p y` strictly before the translated interval of height `z`
(`y + 2^z < 2^p`) retracts to a lower-half row `Low q d t y₀` at a strictly
higher level `z < t ≤ p`, preserving `Base q d j` for all `j < d`. -/
theorem slice_retract_early (h : Frame q d)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < p)
    (s : Slice q d p y) (early : y + 2 ^ z < 2 ^ p) :
    ∃ t y₀, z < t ∧ t ≤ p ∧ Low q d t y₀ ∧ y = move t p y₀ ∧
      ∀ j < d, Base q d j y₀ ↔ Base q d j y := by
  have hz_in : 2 ^ (q + d + 1) < z :=
    (pow_lt (show q + d + 1 < q + (d + d) by have := h.room; omega)).trans_le l
  obtain ⟨t, ht_lo, ht_hi, y₀, sy₀, hlow, hy⟩ := s.retract hz_in u.le
  have hzt : z < t := by
    rcases ht_lo.eq_or_lt with rfl | hlt
    · exfalso
      rw [hy] at early
      unfold move at early
      have := pow_le ht_hi
      have := sy₀.1
      omega
    · exact hlt
  have hlow' : y₀ + y₀ < 2 ^ t := hlow.resolve_left (Nat.ne_of_gt hzt)
  refine ⟨t, y₀, hzt, ht_hi, ⟨sy₀, hlow'⟩, hy, ?_⟩
  intro j hj
  rw [hy]
  rcases ht_hi.eq_or_lt with rfl | htp
  · rw [move_self]
  · exact (base_move htp ((h.below hj).trans_le (l.trans hzt.le)) sy₀.1).symm

/-- A good `Slice q d p y` with `y + 2^z < 2^p` produces a good `Low q d t y₀`
strictly above `z` that beats every row at height `≤ z`. -/
theorem beats_of_early_good_slice (h : Frame q d)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < p)
    (s : Slice q d p y) (early : y + 2 ^ z < 2 ^ p) (good : Base q d i y) (hi : i < d) :
    ∃ t y₀, z < t ∧ t ≤ p ∧ Low q d t y₀ ∧ Base q d i y₀ ∧
      ∀ z' x', z' ≤ z → Beats t y₀ z' x' := by
  obtain ⟨t, y₀, hzt, htp, lo, _, hbase⟩ := slice_retract_early h l u s early
  exact ⟨t, y₀, hzt, htp, lo, (hbase i hi).mpr good,
    fun z' _ hz' => Or.inl (lt_of_le_of_lt hz' hzt)⟩

/-- Exact `Triple` good-row lifter: given any good `Slice q d z x` (`z ≥ 2^(q+(d+d))`),
let `r = actN (z+1) (shiftWord (x-1)) (2^(q+d) - 1)`. Then `2^(q+d+j) < r < z` for all `j < d`,
and for EVERY `p > z` satisfying `Triple r z p`, there exists a good `Low q d t y₀`
strictly above `z` and at most `p`. -/
theorem good_low_of_triple (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < p)
    (s : Slice q d z x) (good : ∀ j < d, Base q d j x)
    (tr : Triple (actN (z + 1) (shiftWord (x - 1)) (2 ^ (q + d) - 1)) z p) :
    ∃ t y₀, z < t ∧ t ≤ p ∧ Low q d t y₀ ∧ ∀ j < d, Base q d j y₀ := by
  let w := shiftWord (x - 1)
  let B := 2 ^ (q + d)
  let r := actN (z + 1) w (B - 1)
  have room := h.room
  have start := h.inside.trans_le l
  have own : B < 2 ^ (q + d + 1) := pow_lt (Nat.lt_succ_self _)
  have lo : B < z := own.trans start
  have xz : evalL (z + 1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u1 : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp
    (by rw [xz]; exact s.2.2.1)
  have roof : actN (z + 1) w B = z := (cell lo.le).mpr (by rw [xz]; exact s.2.2.2)
  have cut (k) (e : k < B) : actN (z + 1) w k < z :=
    (actN_strict_active e ((actN_mono (z + 1) w e.le).trans_lt
      (roof.trans_lt (Nat.lt_succ_self _)))).trans_eq roof
  have rlow : r < z := cut _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have below (j) (v : j < d) : 2 ^ (q + j) < B - 1 := by
    have b := pow_le (show q + j + 1 ≤ q + d by omega)
    rw [pow_succ] at b
    have a := pow_le (show 1 ≤ q + j by have := h.wide; omega)
    change 2 ≤ 2 ^ (q + j) at a
    unfold B
    omega
  have i1 := (h.image_iff H room (start.trans (Nat.lt_succ_self _)) u1).mp
    (by rw [xz]; exact s.2.2.1)
  have above : 2 ^ (q + d + 1) < r := i1.symm.trans_lt
    (actN_strict_active (below 1 room) (i1.trans_lt (start.trans (Nat.lt_succ_self _))))
  have v := u.trans (Nat.lt_succ_self _)
  obtain ⟨g, c, m, e⟩ := (triple_iff (rlow.trans v) v (Nat.lt_succ_self _)).mp tr
  have wr : actN (p + 1) w (B - 1) = r := project_hit u.le rfl rlow.le
  have wz : actN (p + 1) w B = z := project_hit u.le roof le_rfl
  have b : B - 1 < r := (Nat.sub_le _ _).trans_lt (own.trans above)
  have early := (RealizeRowSolver.split_order wr wz c m e b lo rlow (Nat.lt_succ_self _)).1
  have a := above.trans_eq c.symm
  have o := own.trans a
  have roof' := actN_app (p + 1) g w B
  rw [wz, e, actN_fix o] at roof'
  have u' := dot_base a u1
  have sy : Slice q d p (evalL (p + 1) (.dot g w)) :=
    ⟨(evalL_range _ _).1, Nat.lt_of_add_right_lt early,
      (base_at (start.trans v)).mpr u', (cell (lo.trans u).le).mp roof'⟩
  have hsame : Same q d x (evalL (p + 1) (.dot g w)) := by
    intro j hj
    have lt := pow_lt (Nat.add_lt_add_left hj q)
    have d0 := cut _ lt
    have a0 := ((h.toFrame.below hj).trans_le l).trans (Nat.lt_succ_self _)
    have a1 := ((h.toFrame.below hj).trans_le l).trans v
    have j0 : actN (p + 1) w (2 ^ (q + j)) = actN (z + 1) w (2 ^ (q + j)) :=
      project_hit u.le rfl d0.le
    have j1 := actN_app (p + 1) g w (2 ^ (q + j))
    have i0 : actN (z + 1) w (2 ^ (q + j)) < r :=
      actN_strict_active (below j hj) (d0.trans (Nat.lt_succ_self _))
    rw [actN_fix (lt.trans o), j0, actN_fix (i0.trans_eq c.symm)] at j1
    rw [← xz, h.image_iff H hj a0 u1, h.image_iff H hj a1 u', j1]
  obtain ⟨t, y₀, hzt, htp, lo', _, hbase⟩ := slice_retract_early h.toFrame l u sy early
  exact ⟨t, y₀, hzt, htp, lo', fun j hj => (hbase j hj).mpr ((hsame j hj).mp (good j hj))⟩

/-- Exact `Triple` bad-row lifter: given `Triple (2^(q+d+i)) z p` (`2 ≤ i < d`, `R ≤ z < p`),
there exists a bad `Low q d t y₀` strictly above `z` and at most `p` with `BreakAt q d i y₀`. -/
theorem bad_low_of_triple (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) (u : z < p) (a : 2 ≤ i) (b : i < d)
    (tr : Triple (2 ^ (q + d + i)) z p) :
    ∃ t y₀, z < t ∧ t ≤ p ∧ Low q d t y₀ ∧ BreakAt q d i y₀ := by
  obtain ⟨y, sy, early, brk, _⟩ := h.split H l u a b tr
  obtain ⟨t, y₀, hzt, htp, lo, _, hbase⟩ := slice_retract_early h.toFrame l u sy early
  refine ⟨t, y₀, hzt, htp, lo, ?_, ?_⟩
  · intro j hj
    exact (hbase j (hj.trans b)).mpr (brk.1 j hj)
  · intro gi
    exact brk.2 ((hbase i b).mp gi)

/-- Good lower-half rows exist at arbitrarily high levels above any height `z ≥ 2^(q+(d+d))`. -/
theorem good_low_unbounded (h : Range q d n) (H : Leveled)
    (l : 2 ^ (q + (d + d)) ≤ z) :
    ∃ N, ∀ p > N, ∃ t y₀, z < t ∧ t ≤ p ∧ Low q d t y₀ ∧ ∀ j < d, Base q d j y₀ := by
  obtain ⟨x, sx, gx⟩ := h.tight_row H l
  obtain ⟨N, hN⟩ := h.before_any H l sx
  refine ⟨max N z, fun p hp => ?_⟩
  obtain ⟨y, sy, early, hsame⟩ := hN p ((le_max_left _ _).trans_lt hp)
  obtain ⟨t, y₀, hzt, htp, lo, _, hbase⟩ :=
    slice_retract_early h.toFrame l ((le_max_right _ _).trans_lt hp) sy early
  exact ⟨t, y₀, hzt, htp, lo, fun j hj => (hbase j hj).mpr ((hsame j hj).mp (gx j hj))⟩

end EarlySlices

end LogicUnity.CrossRepo.GeminiWitnessForwardContest

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.base_mono
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_anti
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_to_act
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_tight_below_four
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_four_iff
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_cross_of_bad
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_triple_of_bad
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.window_restricted_below_eight
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.slice_retract_early
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.beats_of_early_good_slice
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.good_low_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.bad_low_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardContest.good_low_unbounded
