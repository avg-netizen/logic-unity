import LogicUnity.CrossRepo.GeminiWitnessForwardBand

/-!
# Forward Window Decomposition, Triple-Free Gaps, and Floor Separation

This module builds on `LogicUnity.CrossRepo.GeminiWitnessForwardBand` and
`LogicUnity.CrossRepo.RealizeCompletionRaisedWindow` to analyze `Window q d n i`
and `Contest q d p i` for WITNESSES (F) in the raised family.

Main results (all Lean-checked without `sorry` or `native_decide`):
1. **MaxGood Decomposition**: Exact equivalence of `Contest q d p i` and
   `Window q d n i` with two separated conditions around the maximum height `g ≤ p`
   supporting a good `Low` row (`MaxGood q d i p g`):
   (a) no bad `Low` height above `g` (in the window), and
   (b) good wins at `g` itself.
2. **Finite-Level Triple-Free Gap Laws**: Pointwise `Triple` jump lemmas for both
   good rows (extracting the finite-level step from `Range.before_any` + `Slice.retract`)
   and bad rows (`Range.split` + `Slice.retract`), showing that `MaxGood` cannot be
   jumped by its pre-cut `Triple`, `Latest` cannot be jumped by any split `Triple`,
   and any split `Triple (2^(q+d+i)) g t` with `g < t ≤ 2^(q+n)` refutes
   `Contest q d (2^(q+n)) (d-1)` and hence `DyadicTests.Universal H`.
3. **FirstFork Existence and Ordering**: Unconditional existence and uniqueness of
   `FirstFork q d z₀` under `Leveled`, downward rounding of break and pre-cut triples
   to `z₀`, existence of a bad `Low` row at `z₀` from a split triple, and exact
   same-height reduction of `Window` when `z₀ = 2^(q+n)`.
4. **Good-Row Floor Separation**: Above the floor `2^(q+(d+d))`, every good `Slice`
   satisfies `seed q d + 2^(2^(q+d+i)+1) ≤ y`, giving an explicit numerical threshold
   below which any bad `Low` row at the top `2^(q+n)` refutes `Window` and
   `DyadicTests.Universal H`.
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardWindow

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open Proofs.III25
open AppDyadicCritical (Leveled shiftWord)
open AppFiniteCriticalAction RealizeFiniteOrbits AppFiniteSourceSupply
open RealizeTapePointwise (Triple triple_iff pow_lt pow_le exp_lt exp_le)
open RealizeLaverLimit (numeral_at)
open LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.CrossRepo.RealizeCompletion.Raised
open LogicUnity.CrossRepo.GeminiWitnessForwardBand

variable {q d n p z t x y i : ℕ} {H : Leveled}

/-! ## Section 1: Maximum Good Height and Exact Window/Contest Decomposition -/

def GoodLow (q d i z y : ℕ) : Prop :=
  Low q d z y ∧ Base q d i y

def BadLow (q d i z x : ℕ) : Prop :=
  Low q d z x ∧ ¬ Base q d i x

def HasGood (q d i z : ℕ) : Prop :=
  ∃ y, GoodLow q d i z y

def HasBad (q d i z : ℕ) : Prop :=
  ∃ x, BadLow q d i z x

def MaxGood (q d i p g : ℕ) : Prop :=
  2^(q + (d + d)) ≤ g ∧ g ≤ p ∧ HasGood q d i g ∧
    ∀ t, g < t → t ≤ p → ¬ HasGood q d i t

theorem MaxGood.unique {g₁ g₂ : ℕ}
    (h₁ : MaxGood q d i p g₁) (h₂ : MaxGood q d i p g₂) : g₁ = g₂ := by
  rcases lt_trichotomy g₁ g₂ with hlt | rfl | hgt
  · exact (h₁.2.2.2 g₂ hlt h₂.2.1 h₂.2.2.1).elim
  · rfl
  · exact (h₂.2.2.2 g₁ hgt h₁.2.1 h₁.2.2.1).elim

theorem seed_goodLow (h : Range q d n) (H : Leveled) (hi : i < d) :
    GoodLow q d i (2^(q + (d + d))) (seed q d) := by
  obtain ⟨x, hs, hbase⟩ := h.tight_row H le_rfl
  have hx : x = seed q d := h.only H hs
  rw [hx] at hs hbase
  exact ⟨⟨hs, h.seed_low H hs⟩, hbase i hi⟩

theorem exists_maxGood (h : Range q d n) (H : Leveled)
    (hp : 2^(q + (d + d)) ≤ p) (hi : i < d) :
    ∃ g, MaxGood q d i p g := by
  classical
  let S : Finset ℕ := (Finset.Icc (2^(q + (d + d))) p).filter (fun z => HasGood q d i z)
  have hne : S.Nonempty := by
    refine ⟨2^(q + (d + d)), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp⟩, ?_⟩⟩
    exact ⟨seed q d, seed_goodLow h H hi⟩
  let g := S.max' hne
  have hg_mem : g ∈ S := Finset.max'_mem S hne
  obtain ⟨hg_icc, hg_good⟩ := Finset.mem_filter.mp hg_mem
  obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg_icc
  refine ⟨g, hg_lo, hg_hi, hg_good, ?_⟩
  intro t hgt htp htgood
  have ht_mem : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_lo.trans hgt.le, htp⟩, htgood⟩
  exact (Nat.not_lt.mpr (Finset.le_max' S t ht_mem)) hgt

theorem contest_iff_maxGood {g : ℕ} (hm : MaxGood q d i p g) :
    Contest q d p i ↔
      (∀ z, g < z → z ≤ p → ¬ HasBad q d i z) ∧
      (∀ x, BadLow q d i g x → ∃ y < x, GoodLow q d i g y) := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · intro z hgz hzp ⟨x, hlow, hnb⟩
      obtain ⟨t, y, hzt, htp, hty, hby, _⟩ := hc z x (hm.1.trans hgz.le) hzp hlow hnb
      exact hm.2.2.2 t (hgz.trans_le hzt) htp ⟨y, hty, hby⟩
    · intro x ⟨hlow, hnb⟩
      obtain ⟨t, y, hgt, htp, hty, hby, hbeats⟩ := hc g x hm.1 hm.2.1 hlow hnb
      have hteq : t = g := le_antisymm
        (le_of_not_gt fun hlt => hm.2.2.2 t hlt htp ⟨y, hty, hby⟩) hgt
      rw [hteq] at hty hbeats
      rcases hbeats with hlt | ⟨_, hyx⟩
      · exact (Nat.lt_irrefl g hlt).elim
      · exact ⟨y, hyx, hty, hby⟩
  · rintro ⟨hno, hat⟩ z x hlo hzp hlow hnb
    have hzg : z ≤ g := le_of_not_gt fun hgz => hno z hgz hzp ⟨x, hlow, hnb⟩
    rcases hzg.eq_or_lt with rfl | hlt
    · obtain ⟨y, hyx, hgy⟩ := hat x ⟨hlow, hnb⟩
      exact ⟨z, y, le_rfl, hm.2.1, hgy.1, hgy.2, Or.inr ⟨rfl, hyx⟩⟩
    · obtain ⟨y, hgy⟩ := hm.2.2.1
      exact ⟨g, y, hlt.le, hm.2.1, hgy.1, hgy.2, Or.inl hlt⟩

theorem window_iff_maxGood {g : ℕ} (hm : MaxGood q d i (2^(q + n)) g) :
    Window q d n i ↔
      (∀ z, max (2^(q + n - 1)) g < z → z ≤ 2^(q + n) → ¬ HasBad q d i z) ∧
      (2^(q + n - 1) < g → ∀ x, BadLow q d i g x → ∃ y < x, GoodLow q d i g y) := by
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · intro z hlt hzp ⟨x, hlow, hnb⟩
      have hlo : 2^(q + n - 1) < z := (le_max_left _ _).trans_lt hlt
      have hgz : g < z := (le_max_right _ _).trans_lt hlt
      obtain ⟨t, y, hzt, htp, hty, hby, _⟩ := hw z x hlo hzp hlow hnb
      exact hm.2.2.2 t (hgz.trans_le hzt) htp ⟨y, hty, hby⟩
    · intro hlo x ⟨hlow, hnb⟩
      obtain ⟨t, y, hgt, htp, hty, hby, hbeats⟩ := hw g x hlo hm.2.1 hlow hnb
      have hteq : t = g := le_antisymm
        (le_of_not_gt fun hlt => hm.2.2.2 t hlt htp ⟨y, hty, hby⟩) hgt
      rw [hteq] at hty hbeats
      rcases hbeats with hlt | ⟨_, hyx⟩
      · exact (Nat.lt_irrefl g hlt).elim
      · exact ⟨y, hyx, hty, hby⟩
  · rintro ⟨hno, hat⟩ z x hlo hzp hlow hnb
    have hzg : z ≤ g := le_of_not_gt fun hgz =>
      hno z (max_lt hlo hgz) hzp ⟨x, hlow, hnb⟩
    rcases hzg.eq_or_lt with rfl | hlt
    · obtain ⟨y, hyx, hgy⟩ := hat hlo x ⟨hlow, hnb⟩
      exact ⟨z, y, le_rfl, hm.2.1, hgy.1, hgy.2, Or.inr ⟨rfl, hyx⟩⟩
    · obtain ⟨y, hgy⟩ := hm.2.2.1
      exact ⟨g, y, hlt.le, hm.2.1, hgy.1, hgy.2, Or.inl hlt⟩

theorem latest_eq_maxGood_of_base {g : ℕ}
    (hl : Latest q d p z x) (hm : MaxGood q d i p g) (hb : Base q d i x) :
    z = g := by
  have hzg : z ≤ g := le_of_not_gt fun hgz =>
    hm.2.2.2 z hgz hl.2.1 ⟨x, hl.2.2.1, hb⟩
  have hgz : g ≤ z := le_of_not_gt fun hlt => by
    obtain ⟨y, hlow, _⟩ := hm.2.2.1
    exact hl.2.2.2.2 g hlt hm.2.1 ⟨y, hlow⟩
  exact le_antisymm hzg hgz

/-! ## Section 2: Finite-Level Triple Jump Laws and Triple-Free Gaps -/

theorem base_mono (hji : j ≤ i) (hb : Base q d i x) :
    Base q d j x := by
  have hle_j : 2^(q + d) < 2^(q + d + j) + 1 := by
    have := pow_le (show q + d ≤ q + d + j by omega)
    omega
  have hseed_lt_j : 2^(2^(q + d)) - 2^(2^q) < 2^(2^(q + d + j) + 1) :=
    lt_of_le_of_lt (Nat.sub_le _ _) (pow_lt hle_j)
  have hmod_i : (x - 1) % 2^(2^(q + d + i) + 1) + 1 = 2^(2^(q + d)) - 2^(2^q) := by
    unfold Base PositiveResidue at hb
    omega
  have hdvd : 2^(2^(q + d + j) + 1) ∣ 2^(2^(q + d + i) + 1) :=
    pow_dvd_pow 2 (Nat.succ_le_succ (pow_le (Nat.add_le_add_left hji (q + d))))
  have hmod_j : (x - 1) % 2^(2^(q + d + j) + 1) =
      ((x - 1) % 2^(2^(q + d + i) + 1)) % 2^(2^(q + d + j) + 1) :=
    (Nat.mod_mod_of_dvd (x - 1) hdvd).symm
  have hsmall : (x - 1) % 2^(2^(q + d + i) + 1) < 2^(2^(q + d + j) + 1) := by omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod_j
  unfold Base PositiveResidue
  omega

theorem Range.jump_same_of_triple (h : Range q d n) (H : Leveled)
    (hz : 2^(q + (d + d)) ≤ z) (hzp : z < p) (s : Slice q d z x)
    (htr : Triple (actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1)) z p) :
    ∃ t, z < t ∧ t ≤ p ∧ ∃ y, Low q d t y ∧ Same q d x y := by
  let w := shiftWord (x - 1)
  let B := 2^(q + d)
  let r := actN (z + 1) w (B - 1)
  have room := h.room
  have start := h.inside.trans_le hz
  have own : B < 2^(q + d + 1) := pow_lt (Nat.lt_succ_self _)
  have lo : B < z := own.trans start
  have xz : evalL (z + 1) w = x :=
    numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have u : AtBase w q d 1 := (base_at (start.trans (Nat.lt_succ_self z))).mp
    (by rw [xz]; exact s.2.2.1)
  have roof : actN (z + 1) w B = z := (cell lo.le).mpr (by rw [xz]; exact s.2.2.2)
  have cut (k) (e : k < B) : actN (z + 1) w k < z :=
    (actN_strict_active e ((actN_mono (z + 1) w e.le).trans_lt
      (roof.trans_lt (Nat.lt_succ_self _)))).trans_eq roof
  have rlow : r < z := cut _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have below (j) (v : j < d) : 2^(q + j) < B - 1 := by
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
  have wz : actN (p + 1) w B = z := project_hit hzp.le roof le_rfl
  have b : B - 1 < r := (Nat.sub_le _ _).trans_lt (own.trans above)
  have hy := (RealizeRowSolver.split_order wr wz c m e b lo rlow (Nat.lt_succ_self _)).1
  have a := above.trans_eq c.symm
  have o := own.trans a
  have roof' := actN_app (p + 1) g w B
  rw [wz, e, actN_fix o] at roof'
  have u' := dot_base a u
  have hsp : Slice q d p (evalL (p + 1) (.dot g w)) :=
    ⟨(evalL_range _ _).1, Nat.lt_of_add_right_lt hy,
      (base_at (start.trans v)).mpr u', (cell (lo.trans hzp).le).mp roof'⟩
  have hsame_p : Same q d x (evalL (p + 1) (.dot g w)) := by
    intro j mj
    have lt := pow_lt (Nat.add_lt_add_left mj q)
    have d₀ := cut _ lt
    have a₀ := ((h.toFrame.below mj).trans_le hz).trans (Nat.lt_succ_self _)
    have a₁ := ((h.toFrame.below mj).trans_le hz).trans v
    have j₀ : actN (p + 1) w (2^(q + j)) = actN (z + 1) w (2^(q + j)) :=
      project_hit hzp.le rfl d₀.le
    have j₁ := actN_app (p + 1) g w (2^(q + j))
    have i₀ : actN (z + 1) w (2^(q + j)) < r :=
      actN_strict_active (below j mj) (d₀.trans (Nat.lt_succ_self _))
    rw [actN_fix (lt.trans o), j₀, actN_fix (i₀.trans_eq c.symm)] at j₁
    rw [← xz, h.image_iff H mj a₀ u, h.image_iff H mj a₁ u', j₁]
  obtain ⟨t, hzt, htp, y, hsy, hlow_or, hmove⟩ := hsp.retract start hzp.le
  have hgt : z < t := hzt.lt_of_ne (by
    rintro rfl
    have := pow_le htp
    rw [hmove] at hy
    unfold move at hy
    omega)
  have hsame_t : Same q d (evalL (p + 1) (.dot g w)) y := by
    rw [hmove]
    exact same_move (hz.trans hzt) hsy.1 htp
  exact ⟨t, hgt, htp, y, ⟨hsy, hlow_or.resolve_left hgt.ne'⟩,
    fun j mj => (hsame_p j mj).trans (hsame_t j mj)⟩

theorem maxGood_no_good_triple {g : ℕ} (h : Range q d n) (H : Leveled)
    (hi : i < d) (hm : MaxGood q d i p g)
    (hy : GoodLow q d i g y) (hgt : g < t) (htp : t ≤ p) :
    ¬ Triple (actN (g + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) g t := by
  intro htr
  obtain ⟨t', hgt', ht't, y', hlow', hsame⟩ :=
    Range.jump_same_of_triple h H hm.1 hgt hy.1.1 htr
  exact hm.2.2.2 t' hgt' (ht't.trans htp) ⟨y', hlow', (hsame i hi).mp hy.2⟩

theorem Range.bad_jump_of_triple (h : Range q d n) (H : Leveled)
    (hz : 2^(q + (d + d)) ≤ z) (hzp : z < p) (hi2 : 2 ≤ i) (hid : i < d)
    (htr : Triple (2^(q + d + i)) z p) :
    ∃ t, z < t ∧ t ≤ p ∧ ∃ x, Low q d t x ∧ BreakAt q d i x := by
  obtain ⟨y, hsp, hy, hbrk, _⟩ := h.split H hz hzp hi2 hid htr
  obtain ⟨t, hzt, htp, x, hsx, hlow_or, hmove⟩ :=
    hsp.retract (h.inside.trans_le hz) hzp.le
  have hgt : z < t := hzt.lt_of_ne (by
    rintro rfl
    have := pow_le htp
    rw [hmove] at hy
    unfold move at hy
    omega)
  have hsame : Same q d y x := by
    rw [hmove]
    exact same_move (hz.trans hzt) hsx.1 htp
  refine ⟨t, hgt, htp, x, ⟨hsx, hlow_or.resolve_left hgt.ne'⟩, ?_, ?_⟩
  · intro j hj
    exact (hsame j (hj.trans hid)).mp (hbrk.1 j hj)
  · intro hb
    exact hbrk.2 ((hsame i hid).mpr hb)

theorem latest_no_split_triple (h : Range q d n) (H : Leveled)
    (hl : Latest q d p z x) (hi2 : 2 ≤ i) (hid : i < d)
    (hzt : z < t) (htp : t ≤ p) :
    ¬ Triple (2^(q + d + i)) z t := by
  intro htr
  obtain ⟨t', hzt', ht't, y, hlow, _⟩ :=
    Range.bad_jump_of_triple h H hl.1 hzt hi2 hid htr
  exact hl.2.2.2.2 t' hzt' (ht't.trans htp) ⟨y, hlow⟩

theorem latest_no_same_triple (h : Range q d n) (H : Leveled)
    (hl : Latest q d p z x) (hs : Slice q d z y)
    (hzt : z < t) (htp : t ≤ p) :
    ¬ Triple (actN (z + 1) (shiftWord (y - 1)) (2^(q + d) - 1)) z t := by
  intro htr
  obtain ⟨t', hzt', ht't, y', hlow, _⟩ :=
    Range.jump_same_of_triple h H hl.1 hzt hs htr
  exact hl.2.2.2.2 t' hzt' (ht't.trans htp) ⟨y', hlow⟩

theorem contest_no_split_triple_above_maxGood {g : ℕ} (h : Range q d n) (H : Leveled)
    (hd : 3 ≤ d) (hm : MaxGood q d (d - 1) p g) (hc : Contest q d p (d - 1))
    (hi2 : 2 ≤ i) (hid : i < d) (hgt : g < t) (htp : t ≤ p) :
    ¬ Triple (2^(q + d + i)) g t := by
  intro htr
  obtain ⟨t', hgt', ht't, x, hlow, hbrk⟩ :=
    Range.bad_jump_of_triple h H hm.1 hgt hi2 hid htr
  have hnb : ¬ Base q d (d - 1) x := fun hb =>
    hbrk.2 (base_mono (by omega) hb)
  exact ((contest_iff_maxGood hm).mp hc).1 t' hgt' (ht't.trans htp) ⟨x, hlow, hnb⟩

theorem refute_universal_of_split_above_maxGood {g : ℕ} (h : Range q d n) (H : Leveled)
    (hd : 3 ≤ d) (hm : MaxGood q d (d - 1) (2^(q + n)) g)
    (hi2 : 2 ≤ i) (hid : i < d) (hgt : g < t) (htp : t ≤ 2^(q + n))
    (htr : Triple (2^(q + d + i)) g t) :
    ¬ Contest q d (2^(q + n)) (d - 1) ∧ ¬ DyadicTests.Universal H := by
  have hnc : ¬ Contest q d (2^(q + n)) (d - 1) := fun hc =>
    contest_no_split_triple_above_maxGood h H hd hm hc hi2 hid hgt htp htr
  refine ⟨hnc, ?_⟩
  obtain ⟨t', hgt', ht't, x, hlow, hbrk⟩ :=
    Range.bad_jump_of_triple h H hm.1 hgt hi2 hid htr
  have hnb : ¬ Base q d (d - 1) x := fun hb =>
    hbrk.2 (base_mono (by omega) hb)
  refine failure_from H h (i := d - 1) (by omega) (by omega)
    (hm.1.trans hgt'.le) (ht't.trans htp) hlow hnb ?_
  intro t₂ y₂ ht'2 ht2p hlow₂ hb₂ _
  exact hm.2.2.2 t₂ (hgt'.trans_le ht'2) ht2p ⟨y₂, hlow₂, hb₂⟩


/-! ## Section 3: FirstFork Existence, Triple Ordering, and Window Reduction -/

theorem exists_firstFork (r : Frame q d) (H : Leveled) :
    ∃! z₀, FirstFork q d z₀ := by
  classical
  have hlt : 2^(q + d) < 2^(q + (d + d)) := pow_lt (by have := r.room; omega)
  obtain ⟨K, hK⟩ := triple_above H hlt
  have hne : {z | 2^(q + (d + d)) ≤ z ∧ Triple (2^(q + d)) (2^(q + (d + d))) z}.Nonempty := by
    refine ⟨max K (2^(q + (d + d))) + 1, ?_, ?_⟩
    · omega
    · exact hK _ (Nat.lt_succ_of_le (le_max_left _ _))
  let z₀ := Nat.find hne
  refine ⟨z₀, ⟨Nat.find_spec hne, fun z hz => Nat.find_min' hne hz⟩, ?_⟩
  intro z₁ hz₁
  exact le_antisymm (hz₁.2 (Nat.find_spec hne)) (Nat.find_min' hne hz₁.1)

theorem triple_break_ge_firstFork {z₀ : ℕ} (r : Frame q d)
    (hf : FirstFork q d z₀) (hid : i < d) (hgt : 2^(q + (d + d)) < z)
    (htr : Triple (2^(q + d + i)) (2^(q + (d + d))) z) :
    z₀ ≤ z := by
  obtain ⟨k, hk⟩ := r.gap
  have hdvd : 2^k ∣ q + d := by
    rw [← hk]
    exact dvd_add r.divides (dvd_refl _)
  have hlo : q + d ≤ q + d + i := by omega
  have hhi : q + d + i < q + d + 2^k := by rw [← hk]; omega
  have hbase : 2^(q + d + 2^k) ≤ 2^(q + (d + d)) := by
    rw [← hk, Nat.add_assoc]
  have hback : Triple (2^(q + d)) (2^(q + (d + d))) z :=
    htr.back_exp hdvd hlo hhi hbase hgt
  exact hf.2 ⟨hgt.le, hback⟩

theorem triple_precut_ge_firstFork {z₀ r₀ : ℕ} (r : Frame q d)
    (hf : FirstFork q d z₀)
    (hr_lo : 2^(q + (d + d) - 1) ≤ r₀) (hr_hi : r₀ < 2^(q + (d + d)))
    (hgt : 2^(q + (d + d)) < z)
    (htr : Triple r₀ (2^(q + (d + d))) z) :
    Triple (2^(q + (d + d) - 1)) (2^(q + (d + d))) z ∧ z₀ ≤ z := by
  have hroom := r.room
  have hpow : 2^(q + (d + d) - 1) + 2^(q + (d + d) - 1) = 2^(q + (d + d)) := by
    rw [← Nat.two_mul, ← pow_succ']
    congr 1
    omega
  have hback_int : Triple (2^(q + (d + d) - 1)) (2^(q + (d + d))) z :=
    htr.back_interval (dvd_refl _) hr_lo (by omega) (by omega) hgt
  have hEq : q + (d + d) - 1 = q + d + (d - 1) := by omega
  rw [hEq] at hback_int
  have hge : z₀ ≤ z := triple_break_ge_firstFork r hf (by omega) hgt hback_int
  rw [← hEq] at hback_int
  exact ⟨hback_int, hge⟩

theorem bad_at_firstFork_of_split {z₀ : ℕ} (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hf : FirstFork q d z₀) (h8 : z₀ < 2^(q + 8 * d))
    (hi2 : 2 ≤ i) (hid : i < d)
    (htr : Triple (2^(q + d + i)) (2^(q + (d + d))) z₀) :
    ∃ x, Low q d z₀ x ∧ BreakAt q d i x := by
  have hgt : 2^(q + (d + d)) < z₀ := by
    have h4 := firstFork_ge_four h.toFrame hf
    have hroom := h.room
    exact (pow_lt (show q + (d + d) < q + 4 * d by omega)).trans_le h4
  obtain ⟨x, hs, _, hbrk, _⟩ := h.split H le_rfl hgt hi2 hid htr
  have hlow : Low q d z₀ x :=
    bad_at_firstFork_is_low h H hq hf h8 hs hid hbrk.2
  exact ⟨x, hlow, hbrk⟩

theorem window_at_firstFork_pow_iff {z₀ : ℕ} (h : Range q d n) (H : Leveled)
    (hq : 4 * d ≤ q) (hf : FirstFork q d z₀) (h4 : 4 * d ≤ n) (h8 : n < 8 * d)
    (hzeq : z₀ = 2^(q + n)) (hid : i < d) :
    Window q d n i ↔
      ∀ x, Slice q d z₀ x → ¬ Base q d i x →
        ∃ y < x, Low q d z₀ y ∧ Base q d i y := by
  have hz_lo : 2^(q + n - 1) < z₀ := by
    rw [hzeq]
    exact pow_lt (by have := h.room; omega)
  have hz_hi : z₀ ≤ 2^(q + n) := hzeq.le
  have hz8 : z₀ < 2^(q + 8 * d) := by
    rw [hzeq]
    exact pow_lt (by omega)
  rw [window_at_firstFork_iff h H hq hf h4 h8 hz_lo hid]
  constructor
  · intro hw x hs hnb
    have hlow : Low q d z₀ x := bad_at_firstFork_is_low h H hq hf hz8 hs hid hnb
    obtain ⟨t, y, hzt, htp, hty, hby, hbeats⟩ := hw z₀ x le_rfl hz_hi hlow hnb
    have hteq : t = z₀ := le_antisymm (htp.trans_eq hzeq.symm) hzt
    rw [hteq] at hty hbeats
    rcases hbeats with hlt | ⟨_, hyx⟩
    · exact (Nat.lt_irrefl z₀ hlt).elim
    · exact ⟨y, hyx, hty, hby⟩
  · intro hsame z x hlo hhi hlow hnb
    have hzeq' : z = z₀ := le_antisymm (hhi.trans_eq hzeq.symm) hlo
    subst hzeq'
    obtain ⟨y, hyx, hty, hby⟩ := hsame x hlow.1 hnb
    exact ⟨z, y, le_rfl, hz_hi, hty, hby, Or.inr ⟨rfl, hyx⟩⟩

/-! ## Section 4: Good-Row Floor Separation and Same-Height Refutation Criterion -/

theorem seed_slice_iff_floor (h : Range q d n) (H : Leveled)
    (hz : 2^(q + (d + d)) ≤ z) :
    Slice q d z (seed q d) ↔ z = 2^(q + (d + d)) := by
  constructor
  · intro hs
    have hfloor : Slice q d (2^(q + (d + d))) (seed q d) :=
      (h.bottom_row H).mpr rfl
    let w := shiftWord (seed q d - 1)
    have hxz_floor : evalL (2^(q + (d + d)) + 1) w = seed q d :=
      numeral_at hfloor.1 (hfloor.2.1.le.trans (pow_le (Nat.le_succ _)))
    have hxz : evalL (z + 1) w = seed q d :=
      numeral_at hs.1 (hs.2.1.le.trans (pow_le (Nat.le_succ _)))
    have hB_lt : 2^(q + d) < 2^(q + (d + d)) := pow_lt (by have := h.room; omega)
    have hact_floor : actN (2^(q + (d + d)) + 1) w (2^(q + d)) = 2^(q + (d + d)) :=
      (cell hB_lt.le).mpr (by rw [hxz_floor]; exact hfloor.2.2.2)
    have hact_proj : actN (z + 1) w (2^(q + d)) = 2^(q + (d + d)) :=
      project_hit hz hact_floor le_rfl
    have hact_z : actN (z + 1) w (2^(q + d)) = z :=
      (cell (hB_lt.le.trans hz)).mpr (by rw [hxz]; exact hs.2.2.2)
    exact hact_z.symm.trans hact_proj
  · rintro rfl
    exact (h.bottom_row H).mpr rfl

theorem good_slice_above_floor_ge (h : Range q d n) (H : Leveled)
    (hgt : 2^(q + (d + d)) < z) (hs : Slice q d z y)
    (hb : Base q d i y) :
    seed q d + 2^(2^(q + d + i) + 1) ≤ y := by
  have hne : y ≠ seed q d := by
    rintro rfl
    exact hgt.ne' ((seed_slice_iff_floor h H hgt.le).mp hs)
  have hroom := h.room
  have hseed_pos : 0 < seed q d := by
    unfold seed
    exact Nat.sub_pos_of_lt (pow_lt (pow_lt (by omega)))
  have hmod : (y - 1) % 2^(2^(q + d + i) + 1) = seed q d - 1 := by
    unfold Base PositiveResidue at hb
    unfold seed
    omega
  have hdiv : y - 1 = 2^(2^(q + d + i) + 1) * ((y - 1) / 2^(2^(q + d + i) + 1)) +
      (y - 1) % 2^(2^(q + d + i) + 1) := (Nat.div_add_mod _ _).symm
  have hqpos : 1 ≤ (y - 1) / 2^(2^(q + d + i) + 1) := by
    by_contra hq0
    have hqeq : (y - 1) / 2^(2^(q + d + i) + 1) = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
    rw [hqeq, Nat.mul_zero, Nat.zero_add, hmod] at hdiv
    have hy1 := hs.1
    exact hne (by omega)
  have hmul : 2^(2^(q + d + i) + 1) ≤
      2^(2^(q + d + i) + 1) * ((y - 1) / 2^(2^(q + d + i) + 1)) :=
    Nat.le_mul_of_pos_right _ hqpos
  have hy1 := hs.1
  rw [hmod] at hdiv
  omega

theorem bad_beats_all_good_same_height_of_lt (h : Range q d n) (H : Leveled)
    (hgt : 2^(q + (d + d)) < z)
    (hx : x < seed q d + 2^(2^(q + d + i) + 1))
    (hs : Slice q d z y) (hb : Base q d i y) :
    x < y :=
  lt_of_lt_of_le hx (good_slice_above_floor_ge h H hgt hs hb)

theorem refute_universal_of_low_top_lt (h : Range q d n) (H : Leveled)
    (hgt : d + d < n) (hi2 : 2 ≤ i) (hid : i < d)
    (hlow : Low q d (2^(q + n)) x) (hnb : ¬ Base q d i x)
    (hx : x < seed q d + 2^(2^(q + d + i) + 1)) :
    ¬ Window q d n i ∧ ¬ DyadicTests.Universal H := by
  have hz_gt : 2^(q + (d + d)) < 2^(q + n) := pow_lt (by omega)
  have hz_lo : 2^(q + n - 1) < 2^(q + n) := pow_lt (by have := h.room; omega)
  have hnw : ¬ Window q d n i := by
    intro hw
    obtain ⟨t, y, hzt, htp, hty, hby, hbeats⟩ := hw (2^(q + n)) x hz_lo le_rfl hlow hnb
    have hteq : t = 2^(q + n) := le_antisymm htp hzt
    rw [hteq] at hty hbeats
    rcases hbeats with hlt | ⟨_, hyx⟩
    · exact (Nat.lt_irrefl _ hlt).elim
    · exact (bad_beats_all_good_same_height_of_lt h H hz_gt hx hty.1 hby).asymm hyx
  refine ⟨hnw, ?_⟩
  refine failure_from H h hi2 hid hz_gt.le le_rfl hlow hnb ?_
  intro t y hzt htp hty hby hbeats
  have hteq : t = 2^(q + n) := le_antisymm htp hzt
  rw [hteq] at hty hbeats
  rcases hbeats with hlt | ⟨_, hyx⟩
  · exact Nat.lt_irrefl _ hlt
  · exact (bad_beats_all_good_same_height_of_lt h H hz_gt hx hty.1 hby).asymm hyx

end LogicUnity.CrossRepo.GeminiWitnessForwardWindow

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.exists_maxGood
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.contest_iff_maxGood
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.window_iff_maxGood
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_eq_maxGood_of_base
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.Range.jump_same_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.maxGood_no_good_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.Range.bad_jump_of_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_no_split_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_no_same_triple
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.contest_no_split_triple_above_maxGood
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.refute_universal_of_split_above_maxGood
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.exists_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.triple_break_ge_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.triple_precut_ge_firstFork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.bad_at_firstFork_of_split
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.window_at_firstFork_pow_iff
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.seed_slice_iff_floor
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.good_slice_above_floor_ge
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.bad_beats_all_good_same_height_of_lt
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardWindow.refute_universal_of_low_top_lt
