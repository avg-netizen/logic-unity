import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns

/-!
# Row 11 (`MIXED-MINIMA`): Universal Double-Squaring Barrier, Interior-Gap Exclusion, and Exact Classification of `Returns 256 r` for `1 ≤ r < 16`

Closes the sole remaining undecided point (`y = 256`) below `2 ^ (2 ^ 2059)` for `Returns y r`
with `5 ≤ r < 16` (left open in `2026-12-25-1201-gemini-returns-5-to-15-and-16.md`), via three
general all-`n` laws on triples and finite return chains:

1. **Universal Double-Squaring Barrier (`triple_double_square_barrier`):**
   For any `n : ℕ` with `Returns (2 ^ n) 1` and `Returns (2 ^ n * 2 ^ n) 1`, and any
   `Quad 0 a b (2 ^ n)` (`0 < a < b < 2 ^ n`), every `Triple b (2 ^ n) t` satisfies
   `(2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) ≤ t`. (Generalizes `RoadMixedMinima.triple_256` at `n = 2`,
   where `Quad 0 1 2 4` gives `256 ≤ t`, to arbitrary `n`; at `n = 4`, `Quad 0 4 8 16` from
   `RoadStem256.sig15` gives `Triple 8 16 t → 65536 ≤ t`.)
2. **Universal Interior-Gap Exclusion (`not_triple_square_of_straddling`):**
   For any `n : ℕ` with `Returns (2 ^ n) 1`, if `Triple a b (2 ^ n)` holds with
   `0 < a < c < b < 2 ^ n`, then `¬ Triple c (2 ^ n) (2 ^ n * 2 ^ n)`.
3. **Universal Downward Pullback (`triple_pullback_middle`):**
   If `a < c < q`, `Triple a c q`, and `Triple c q y`, then `Triple a q y`.
   In particular, `Triple c 16 t → 65536 ≤ t` for all `c ∈ {8, 12, 14, 15}`.
4. **Exact Classification of `Returns 256 r` for `1 ≤ r < 16` (`returns_256_iff_lt_sixteen`):**
   `Returns 256 r ↔ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4` unconditionally. In particular,
   `¬ Triple c 16 256` and `¬ Returns 256 r` for all `5 ≤ r < 16`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturns256Lt16

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256 RoadMixedMinima

/-! ## Section 1: Universal Height-Stability and Structural Laws on Triples -/

/-- A `Quad c e d d'` with `c < e < d < d'` is witnessed at every height `N > d'`. -/
theorem quad_at_level {c e d d' N : ℕ}
    (hce : c < e) (hed : e < d) (hdd' : d < d') (hN : d' < N)
    (hq : Quad c e d d') :
    ∃ w : LTerm, sigN N w = c ∧ actN N w c = e ∧ actN N w e = d ∧ actN N w d = d' := by
  obtain ⟨M, w, hd'M, hs, h0, h1, h2⟩ := hq
  have hcM : c < M := hce.trans (hed.trans (hdd'.trans hd'M))
  have heM : e < M := hed.trans (hdd'.trans hd'M)
  have hdM : d < M := hdd'.trans hd'M
  have hcN : c < N := hce.trans (hed.trans (hdd'.trans hN))
  have heN : e < N := hed.trans (hdd'.trans hN)
  have hdN : d < N := hdd'.trans hN
  rcases le_total M N with hMN | hNM
  · refine ⟨w, ?_, ?_, ?_, ?_⟩
    · have := sigN_project (a := w) hMN; rw [hs] at this; omega
    · have := actN_project (a := w) (k := c) hMN; rw [h0] at this; omega
    · have := actN_project (a := w) (k := e) hMN; rw [h1] at this; omega
    · have := actN_project (a := w) (k := d) hMN; rw [h2] at this; omega
  · refine ⟨w, ?_, ?_, ?_, ?_⟩
    · have := sigN_project (a := w) hNM; rw [hs] at this; omega
    · have := actN_project (a := w) (k := c) hNM; rw [h0] at this; omega
    · have := actN_project (a := w) (k := e) hNM; rw [h1] at this; omega
    · have := actN_project (a := w) (k := d) hNM; rw [h2] at this; omega

/-- Strict square barrier at `0`: any triple `c ↦ x ↦ y` with `0 < c < 2^n < x` and
`Returns (2^n) 1` satisfies `2^n * 2^n < y`. -/
theorem triple_strict_square_barrier {n c x y : ℕ}
    (d : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqx : 2 ^ n < x)
    (htr : Triple c x y) :
    2 ^ n * 2 ^ n < y := by
  have hxy : x < y := by
    have := RealizeTapeGaps.triple (hcq.trans hqx) htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  obtain ⟨f, hfs, _, hfx⟩ := (triple_iff (N := N) (by omega) (by omega) hyN).mp htr
  have hf0 : actN N f 0 = 0 := actN_fix (by rw [hfs]; exact hc0)
  have hfq_lt_y : actN N f (2 ^ n) < y := by
    have := actN_strict_active (N := N) (a := f) hqx
      ((actN_mono N f hqx.le).trans_lt (hfx.trans_lt hyN))
    rwa [hfx] at this
  have hsq := Slide.square (p := 0) (n := n) (N := N) (Slide.zero _) d f
    (by rw [hfs]; simpa using hcq)
    (by rw [hf0]; simp)
    (by simpa using hfq_lt_y.trans hyN)
  simp only [Nat.zero_add] at hsq
  exact lt_of_le_of_lt hsq hfq_lt_y

/-- **Universal Double-Squaring Barrier:**
For any `n` with `Returns (2^n) 1` and `Returns (2^n * 2^n) 1`, and any `Quad 0 a b (2^n)`
with `0 < a < b < 2^n`, every `Triple b (2^n) t` satisfies `(2^n * 2^n) * (2^n * 2^n) ≤ t`. -/
theorem triple_double_square_barrier {n a b t : ℕ}
    (d : Returns (2 ^ n) 1)
    (d2 : Returns (2 ^ n * 2 ^ n) 1)
    (ha : 0 < a) (hab : a < b) (hbq : b < 2 ^ n)
    (hq : Quad 0 a b (2 ^ n))
    (htr : Triple b (2 ^ n) t) :
    (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) ≤ t := by
  have hqt : 2 ^ n < t := by
    have := RealizeTapeGaps.triple hbq htr
    omega
  let N := t + 1
  have htN : t < N := Nat.lt_succ_self t
  obtain ⟨v, hvs, hvb, hvq⟩ :=
    (triple_iff (N := N) (hbq.trans (hqt.trans htN)) (hqt.trans htN) htN).mp htr
  obtain ⟨u, hus, hu0, hua, hub⟩ := quad_at_level ha hab hbq (hqt.trans htN) hq
  have hv0 : actN N v 0 = 0 := actN_fix (by rw [hvs]; exact ha.trans hab)
  have hva : actN N v a = a := actN_fix (by rw [hvs]; exact hab)
  -- F = v · u : 0 ↦ a ↦ 2^n ↦ t
  let F := LTerm.dot v u
  have hFs : sigN N F = 0 := by rw [sigN_app, hus, hv0]
  have hF0 : actN N F 0 = a := by have i := actN_app N v u 0; rwa [hv0, hu0, hva] at i
  have hFa : actN N F a = 2 ^ n := by have i := actN_app N v u a; rwa [hva, hua, hvb] at i
  have hFq : actN N F (2 ^ n) = t := by have i := actN_app N v u b; rwa [hvb, hub, hvq] at i
  -- G = F · u : sigN = a, G(0) = 0, G(2^n) = F(b), G(F(b)) = t
  let G := LTerm.dot F u
  have hGs : sigN N G = a := by rw [sigN_app, hus, hF0]
  have hG0 : actN N G 0 = 0 := actN_fix (by rw [hGs]; exact ha)
  have hGq : actN N G (2 ^ n) = actN N F b := by
    have i := actN_app N F u a; rwa [hFa, hua] at i
  have hGFb : actN N G (actN N F b) = t := by
    have i := actN_app N F u b; rwa [hub, hFq] at i
  have hFb_le : actN N F b ≤ t := (actN_mono N F hbq.le).trans_eq hFq
  -- First squaring on 2^n: 2^n * 2^n ≤ G(2^n) = F(b)
  have hq1 := Slide.square (p := 0) (n := n) (N := N) (Slide.zero _) d G
    (by rw [hGs]; simpa using hab.trans hbq)
    (by rw [hG0]; simp)
    (by rw [Nat.zero_add, hGq]; exact hFb_le.trans_lt htN)
  simp only [Nat.zero_add] at hq1
  rw [hGq] at hq1
  -- Second squaring on 2^(2*n) = 2^n * 2^n: (2^n * 2^n)^2 ≤ G(2^n * 2^n) ≤ G(F(b)) = t
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  have hd2' : Returns (2 ^ (2 * n)) 1 := by rwa [h2n]
  have hGqq_le : actN N G (2 ^ (2 * n)) ≤ t := by
    rw [h2n]
    exact (actN_mono N G hq1).trans_eq hGFb
  have hq2 := Slide.square (p := 0) (n := 2 * n) (N := N) (Slide.zero _) hd2' G
    (by rw [hGs, Nat.zero_add, h2n]; exact (hab.trans hbq).trans_le (Nat.le_mul_self _))
    (by rw [hG0, Nat.zero_add]; exact Nat.two_pow_pos _)
    (by rw [Nat.zero_add]; exact hGqq_le.trans_lt htN)
  simp only [Nat.zero_add, h2n] at hq2
  exact hq2.trans (by rwa [← h2n])

/-- **Universal Interior-Gap Exclusion:**
If `Returns (2^n) 1` and `Triple a b (2^n)` with `0 < a < c < b < 2^n`, then
`¬ Triple c (2^n) (2^n * 2^n)`. -/
theorem not_triple_square_of_straddling {n a b c : ℕ}
    (d : Returns (2 ^ n) 1)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbq : b < 2 ^ n)
    (hab : Triple a b (2 ^ n)) :
    ¬ Triple c (2 ^ n) (2 ^ n * 2 ^ n) := by
  intro htr
  let q := 2 ^ n
  let N := q * q + 1
  have hqqN : q * q < N := Nat.lt_succ_self _
  have hq_lt_qq : q < q * q := by
    have hq2 : 1 < q := by
      have := ha.trans (hac.trans (hcb.trans hbq))
      omega
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hq2 (by omega)
  obtain ⟨f, hfs, hfc, hfq⟩ :=
    (triple_iff (N := N) ((hcb.trans hbq).trans (hq_lt_qq.trans hqqN))
      (hq_lt_qq.trans hqqN) hqqN).mp htr
  have hfa : actN N f a = a := actN_fix (by rw [hfs]; exact hac)
  have hfb_lt : actN N f b < q * q := by
    have := actN_strict_active (N := N) (a := f) hbq
      ((actN_mono N f hbq.le).trans_lt (hfq.trans_lt hqqN))
    rwa [hfq] at this
  have hq_lt_fb : q < actN N f b := by
    have := actN_strict_active (N := N) (a := f) hcb
      ((actN_mono N f hcb.le).trans_lt (hfb_lt.trans hqqN))
    rwa [hfc] at this
  have htr' : Triple a (actN N f b) (q * q) := by
    have h := hab.transport (N := N) (f := f) (hac.trans hcb) hbq
      (hq_lt_qq.trans hqqN) (hfq.trans_lt hqqN)
    rwa [hfa, hfq] at h
  have hbad := triple_strict_square_barrier d ha (hac.trans (hcb.trans hbq)) hq_lt_fb htr'
  exact lt_irrefl _ hbad

/-- **Universal Downward Pullback:**
`Triple a c q` and `Triple c q y` (`a < c < q`) compose to `Triple a q y`. -/
theorem triple_pullback_middle {a c q y : ℕ}
    (hac : a < c) (hcq : c < q)
    (h1 : Triple a c q) (h2 : Triple c q y) :
    Triple a q y := by
  have hqy : q < y := by
    have := RealizeTapeGaps.triple hcq h2
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  obtain ⟨w, hws, hwa, hwc⟩ :=
    (triple_iff (N := N) (hac.trans (hcq.trans (hqy.trans hyN)))
      (hcq.trans (hqy.trans hyN)) (hqy.trans hyN)).mp h1
  obtain ⟨u, hus, huc, huq⟩ :=
    (triple_iff (N := N) (hcq.trans (hqy.trans hyN)) (hqy.trans hyN) hyN).mp h2
  have hua : actN N u a = a := actN_fix (by rw [hus]; exact hac)
  refine (triple_iff (N := N) (hac.trans (hcq.trans (hqy.trans hyN)))
    (hqy.trans hyN) hyN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, hua]
  · have i := actN_app N u w a; rwa [hua, hwa, huc] at i
  · have i := actN_app N u w c; rwa [huc, hwc, huq] at i

/-! ## Section 2: Instantiation at `q = 16` (`q² = 256`) and Exclusion of `5 ≤ r < 16` -/

/-- The numeral `15` witnesses `Quad 0 4 8 16` at height `17`. -/
theorem quad_0_4_8_16 : Quad 0 4 8 16 := by
  obtain ⟨hs, ha0, ha4, ha8⟩ := RoadStem256.sig15 (N := 17) le_rfl
  exact ⟨17, W 15, by decide, hs, ha0, ha4, ha8⟩

/-- **Double-squaring lower bound at `8 ↦ 16`:** every `Triple 8 16 t` has `65536 ≤ t`. -/
theorem triple_eight_sixteen_ge_65536 {t : ℕ} (h : Triple 8 16 t) : 65536 ≤ t := by
  have h16 : Returns (2 ^ 4) 1 := returns_sixteen Four.jump
  have h256 : Returns (2 ^ 4 * 2 ^ 4) 1 := by
    simpa [tower] using returns_tower 3
  have hb := triple_double_square_barrier (n := 4) (a := 4) (b := 8)
    h16 h256 (by decide) (by decide) (by decide) quad_0_4_8_16 h
  simpa using hb

private theorem triple_4_8_16 : Triple 4 8 16 := by
  obtain ⟨hs, ha0, ha4, ha8⟩ := RoadStem256.sig15 (N := 17) le_rfl
  refine (triple_iff (N := 17) (by decide) (by decide) (by decide)).mpr
    ⟨.dot (W 15) (W 15), ?_, ?_, ?_⟩
  · rw [sigN_app, hs, ha0]
  · have i := actN_app 17 (W 15) (W 15) 0; rwa [ha0, ha4] at i
  · have i := actN_app 17 (W 15) (W 15) 4; rwa [ha4, ha8] at i

private theorem triple_8_12_16 : Triple 8 12 16 := by
  simpa using (Slide.divides (p := 8) (n := 3) ⟨1, rfl⟩).jump

private theorem triple_12_14_16 : Triple 12 14 16 := by
  simpa using (Slide.divides (p := 12) (n := 2) ⟨3, rfl⟩).jump

private theorem triple_14_15_16 : Triple 14 15 16 := by
  simpa using (Slide.divides (p := 14) (n := 1) ⟨7, rfl⟩).jump

/-- Downward pullback extends `65536 ≤ t` from `c = 8` to `c ∈ {12, 14, 15}`. -/
theorem triple_dyadic_sixteen_ge_65536 {c t : ℕ}
    (hc : c = 8 ∨ c = 12 ∨ c = 14 ∨ c = 15) (h : Triple c 16 t) : 65536 ≤ t := by
  rcases hc with rfl | rfl | rfl | rfl
  · exact triple_eight_sixteen_ge_65536 h
  · exact triple_eight_sixteen_ge_65536
      (triple_pullback_middle (by decide) (by decide) triple_8_12_16 h)
  · exact triple_eight_sixteen_ge_65536
      (triple_pullback_middle (by decide) (by decide) triple_8_12_16
        (triple_pullback_middle (by decide) (by decide) triple_12_14_16 h))
  · exact triple_eight_sixteen_ge_65536
      (triple_pullback_middle (by decide) (by decide) triple_8_12_16
        (triple_pullback_middle (by decide) (by decide) triple_12_14_16
          (triple_pullback_middle (by decide) (by decide) triple_14_15_16 h)))

/-- No `c ∈ {5, ..., 15}` admits a triple `c ↦ 16 ↦ 256`. -/
theorem not_triple_c_sixteen_256 {c : ℕ} (hc5 : 5 ≤ c) (hc16 : c < 16) :
    ¬ Triple c 16 256 := by
  have h16 : Returns (2 ^ 4) 1 := returns_sixteen Four.jump
  intro htr
  have hcases :
      c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
      c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_4_8_16 htr
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_4_8_16 htr
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_4_8_16 htr
  · have := triple_eight_sixteen_ge_65536 htr; omega
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_8_12_16 htr
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_8_12_16 htr
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_8_12_16 htr
  · have := triple_dyadic_sixteen_ge_65536 (Or.inr (Or.inl rfl)) htr; omega
  · exact not_triple_square_of_straddling (n := 4) h16 (by decide) (by decide) (by decide)
      (by decide) triple_12_14_16 htr
  · have := triple_dyadic_sixteen_ge_65536 (Or.inr (Or.inr (Or.inl rfl))) htr; omega
  · have := triple_dyadic_sixteen_ge_65536 (Or.inr (Or.inr (Or.inr rfl))) htr; omega

/-- No `r ∈ {5, ..., 15}` satisfies `Returns 256 r`. -/
theorem not_returns_256_five_to_fifteen {r : ℕ} (hr5 : 5 ≤ r) (hr16 : r < 16) :
    ¬ Returns 256 r := by
  intro hret
  have haux : ∀ {y c : ℕ}, Returns y c → y = 256 → 5 ≤ c → c < 16 → False := by
    intro y c h
    induction h with
    | @last c =>
      intro hy _ hc16
      omega
    | @step c x y hcx htr hrest ih =>
      intro hy hc5 hc16
      subst hy
      rcases lt_trichotomy x 16 with hx16 | rfl | h16x
      · exact ih rfl (by omega) hx16
      · exact not_triple_c_sixteen_256 hc5 hc16 htr
      · have hbad := triple_strict_square_barrier (n := 4) (returns_sixteen Four.jump)
          (by omega) hc16 h16x htr
        omega
  exact haux hret rfl hr5 hr16

/-! ## Section 3: Positive Witnesses and Exact Classification of `Returns 256 r` for `1 ≤ r < 16` -/

/-- `Returns 256 16`, by transporting `Reaches 16 1 8` along `pairWord 1 16` and finishing with
`Returns 256 128`. -/
theorem returns_256_sixteen : Returns 256 16 := by
  obtain ⟨k, hk, hreach⟩ := half_route 2
  have hk3 : k = 3 := by
    have : 2 * 2 ^ k = 16 := by simpa [tower] using hk.symm
    have : 2 ^ k = 8 := by omega
    have : 2 ^ k = 2 ^ 3 := this
    exact Nat.pow_right_injective (by decide) this
  subst hk3
  obtain ⟨c, p1, p16⟩ := Width.pair_square (q := 16) ⟨4, rfl⟩ (returns_sixteen Four.jump)
  have h0 : actN (Width.level 16) (pairWord 1 16) 0 = 0 := actN_fix (by rw [c]; decide)
  have h8 : actN (Width.level 16) (pairWord 1 16) 8 = 128 :=
    half_square (x := 8) ⟨3, rfl⟩ h0 p1 p16 (Nat.lt_succ_self 256)
  have htr := hreach.transport (N := Width.level 16) (f := pairWord 1 16)
    (by change actN (Width.level 16) (pairWord 1 16) 16 < Width.level 16; rw [p16]; exact Nat.lt_succ_self 256)
  change Reaches (actN (Width.level 16) (pairWord 1 16) 16)
    (actN (Width.level 16) (pairWord 1 16) 1) (actN (Width.level 16) (pairWord 1 16) 8) at htr
  rw [p16, p1, h8] at htr
  exact htr.finish (by simpa using (returns_pow 7).upper)

/-- `Triple 4 16 256`, witnessed by `W 65520` in `RoadStem256.top_row`. -/
theorem triple_four_sixteen_256 : Triple 4 16 256 := by
  obtain ⟨_, a4, a16, _⟩ := RoadStem256.top_row
  have hs : sigN 257 (W 65520) = 4 :=
    (pair_actions (N := 257) (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr ⟨W 65520, hs, a4, a16⟩

/-- `Returns 256 4`. -/
theorem returns_256_four : Returns 256 4 :=
  .step (by decide) triple_four_sixteen_256 returns_256_sixteen

/-- `Returns 256 2`. -/
theorem returns_256_two : Returns 256 2 :=
  .step (by decide) RoadStem256.triple_two_four returns_256_four

/-- `Triple 3 4 256`, witnessed by `W 8 = shiftWord 7` at height `257`. -/
theorem triple_three_four_256 : Triple 3 4 256 := by
  obtain ⟨c, g₀, g₁, g₂, _⟩ := generator_small (N := 257) (by decide)
  obtain ⟨_, o₂, o₄⟩ := RoadStem256.orbit12
  have s8 : sigN 257 (W 8) = 3 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).1
  have p8 : actN 257 (W 8) 3 = 4 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).2
  have x₀ : actN 257 (W 8) 0 = 0 := actN_fix (by rw [s8]; decide)
  have x₁ : actN 257 (W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have b₀ := succ_act (N := 257) (n := 8) (by decide) 0
  rw [x₀, g₀, x₁] at b₀
  have b₁ := succ_act (N := 257) (n := 8) (by decide) 1
  rw [x₁, g₁, x₂] at b₁
  have b₂ := succ_act (N := 257) (n := 8) (by decide) 2
  rw [x₂, g₂] at b₂
  have s10 := succ_sig (N := 257) (n := 9) (by decide)
  rw [c, b₀] at s10
  have d₀ : actN 257 (W 10) 0 = 0 := actN_fix (by rw [s10]; decide)
  have d₁ := succ_act (N := 257) (n := 9) (by decide) 0
  rw [b₀, g₀, b₁] at d₁
  have d₂ := succ_act (N := 257) (n := 9) (by decide) 1
  rw [b₁, g₁] at d₂
  have e₀ := succ_act (N := 257) (n := 10) (by decide) 0
  rw [d₀, g₀, d₁] at e₀
  have e₂ := succ_act (N := 257) (n := 10) (by decide) 1
  rw [d₁, g₁] at e₂
  have f₁ := succ_act (N := 257) (n := 11) (by decide) 0
  rw [e₀, o₂, g₀] at f₁
  have f₂ := succ_act (N := 257) (n := 11) (by decide) 1
  rw [← f₁, o₄, g₁] at f₂
  refine (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr ⟨W 8, s8, p8, ?_⟩
  rw [← b₂, ← d₂, ← e₂, ← f₂]

/-- `Returns 256 3`. -/
theorem returns_256_three : Returns 256 3 :=
  .step (by decide) triple_three_four_256 returns_256_four

/-- **Exact unconditional classification of `Returns 256 r` for `1 ≤ r < 16`:** -/
theorem returns_256_iff_lt_sixteen {r : ℕ} (hr1 : 1 ≤ r) (hr16 : r < 16) :
    Returns 256 r ↔ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  constructor
  · intro hret
    by_contra hnot
    exact not_returns_256_five_to_fifteen (by omega) hr16 hret
  · rintro (rfl | rfl | rfl | rfl)
    · simpa [tower] using returns_tower 3
    · exact returns_256_two
    · exact returns_256_three
    · exact returns_256_four

end LogicUnity.CrossRepo.GeminiMixedReturns256Lt16

#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.quad_at_level
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.triple_strict_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.triple_double_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.not_triple_square_of_straddling
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.triple_pullback_middle
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.triple_eight_sixteen_ge_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.triple_dyadic_sixteen_ge_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.not_triple_c_sixteen_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.not_returns_256_five_to_fifteen
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns256Lt16.returns_256_iff_lt_sixteen
