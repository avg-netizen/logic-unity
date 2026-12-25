import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

/-!
# Row 11 (`MIXED-MINIMA`): Unconditional Full-Band Pullback, `[2, 256)` Tower Barrier `2^(2^2059)`, and Exact `Returns y 2` Classification Below `2^(2^2059)`

Closes the `(a, b)` gap in `GeminiMixedReturnsFourFar` via a single elementary unconditional
left-pullback lemma (`triple_pullback_below_b`): given `Triple a b q` and `Triple i j y` with
`a < i < b < q ≤ j`, conjugating the witness of `Triple a b q` by the witness of `Triple i j y`
at level `y + 1` (where monotonicity `actN (y + 1) u b < actN (y + 1) u q ≤ actN (y + 1) u j = y`
prevents saturation) produces `Triple a x t` with `q < x` and `t ≤ y`.

Combined with gapped Dougherty columns (`GChain` / `GQChain`, extending Dougherty 1993,
Ann. Pure Appl. Logic 65, §2, Lemmas 2–5) and sig-preserving `Returns`-descent, this yields:

1. `triple_pullback_below_b`: `a < i < b < q ≤ j → Triple a b q → Triple i j y → ∃ x t, q < x ∧ t ≤ y ∧ Triple a x t`.
2. `triple_cross_full_band_far` & `returns_cross_full_band_far`: unconditional tower barrier
   `c + tower (C2 (2 ^ (n + 1))) ≤ y` for EVERY `Triple i j y` with `a ≤ i < q ≤ j` and
   EVERY `Returns y r` with `a ≤ r < q < y`.
3. Seed specializations at `q = 256` (`a = 2, b = 4`, bound `2 ^ (2 ^ 2059)`, unconditional):
   - `triple_three_ge_256_far`: `256 ≤ j → Triple 3 j y → 2 ^ (2 ^ 2059) ≤ y`.
   - `triple_cross_256_full_far`: `2 ≤ i < 256 ≤ j → Triple i j y → 2 ^ (2 ^ 2059) ≤ y`.
   - `triple_at_256_full_far`: `2 ≤ i < 256 → Triple i 256 y → 2 ^ (2 ^ 2059) ≤ y`.
   - `returns_below_256_far`: `2 ≤ r < 256 < y → Returns y r → 2 ^ (2 ^ 2059) ≤ y`.
   - `not_returns_below_256_lt_tower`: `2 ≤ r < 256 < y < 2 ^ (2 ^ 2059) → ¬ Returns y r`.
4. Sharpness at `r = 1`: `returns_65536_one : Returns 65536 1` and
   `returns_one_sharp_below_tower : Returns 65536 1 ∧ 256 < 65536 ∧ 65536 < 2 ^ (2 ^ 2059)`.
5. Exact classification below `2 ^ (2 ^ 2059)`:
   `returns_two_iff_lt_tower`: `∀ y < 2 ^ (2 ^ 2059), Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256 RoadMixedMinima RoadMixedLeastSix GeminiWitnessForwardFirstCase

variable {c e a b d d' ε₀ ε n m N : ℕ}

/-! ## Section 1: Elementary Left-Pullback Below `b` (Unconditional) -/

/-- **Unconditional left-pullback below `b`:**
Given `Triple a b q` and any `Triple i j y` with `a < i < b < q ≤ j`, conjugating the witness
of `Triple a b q` by the witness of `Triple i j y` at level `y + 1` yields `Triple a x t`
with `q < x` and `t ≤ y`. -/
theorem triple_pullback_below_b {a b q i j y : ℕ}
    (hab : a < b) (hbq : b < q) (hai : a < i) (hib : i < b) (hqj : q ≤ j)
    (htr_abq : Triple a b q) (htr_ijy : Triple i j y) :
    ∃ x t, q < x ∧ t ≤ y ∧ Triple a x t := by
  have hij : i < j := (hib.trans hbq).trans_le hqj
  have hjy : j < y := by
    have := RealizeTapeGaps.triple hij htr_ijy
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hqN : q < N := hqj.trans_lt hjN
  have hbN : b < N := hbq.trans hqN
  have hiN : i < N := hib.trans hbN
  have haN : a < N := hab.trans hbN
  obtain ⟨w, hws, hwa, hwb⟩ := (triple_iff haN hbN hqN).mp htr_abq
  obtain ⟨u, hus, hui, huj⟩ := (triple_iff hiN hjN hyN).mp htr_ijy
  have huq_le : actN N u q ≤ y := (actN_mono N u hqj).trans_eq huj
  have huq_ltN : actN N u q < N := huq_le.trans_lt hyN
  have hub_ltN : actN N u b < N := (actN_mono N u hbq.le).trans_lt huq_ltN
  have hq_lt_ub : q < actN N u b := by
    have hlt : actN N u i < actN N u b := actN_strict_active hib ((actN_mono N u hib.le).trans_lt hub_ltN)
    rw [hui] at hlt
    exact hqj.trans_lt hlt
  have hua : actN N u a = a := actN_fix (by rw [hus]; exact hai)
  refine ⟨actN N u b, actN N u q, hq_lt_ub, huq_le, ?_⟩
  refine (triple_iff haN hub_ltN huq_ltN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, hua]
  · have h := actN_app N u w a
    rw [hua, hwa] at h
    exact h
  · have h := actN_app N u w b
    rw [hwb] at h
    exact h

/-! ## Section 2: Gapped Dougherty Columns (Lemmas 2–5 with Gaps) -/

/-- `GChain c a n b`: `n` gapped triples from critical index `c`, starting at or above `a`
and ending at or below `b`. -/
inductive GChain (c a : ℕ) : ℕ → ℕ → Prop
  | nil : c < a → GChain c a 0 a
  | raise {n b b' : ℕ} : GChain c a n b → b ≤ b' → GChain c a n b'
  | snoc {n b d : ℕ} : GChain c a n b → b < d → Triple c b d → GChain c a (n + 1) d

private theorem GChain.lt (h : GChain c a n b) : c < a ∧ a ≤ b := by
  induction h with
  | nil l => exact ⟨l, le_rfl⟩
  | raise _ bb' ih => exact ⟨ih.1, ih.2.trans bb'⟩
  | snoc _ l _ ih => exact ⟨ih.1, ih.2.trans l.le⟩

private theorem GChain.append {a' : ℕ} (h : GChain c a n b) (ba' : b ≤ a') (k : GChain c a' m d) :
    GChain c a (n + m) d := by
  induction k with
  | nil _ => exact .raise h ba'
  | raise _ bb' ih => exact .raise ih bb'
  | snoc _ l t ih => exact .snoc ih l t

private theorem GChain.transport {f : LTerm} (h : GChain c a n b) (bN : b < N) (fb : actN N f b < N) :
    GChain (actN N f c) (actN N f a) n (actN N f b) := by
  induction h with
  | nil l => exact .nil (actN_strict_active l ((actN_mono N f l.le).trans_lt fb))
  | @raise n b b' h bb' ih =>
    have fb' : actN N f b < N := (actN_mono N f bb').trans_lt fb
    exact .raise (ih (bb'.trans_lt bN) fb') (actN_mono N f bb')
  | @snoc n b d h l t ih =>
    have fb' : actN N f b < N := (actN_mono N f l.le).trans_lt fb
    exact .snoc (ih (l.trans bN) fb') (actN_strict_active l fb')
      (t.transport (h.lt.1.trans_le h.lt.2) l bN fb)

private theorem GChain.count (h : GChain c a n b) : c + 2 ^ n * (a - c) ≤ b := by
  induction h with
  | nil _ => rw [pow_zero, Nat.one_mul]; omega
  | raise _ bb' ih => exact ih.trans bb'
  | @snoc n b d h l t ih =>
    have g := RealizeTapeGaps.triple (h.lt.1.trans_le h.lt.2) t
    have x : 2 ^ (n + 1) * (a - c) = 2 * (2 ^ n * (a - c)) := by rw [pow_succ]; ring
    rw [x]
    omega

private theorem double_gchain {b₀ : ℕ} (z : Triple c e b₀) (ce : c < e) (eb : e < b₀)
    (h : GChain e b₀ m b) : GChain c e (2 ^ m) b := by
  induction h with
  | nil _ =>
    rw [pow_zero]
    exact .snoc (.nil ce) eb z
  | raise _ bb' ih => exact .raise ih bb'
  | @snoc n b d h l t ih =>
    have lb := h.lt
    obtain ⟨w, s, w₀, w₁⟩ := (triple_iff (N := d + 1) (by omega) (by omega) (by omega)).mp t
    have fc : actN (d + 1) w c = c := actN_fix (by rw [s]; exact ce)
    have tr := ih.transport (N := d + 1) (f := w) (by omega) (by rw [w₁]; omega)
    rw [fc, w₀, w₁] at tr
    have ap := ih.append le_rfl tr
    rw [pow_succ, Nat.mul_two]
    exact ap

private inductive GQChain (c e d₀ : ℕ) : ℕ → ℕ → Prop
  | nil : GQChain c e d₀ 0 d₀
  | raise {n d d' : ℕ} : GQChain c e d₀ n d → d ≤ d' → GQChain c e d₀ n d'
  | snoc {n d d' : ℕ} : GQChain c e d₀ n d → d < d' → Quad c e d d' → GQChain c e d₀ (n + 1) d'

private theorem GQChain.column {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
    (h : GQChain c e d₀ n d) : GChain e d₀ (C2 n) d := by
  induction h with
  | nil => exact .nil ed
  | raise _ dd' ih => exact .raise ih dd'
  | @snoc n d d' h l q ih =>
    obtain ⟨N, w, dN, s, w₀, w₁, w₂⟩ := q
    have col := double_gchain z ce ed ih
    have tr := col.transport (N := N) (f := w) (l.trans dN) (by rw [w₂]; exact dN)
    rw [w₀, w₁, w₂] at tr
    show GChain e d₀ (C2 n + 2 ^ (C2 n)) d'
    exact ih.append le_rfl tr

private theorem GQChain.count {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
    (h : GQChain c e d₀ n d) : c + tower (C2 n) ≤ d := by
  have k := (double_gchain z ce ed (h.column z ce ed)).count
  have x : 2 ^ (2 ^ (C2 n)) ≤ 2 ^ (2 ^ (C2 n)) * (e - c) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.add_le_add_left x c).trans k

private theorem GQChain.append {d₀ d₁ : ℕ} (h : GQChain c e d₀ n d) (dd₁ : d ≤ d₁)
    (k : GQChain c e d₁ m d') : GQChain c e d₀ (n + m) d' := by
  induction k with
  | nil => exact .raise h dd₁
  | raise _ bb' ih => exact .raise ih bb'
  | snoc _ l q ih => exact .snoc ih l q

private theorem GQChain.shift {d₀ : ℕ} {f : LTerm} (h : GQChain c e d₀ n d)
    (fc : actN N f c = c) (fe : actN N f e = e) (dN : d < N) (fd : actN N f d < N) :
    GQChain c e (actN N f d₀) n (actN N f d) := by
  induction h with
  | nil => exact .nil
  | @raise n d d' h dd' ih =>
    have fd' : actN N f d < N := (actN_mono N f dd').trans_lt fd
    exact .raise (ih (dd'.trans_lt dN) fd') (actN_mono N f dd')
  | @snoc n d d' h l q ih =>
    have fd' : actN N f d < N := (actN_mono N f l.le).trans_lt fd
    exact .snoc (ih (l.trans dN) fd') (actN_strict_active l fd')
      (((q.level dN).push fc fe rfl rfl).quad fd)

private theorem gquad_chain (z : Quad c e a ε₀) (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (h : GChain a ε₀ n ε) : GQChain c e a (2 ^ n) ε := by
  induction h with
  | nil _ =>
    rw [pow_zero]
    exact .snoc .nil aε z
  | raise _ bb' ih => exact .raise ih bb'
  | @snoc n b d h l t ih =>
    have lb := h.lt
    obtain ⟨w, s, w₀, w₁⟩ := (triple_iff (N := d + 1) (by omega) (by omega) (by omega)).mp t
    have fc : actN (d + 1) w c = c := actN_fix (by rw [s]; omega)
    have fe : actN (d + 1) w e = e := actN_fix (by rw [s]; omega)
    have tr := ih.shift (N := d + 1) (f := w) fc fe (by omega) (by rw [w₁]; omega)
    rw [w₀, w₁] at tr
    have ap := ih.append le_rfl tr
    rw [pow_succ, Nat.mul_two]
    exact ap

private theorem GChain.column_count (t : Triple c e a) (z : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀) (h : GChain a ε₀ n ε) :
    c + tower (C2 (2 ^ n)) ≤ ε :=
  (gquad_chain z ce ea aε h).count t ce ea

/-! ## Section 3: Full-Band `[a, q)` Crossing and `Returns` Tower Barriers (Unconditional) -/

private theorem le_actN_of_lt {N x : ℕ} {f : LTerm} (hx : x < N) (hfx : actN N f x < N) :
    x ≤ actN N f x := by
  rcases lt_or_ge x (sigN N f) with hlt | hge
  · rw [actN_fix hlt]
  · have hsig : sigN N f < N := hge.trans_lt hx
    have hmoves := actN_moves hsig
    have hgap := finite_gap f hge hfx
    omega

private theorem descend_preserving_sig {q b N : ℕ} (h : Returns q b) (hqN : q < N)
    (f : LTerm) (hbs : b ≤ sigN N f) (hsq : sigN N f < q) (hfq : actN N f q < N) :
    ∃ f', sigN N f' = b ∧ q ≤ actN N f' b ∧ actN N f' q ≤ actN N f q := by
  have haux : ∀ k (f : LTerm), 2 ^ N - evalL N f = k →
      b ≤ sigN N f → sigN N f < q → actN N f q < N →
      ∃ f', sigN N f' = b ∧ q ≤ actN N f' b ∧ actN N f' q ≤ actN N f q := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro f hk hbs' hsq' hfq'
      rcases lt_or_ge (actN N f b) q with hfb | hfb
      · obtain ⟨i₀, j₀, hbi₀, hi₀j₀, hj₀q, hfi₀, hfj₀, htr⟩ := h.cross hqN hsq' hfb
        obtain ⟨g, hgsig, _, hgj₀⟩ :=
          (triple_iff (hi₀j₀.trans (hj₀q.trans hqN)) (hj₀q.trans hqN) hqN).mp htr
        let f₁ := LTerm.dot f g
        have hsig₁ : sigN N f₁ = actN N f i₀ := by rw [sigN_app, hgsig]
        have hbs₁ : b ≤ sigN N f₁ := by
          rw [hsig₁]
          exact hbi₀.trans (le_actN_of_lt (hi₀j₀.trans (hj₀q.trans hqN)) (hfi₀.trans hqN))
        have hsq₁ : sigN N f₁ < q := hsig₁ ▸ hfi₀
        have hfq₁_le : actN N f₁ q ≤ actN N f q := by
          have hm := actN_mono N f₁ hfj₀
          rwa [actN_app, hgj₀] at hm
        have hfq₁ : actN N f₁ q < N := hfq₁_le.trans_lt hfq'
        obtain ⟨fp, fb⟩ := evalL_range N f
        obtain ⟨gp, gb⟩ := evalL_range N g
        have hf_ne : evalL N f ≠ 2 ^ N :=
          mt (sigN_zero f le_rfl).mp (by omega)
        have hlt_eval : evalL N f < evalL N f₁ :=
          (value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb hf_ne)
        have hfb₁ : evalL N f₁ ≤ 2 ^ N := (evalL_range N f₁).2
        have hdec : 2 ^ N - evalL N f₁ < k := by omega
        obtain ⟨f', hf's, hf'b, hf'q⟩ := ih (2 ^ N - evalL N f₁) hdec f₁ rfl hbs₁ hsq₁ hfq₁
        exact ⟨f', hf's, hf'b, hf'q.trans hfq₁_le⟩
      · have hsig_eq : sigN N f = b := by
          by_contra hne
          have hlt : b < sigN N f := lt_of_le_of_ne hbs' (Ne.symm hne)
          have hfix : actN N f b = b := actN_fix hlt
          have hbq : b < q := h.lt
          omega
        exact ⟨f, hsig_eq, hfb, le_rfl⟩
  exact haux (2 ^ N - evalL N f) f rfl hbs hsq hfq

/-- **General full-band `[a, q)` crossing tower barrier (unconditional):**
Given column-4 base data `Triple c e a`, `Quad c e a ε₀`, a gapped chain `GChain a ε₀ n q`,
a return `Returns q b` (`a < b < q`), and `Triple a b q`, **every** triple `Triple i j y`
crossing `q` from the ENTIRE band `a ≤ i < q ≤ j` satisfies
`c + tower (C2 (2 ^ (n + 1))) ≤ y`. -/
theorem triple_cross_full_band_far {q i j y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret : Returns q b) (htr_abq : Triple a b q)
    (hai : a ≤ i) (hiq : i < q) (hqj : q ≤ j) (htr : Triple i j y) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y := by
  rcases eq_or_lt_of_le hai with rfl | hai_lt
  · -- Case 1: `i = a` directly extends `hch`.
    have hjy : j < y := by
      have := RealizeTapeGaps.triple (hiq.trans_le hqj) htr
      omega
    have hch_ext : GChain a ε₀ (n + 1) y := .snoc (.raise hch hqj) hjy htr
    exact hch_ext.column_count t0 z0 ce ea aε
  · rcases lt_or_ge i b with hib | hbi
    · -- Case 2: `a < i < b` pulls back to `Triple a x t` with `q < x` and `t ≤ y`.
      obtain ⟨x, t, hqx, hty, htr_axt⟩ :=
        triple_pullback_below_b hab hbq hai_lt hib hqj htr_abq htr
      have hxt : x < t := by
        have := RealizeTapeGaps.triple ((hab.trans hbq).trans hqx) htr_axt
        omega
      have hch_ext : GChain a ε₀ (n + 1) t := .snoc (.raise hch hqx.le) hxt htr_axt
      exact (hch_ext.column_count t0 z0 ce ea aε).trans hty
    · -- Case 3: `b ≤ i < q` descends via `Returns q b` and pushes `Triple a b q`.
      have hij : i < j := hiq.trans_le hqj
      have hjy : j < y := by
        have := RealizeTapeGaps.triple hij htr
        omega
      let N := y + 1
      have hyN : y < N := Nat.lt_succ_self y
      have hjN : j < N := hjy.trans hyN
      have hqN : q < N := hqj.trans_lt hjN
      have hiN : i < N := hiq.trans hqN
      have hbN : b < N := hbq.trans hqN
      have haN : a < N := hab.trans hbN
      obtain ⟨f, hfsig, _, hfj⟩ := (triple_iff hiN hjN hyN).mp htr
      have hfq_le : actN N f q ≤ y := (actN_mono N f hqj).trans hfj.le
      obtain ⟨f', hf'sig, hf'b, hf'q_le⟩ :=
        descend_preserving_sig hret hqN f (hfsig ▸ hbi) (hfsig ▸ hiq) (hfq_le.trans_lt hyN)
      have hf'q_y : actN N f' q ≤ y := hf'q_le.trans hfq_le
      have hf'q_ltN : actN N f' q < N := hf'q_y.trans_lt hyN
      have hf'b_lt_q : actN N f' b < actN N f' q :=
        actN_strict_active hbq ((actN_mono N f' hbq.le).trans_lt hf'q_ltN)
      have hf'a : actN N f' a = a := actN_fix (hf'sig.symm ▸ hab)
      obtain ⟨v, hvs, hv0, hv1⟩ := (triple_iff haN hbN hqN).mp htr_abq
      have E0 : TripleAt N a b q := ⟨v, hvs, hv0, hv1⟩
      have E1 : TripleAt N a (actN N f' b) (actN N f' q) := E0.push hf'a rfl rfl
      have htr_pushed : Triple a (actN N f' b) (actN N f' q) :=
        E1.triple (hab.trans (hbq.trans_le hf'b)) hf'b_lt_q hf'q_ltN
      have hch_ext : GChain a ε₀ (n + 1) (actN N f' q) :=
        .snoc (.raise hch hf'b) hf'b_lt_q htr_pushed
      exact (hch_ext.column_count t0 z0 ce ea aε).trans hf'q_y

/-- **General full-band `[a, q)` `Returns` tower barrier (unconditional):**
Under the same hypotheses, every `y > q` and every `r` in the ENTIRE band `a ≤ r < q`
with `Returns y r` satisfies `c + tower (C2 (2 ^ (n + 1))) ≤ y`. -/
theorem returns_cross_full_band_far {q r y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret_qb : Returns q b) (htr_abq : Triple a b q)
    (har : a ≤ r) (hrq : r < q) (hqy : q < y) (hret : Returns y r) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y := by
  have haux : ∀ {u y : ℕ}, Returns y u → q < y → a ≤ u → u < q →
      c + tower (C2 (2 ^ (n + 1))) ≤ y := by
    intro u y hr
    induction hr with
    | @last u =>
      intro hy' _ huq
      omega
    | @step u x y hux htr _ ih =>
      intro hy' hau huq
      rcases lt_or_ge x q with hlt | hge
      · exact ih hy' (hau.trans hux.le) hlt
      · exact triple_cross_full_band_far t0 z0 ce ea aε hch hab hbq hret_qb htr_abq hau huq hge htr
  exact haux hret hqy har hrq

/-! ## Section 4: Seed Specializations (`q = 256`), Sharpness at `r = 1`, and Exact `Returns y 2` Below `2^(2^2059)` -/

private theorem base_triple_012 : Triple 0 1 2 := by
  obtain ⟨c0, g0, g1, _, _⟩ := generator_small (N := 9) (by decide)
  exact (triple_iff (N := 9) (by decide) (by decide) (by decide)).mpr ⟨.gen, c0, g0, g1⟩

private theorem base_quad_0124 : Quad 0 1 2 4 := by
  obtain ⟨c0, g0, g1, g2, _⟩ := generator_small (N := 9) (by decide)
  exact ⟨9, .gen, by decide, c0, g0, g1, g2⟩

private theorem gchain_2_4_1_256 : GChain 2 4 1 256 :=
  .snoc (.nil (by decide)) (by decide) RoadStem256.triple_two_four

/-- Exact action of `pairWord 1 (2 ^ k)` on powers of `2` up to `2 ^ k` (unconditional). -/
private theorem pairWord_pow_eq {k : ℕ} (hr : Returns (2 ^ k) 1) :
    ∀ j ≤ k, actN (Width.level (2 ^ k)) (pairWord 1 (2 ^ k)) (2 ^ j) = 2 ^ j * 2 ^ k := by
  have hsq := Width.pair_square (q := 2 ^ k) ⟨k, rfl⟩ hr
  set f := pairWord 1 (2 ^ k)
  set N := Width.level (2 ^ k)
  have hs : sigN N f = 1 := hsq.1
  have h1 : actN N f 1 = 2 ^ k := hsq.2.1
  have hq : actN N f (2 ^ k) = 2 ^ k * 2 ^ k := hsq.2.2
  have h0 : actN N f 0 = 0 := actN_fix (by rw [hs]; decide)
  have hq_lt_N : 2 ^ k * 2 ^ k < N := Nat.lt_succ_self _
  have h2k_lt_N : 2 ^ k < N := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have hstep : ∀ j < k, 2 * actN N f (2 ^ j) ≤ actN N f (2 ^ (j + 1)) := by
    intro j hj
    have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
    have hact_lt : actN N f (2 ^ (j + 1)) < N :=
      (actN_mono N f hpow).trans_lt (hq.trans_lt hq_lt_N)
    have hltN : 2 ^ (j + 1) < N := hpow.trans_lt h2k_lt_N
    have htr := (jump_pow j).transport (Nat.two_pow_pos j)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)) hltN hact_lt
    rw [h0] at htr
    have hpos : 0 < actN N f (2 ^ j) := by
      have hm := actN_mono N f (Nat.one_le_two_pow (n := j))
      rw [h1] at hm
      exact lt_of_lt_of_le (Nat.two_pow_pos k) hm
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  have hlo : ∀ j ≤ k, 2 ^ j * 2 ^ k ≤ actN N f (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [h1]
    | succ j ih =>
      intro hjk
      have h1' := ih (Nat.le_of_succ_le hjk)
      have h2' := hstep j hjk
      have hmul : 2 ^ (j + 1) * 2 ^ k = 2 * (2 ^ j * 2 ^ k) := by rw [pow_succ]; ring
      rw [hmul]
      exact (Nat.mul_le_mul_left 2 h1').trans h2'
  have hup_aux : ∀ d j, j + d ≤ k → 2 ^ d * actN N f (2 ^ j) ≤ actN N f (2 ^ (j + d)) := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      have h1' := ih j (by omega)
      have h2' := hstep (j + d) (by omega)
      have hmul : 2 ^ (d + 1) * actN N f (2 ^ j) = 2 * (2 ^ d * actN N f (2 ^ j)) := by
        rw [pow_succ]; ring
      rw [hmul, show j + (d + 1) = j + d + 1 by omega]
      exact (Nat.mul_le_mul_left 2 h1').trans h2'
  intro j hjk
  have hlo' := hlo j hjk
  have hup' := hup_aux (k - j) j (by omega)
  rw [show j + (k - j) = k by omega, hq] at hup'
  have hfac : 2 ^ (k - j) * (2 ^ j * 2 ^ k) = 2 ^ k * 2 ^ k := by
    rw [← mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hjk]
  rw [← hfac] at hup'
  have hle : actN N f (2 ^ j) ≤ 2 ^ j * 2 ^ k :=
    Nat.le_of_mul_le_mul_left hup' (Nat.two_pow_pos (k - j))
  exact le_antisymm hle hlo'

private theorem triple_two_three_four : Triple 2 3 4 := by
  have hs : Slide 2 (2 ^ 1) := Slide.divides (by decide)
  have h0 : Triple 0 1 2 := by simpa using jump_pow 0
  simpa using hs.triple h0 (by decide) (by decide) (by decide)

private theorem returns_four_two : Returns 4 2 :=
  .step (by decide : 2 < 3) triple_two_three_four .last

private theorem returns_four_one : Returns 4 1 :=
  .step (by decide : 1 < 2) gen_triple returns_four_two

private theorem triple_four_16_256 : Triple 4 16 256 := by
  obtain ⟨_, h4, h16, _⟩ := RoadStem256.top_row
  have heq : RoadStem256.W 65520 = pairWord 4 16 := rfl
  have hsig : sigN 257 (RoadStem256.W 65520) = 4 := by
    rw [heq]
    exact (pair_actions (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr
    ⟨RoadStem256.W 65520, hsig, h4, h16⟩

private theorem seed_256_data :
    Triple 16 64 256 ∧ Triple 64 128 256 ∧ Returns 256 1 ∧ Returns 256 2 ∧ Returns 256 4 := by
  have hr16 : Returns 16 1 := returns_sixteen Four.jump
  have hpow := pairWord_pow_eq (k := 4) hr16
  set f := pairWord 1 16
  set N := Width.level 16
  have h1 : actN N f 1 = 16 := by simpa using hpow 0 (by decide)
  have h4 : actN N f 4 = 64 := by simpa using hpow 2 (by decide)
  have h8 : actN N f 8 = 128 := by simpa using hpow 3 (by decide)
  have h16 : actN N f 16 = 256 := by simpa using hpow 4 (by decide)
  have htr16_64 : Triple 16 64 256 := by
    have t := Four.jump.transport (f := f) (N := N) (by decide) (by decide) (by decide)
      (by rw [h16]; decide)
    rwa [h1, h4, h16] at t
  have htr64_128 : Triple 64 128 256 := by
    have t := Four.jump.square.transport (f := f) (N := N) (by decide) (by decide) (by decide)
      (by rw [h16]; decide)
    rwa [h4, h8, h16] at t
  have hr256_16 : Returns 256 16 :=
    .step (by decide : 16 < 64) htr16_64
      (.step (by decide : 64 < 128) htr64_128 (returns_pow 7).upper)
  have hr256_4 : Returns 256 4 :=
    .step (by decide : 4 < 16) triple_four_16_256 hr256_16
  have hr256_2 : Returns 256 2 :=
    .step (by decide : 2 < 4) RoadStem256.triple_two_four hr256_4
  have hr256_1 : Returns 256 1 :=
    .step (by decide : 1 < 16) jump16 hr256_16
  exact ⟨htr16_64, htr64_128, hr256_1, hr256_2, hr256_4⟩

/-- **Unconditional `Triple 3 j y` barrier at `256` (closing the `i = 3` gap):**
Every `Triple 3 j y` with `256 ≤ j` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_three_ge_256_far {j y : ℕ} (h256j : 256 ≤ j) (htr : Triple 3 j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  have h := triple_cross_full_band_far base_triple_012 base_quad_0124
    (by decide) (by decide) (by decide) gchain_2_4_1_256
    (by decide) (by decide) seed_256_data.2.2.2.2 RoadStem256.triple_two_four
    (by decide : 2 ≤ 3) (by decide : 3 < 256) h256j htr
  have hC2 : C2 (2 ^ (1 + 1)) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at h
  exact h

/-- **Unconditional full-band crossing barrier at `256`:**
Every triple `Triple i j y` with `2 ≤ i < 256 ≤ j` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_cross_256_full_far {i j y : ℕ}
    (h2i : 2 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  have h := triple_cross_full_band_far base_triple_012 base_quad_0124
    (by decide) (by decide) (by decide) gchain_2_4_1_256
    (by decide) (by decide) seed_256_data.2.2.2.2 RoadStem256.triple_two_four
    h2i hi256 h256j htr
  have hC2 : C2 (2 ^ (1 + 1)) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at h
  exact h

/-- For **every** `2 ≤ i < 256` and every `y`, `Triple i 256 y` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_at_256_full_far {i y : ℕ}
    (h2i : 2 ≤ i) (hi256 : i < 256) (htr : Triple i 256 y) :
    2 ^ (2 ^ 2059) ≤ y :=
  triple_cross_256_full_far h2i hi256 le_rfl htr

/-- **Unconditional full-band `Returns y r` tower barrier below `256`:**
For **every** `2 ≤ r < 256` and every `y > 256`, `Returns y r` forces `2 ^ (2 ^ 2059) ≤ y`
(no `Leveled`, no `I3`). -/
theorem returns_below_256_far {r y : ℕ}
    (h2r : 2 ≤ r) (hr256 : r < 256) (hy : 256 < y) (hret : Returns y r) :
    2 ^ (2 ^ 2059) ≤ y := by
  have h := returns_cross_full_band_far base_triple_012 base_quad_0124
    (by decide) (by decide) (by decide) gchain_2_4_1_256
    (by decide) (by decide) seed_256_data.2.2.2.2 RoadStem256.triple_two_four
    h2r hr256 hy hret
  have hC2 : C2 (2 ^ (1 + 1)) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at h
  exact h

/-- **Unconditional refutation of `Returns y r` for all `2 ≤ r < 256` and `256 < y < 2 ^ (2 ^ 2059)`.** -/
theorem not_returns_below_256_lt_tower {r y : ℕ}
    (h2r : 2 ≤ r) (hr256 : r < 256) (hlo : 256 < y) (hhi : y < 2 ^ (2 ^ 2059)) :
    ¬ Returns y r :=
  fun h => (Nat.not_le_of_gt hhi) (returns_below_256_far h2r hr256 hlo h)

/-- **Exact `Returns 65536 1` (unconditional):** witnesses sharpness of the lower endpoint `r = 2`. -/
theorem returns_65536_one : Returns 65536 1 := by
  have hr256 : Returns 256 1 := seed_256_data.2.2.1
  have hpow := pairWord_pow_eq (k := 8) hr256
  set f := pairWord 1 256
  set N := Width.level 256
  have h1 : actN N f 1 = 256 := by simpa using hpow 0 (by decide)
  have h16 : actN N f 16 = 4096 := by simpa using hpow 4 (by decide)
  have h64 : actN N f 64 = 16384 := by simpa using hpow 6 (by decide)
  have h128 : actN N f 128 = 32768 := by simpa using hpow 7 (by decide)
  have h256 : actN N f 256 = 65536 := by simpa using hpow 8 (by decide)
  have htr_256_4096 : Triple 256 4096 65536 := by
    have t := jump16.transport (f := f) (N := N) (by decide) (by decide) (by decide)
      (by rw [h256]; decide)
    rwa [h1, h16, h256] at t
  have htr_4096_16384 : Triple 4096 16384 65536 := by
    have t := seed_256_data.1.transport (f := f) (N := N) (by decide) (by decide) (by decide)
      (by rw [h256]; decide)
    rwa [h16, h64, h256] at t
  have htr_16384_32768 : Triple 16384 32768 65536 := by
    have t := seed_256_data.2.1.transport (f := f) (N := N) (by decide) (by decide) (by decide)
      (by rw [h256]; decide)
    rwa [h64, h128, h256] at t
  have htr_1_256 : Triple 1 256 65536 := square_jump ⟨8, rfl⟩ hr256
  have hr_32768 : Returns 65536 32768 := by simpa using (returns_pow 15).upper
  exact .step (by decide : 1 < 256) htr_1_256
    (.step (by decide : 256 < 4096) htr_256_4096
      (.step (by decide : 4096 < 16384) htr_4096_16384
        (.step (by decide : 16384 < 32768) htr_16384_32768 hr_32768)))

/-- **Sharpness at `r = 1`:** `Returns 65536 1` holds strictly between `256` and `2 ^ (2 ^ 2059)`. -/
theorem returns_one_sharp_below_tower :
    Returns 65536 1 ∧ 256 < 65536 ∧ 65536 < 2 ^ (2 ^ 2059) := by
  refine ⟨returns_65536_one, by decide, ?_⟩
  have h16 : 16 < 2 ^ 2059 :=
    lt_of_eq_of_lt (show (16 : ℕ) = 2 ^ 4 by decide)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 4 < 2059 by decide))
  exact lt_of_eq_of_lt (show (65536 : ℕ) = 2 ^ 16 by decide)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h16)

private theorem returns_square_barrier {n c y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqy : 2 ^ n < y) (hy : Returns y c) :
    2 ^ n * 2 ^ n ≤ y := by
  induction hy with
  | last => omega
  | @step c x y hcx htr hrest ih =>
    rcases lt_or_ge x (2 ^ n) with hx | hx
    · exact ih (hc0.trans hcx) hx hqy
    · let N := y + 1
      have hyN : y < N := Nat.lt_succ_self y
      have hxN : x < N := hrest.lt.trans hyN
      have hcN : c < N := hcx.trans hxN
      obtain ⟨w, hws, _, hwx⟩ := (triple_iff hcN hxN hyN).mp htr
      have hw0 : actN N w 0 = 0 := actN_fix (by omega)
      have hwq_le : actN N w (2 ^ n) ≤ y := (actN_mono N w hx).trans_eq hwx
      have hsq := (Slide.zero (2 ^ n)).square hq w
        (by rw [Nat.zero_add, hws]; exact hcq)
        (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
        (by rw [Nat.zero_add]; exact hwq_le.trans_lt hyN)
      rw [Nat.zero_add, Nat.zero_add] at hsq
      exact hsq.trans hwq_le

private theorem triple_strict_square_barrier {n c x y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqx : 2 ^ n < x) (htr : Triple c x y) :
    2 ^ n * 2 ^ n < y := by
  have hcx : c < x := hcq.trans hqx
  have hxy : x < y := by
    have := RealizeTapeGaps.triple hcx htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hxN : x < N := hxy.trans hyN
  have hcN : c < N := hcx.trans hxN
  obtain ⟨w, hws, _, hwx⟩ := (triple_iff hcN hxN hyN).mp htr
  have hw0 : actN N w 0 = 0 := actN_fix (by omega)
  have hwq_lt_y : actN N w (2 ^ n) < y := by
    rw [← hwx]
    exact actN_strict_active hqx ((actN_mono N w hqx.le).trans_lt (hwx ▸ hyN))
  have hsq := (Slide.zero (2 ^ n)).square hq w
    (by rw [Nat.zero_add, hws]; exact hcq)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add]; exact hwq_lt_y.trans hyN)
  rw [Nat.zero_add, Nat.zero_add] at hsq
  exact lt_of_le_of_lt hsq hwq_lt_y

private theorem triple_compose_left {c i e t : ℕ}
    (hci : c < i) (hie : i < e)
    (h1 : Triple c i e) (h2 : Triple i e t) : Triple c e t := by
  have het : e < t := by
    have := RealizeTapeGaps.triple hie h2
    omega
  let N := t + 1
  have htN : t < N := Nat.lt_succ_self t
  have heN : e < N := het.trans htN
  have hiN : i < N := hie.trans heN
  have hcN : c < N := hci.trans hiN
  obtain ⟨w, hws, hwc, hwi⟩ := (triple_iff hcN hiN heN).mp h1
  obtain ⟨u, hus, hui, hue⟩ := (triple_iff hiN heN htN).mp h2
  have huc : actN N u c = c := actN_fix (by rw [hus]; exact hci)
  refine (triple_iff hcN heN htN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, huc]
  · have h := actN_app N u w c
    rw [huc, hwc, hui] at h
    exact h
  · have h := actN_app N u w i
    rw [hui, hwi, hue] at h
    exact h

private theorem not_returns_16_two : ¬ Returns 16 2 := by
  intro h
  have haux : ∀ {a y : ℕ}, Returns y a → y = 16 → 2 ≤ a → a < 4 → False := by
    intro a y hr
    induction hr with
    | last => intro hy _ ha4; omega
    | @step a x y hax htr _ ih =>
      intro hy ha2 ha4
      subst hy
      rcases lt_trichotomy x 4 with hlt | rfl | hgt
      · exact ih rfl (ha2.trans hax.le) hlt
      · rcases show a = 2 ∨ a = 3 by omega with rfl | rfl
        · have := RoadMixedMinima.triple_256 htr
          omega
        · have := RoadMixedMinima.triple_256
            (triple_compose_left (by decide) (by decide) triple_two_three_four htr)
          omega
      · have := triple_strict_square_barrier (n := 2) returns_four_one (by omega) ha4 hgt htr
        omega
  exact haux h rfl le_rfl (by decide)

/-- **Exact classification of `Returns y 2` below `2 ^ (2 ^ 2059)` (unconditional):**
for every `y < 2 ^ (2 ^ 2059)`, `Returns y 2` holds if and only if `y ∈ {3, 4, 256}`. -/
theorem returns_two_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases (show y = 3 ∨ y = 4 ∨ (4 < y ∧ y < 16) ∨ y = 16 ∨ (16 < y ∧ y < 256) ∨
        y = 256 ∨ 256 < y by clear hy; omega) with
      rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | h256
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have := returns_square_barrier (n := 2) returns_four_one (by decide) (by decide) h1 h
      clear hy; omega
    · exact (not_returns_16_two h).elim
    · exfalso
      have := returns_square_barrier (n := 4)
        (returns_sixteen Four.jump) (by decide) (by decide) h1 h
      clear hy; omega
    · exact Or.inr (Or.inr rfl)
    · exact (not_returns_below_256_lt_tower (by decide) (by decide) h256 hy h).elim
  · rintro (rfl | rfl | rfl)
    · exact .last
    · exact returns_four_two
    · exact seed_256_data.2.2.2.1

end LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_pullback_below_b
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_cross_full_band_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_cross_full_band_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_three_ge_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_cross_256_full_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.triple_at_256_full_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_below_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.not_returns_below_256_lt_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_65536_one
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_one_sharp_below_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar.returns_two_iff_lt_tower
