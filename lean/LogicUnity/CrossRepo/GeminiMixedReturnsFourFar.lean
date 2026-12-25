import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

/-!
# Row 11 (`MIXED-MINIMA`): Gapped Dougherty Columns and Unconditional `2^(2^2059)` Lower Bound on `Returns y 4` and Crossings of `256`

Extends Dougherty's column lemmas (Lemmas 2–5 of *Critical points in an algebra of elementary
embeddings*, Ann. Pure Appl. Logic 65 (1993), §2; formalized without gaps in
`RoadMixedMinimaResidualColumns.lean`) to **gapped chains** (`GChain` and `GQChain`, allowing
arbitrary monotone jumps `b ≤ b'` between consecutive triples or quads).

Combined with sig-preserving `Returns`-descent (from `Returns.cross`), this yields a general
unconditional tower barrier for any triple or `Returns` chain crossing a return point `q`, and
specializes at the seed stem `0 ↦ 1 ↦ 2 ↦ 4 ↦ 256` to push the `65536 < y` barrier of
`GeminiMixedReturns65536` all the way to the `four_far` bound `2 ^ (2 ^ 2059)`, with **no**
`Leveled` or `I3` hypothesis:

1. `triple_two_ge_256_far`: `256 ≤ x → Triple 2 x t → 2 ^ (2 ^ 2059) ≤ t`.
2. `triple_cross_256_far`: `4 ≤ i → i < 256 → 256 ≤ j → Triple i j y → 2 ^ (2 ^ 2059) ≤ y`.
3. `triple_at_256_far`: `4 ≤ i → i < 256 → Triple i 256 y → 2 ^ (2 ^ 2059) ≤ y`.
4. `returns_four_far`: `256 < y → Returns y 4 → 2 ^ (2 ^ 2059) ≤ y`.
5. `not_returns_four_lt_tower`: `256 < y → y < 2 ^ (2 ^ 2059) → ¬ Returns y 4`.

**Honest scope:** Settles the lower bound `2 ^ (2 ^ 2059) ≤ y` for every `Returns y 4` with
`y > 256` and every triple crossing `256` from `[4, 255]` unconditionally. Does not decide
whether `Returns y 4` holds for some `y ≥ 2 ^ (2 ^ 2059)`, and does not decide Row 11 overall
(`∃ ys, Least BOGainLimit.gainLimit ys`).
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsFourFar

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadMixedMinima RoadMixedLeastSix GeminiWitnessForwardFirstCase

variable {c e a b d d' ε₀ ε n m N : ℕ}

/-! ## Section 1: Gapped Dougherty Columns (Lemmas 2–5 with Gaps) -/

/-- `GChain c a n b`: `n` gapped triples from critical index `c`, starting at or above `a`
and ending at or below `b`. -/
inductive GChain (c a : ℕ) : ℕ → ℕ → Prop
  | nil : c < a → GChain c a 0 a
  | raise {n b b' : ℕ} : GChain c a n b → b ≤ b' → GChain c a n b'
  | snoc {n b d : ℕ} : GChain c a n b → b < d → Triple c b d → GChain c a (n + 1) d

theorem GChain.lt (h : GChain c a n b) : c < a ∧ a ≤ b := by
  induction h with
  | nil l => exact ⟨l, le_rfl⟩
  | raise _ bb' ih => exact ⟨ih.1, ih.2.trans bb'⟩
  | snoc _ l _ ih => exact ⟨ih.1, ih.2.trans l.le⟩

theorem GChain.append {a' : ℕ} (h : GChain c a n b) (ba' : b ≤ a') (k : GChain c a' m d) :
    GChain c a (n + m) d := by
  induction k with
  | nil _ => exact .raise h ba'
  | raise _ bb' ih => exact .raise ih bb'
  | snoc _ l t ih => exact .snoc ih l t

theorem GChain.transport {f : LTerm} (h : GChain c a n b) (bN : b < N) (fb : actN N f b < N) :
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

/-- Gapped Dougherty Lemma 2. -/
theorem GChain.count (h : GChain c a n b) : c + 2 ^ n * (a - c) ≤ b := by
  induction h with
  | nil _ => rw [pow_zero, Nat.one_mul]; omega
  | raise _ bb' ih => exact ih.trans bb'
  | @snoc n b d h l t ih =>
    have g := RealizeTapeGaps.triple (h.lt.1.trans_le h.lt.2) t
    have x : 2 ^ (n + 1) * (a - c) = 2 * (2 ^ n * (a - c)) := by rw [pow_succ]; ring
    rw [x]
    omega

/-- Gapped Dougherty Lemma 3: `m` gapped triples from `e` above a triple `c ↦ e ↦ b₀` yield
`2 ^ m` gapped triples from `c` ending at or below the same bound. -/
theorem double_gchain {b₀ : ℕ} (z : Triple c e b₀) (ce : c < e) (eb : e < b₀)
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

/-- `GQChain c e d₀ n d`: `n` gapped column-3 words `c ↦ e ↦ p ↦ p'` starting at or above `d₀`
and ending at or below `d`. -/
inductive GQChain (c e d₀ : ℕ) : ℕ → ℕ → Prop
  | nil : GQChain c e d₀ 0 d₀
  | raise {n d d' : ℕ} : GQChain c e d₀ n d → d ≤ d' → GQChain c e d₀ n d'
  | snoc {n d d' : ℕ} : GQChain c e d₀ n d → d < d' → Quad c e d d' → GQChain c e d₀ (n + 1) d'

/-- Gapped Dougherty Lemma 4. -/
theorem GQChain.column {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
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

/-- Gapped column-3 counting bound. -/
theorem GQChain.count {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
    (h : GQChain c e d₀ n d) : c + tower (C2 n) ≤ d := by
  have k := (double_gchain z ce ed (h.column z ce ed)).count
  have x : 2 ^ (2 ^ (C2 n)) ≤ 2 ^ (2 ^ (C2 n)) * (e - c) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.add_le_add_left x c).trans k

theorem GQChain.append {d₀ d₁ : ℕ} (h : GQChain c e d₀ n d) (dd₁ : d ≤ d₁)
    (k : GQChain c e d₁ m d') : GQChain c e d₀ (n + m) d' := by
  induction k with
  | nil => exact .raise h dd₁
  | raise _ bb' ih => exact .raise ih bb'
  | snoc _ l q ih => exact .snoc ih l q

theorem GQChain.shift {d₀ : ℕ} {f : LTerm} (h : GQChain c e d₀ n d)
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

/-- Gapped Dougherty Lemma 5: `n` gapped triples from `a` starting at or above `ε₀` above a quad
`c ↦ e ↦ a ↦ ε₀` yield `2 ^ n` gapped quads from `c ↦ e` starting at or above `a`. -/
theorem gquad_chain (z : Quad c e a ε₀) (ce : c < e) (ea : e < a) (aε : a < ε₀)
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

/-- Gapped column-4 counting bound: `n` gapped triples from `a` starting at or above `ε₀` above
`c ↦ e ↦ a` and `c ↦ e ↦ a ↦ ε₀` put their endpoint at or above `c + 2 ^ (2 ^ (C2 (2 ^ n)))`. -/
theorem GChain.column_count (t : Triple c e a) (z : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀) (h : GChain a ε₀ n ε) :
    c + tower (C2 (2 ^ n)) ≤ ε :=
  (gquad_chain z ce ea aε h).count t ce ea

/-! ## Section 2: General Crossing and `Returns` Tower Barrier -/

private theorem le_actN_of_lt {N x : ℕ} {f : LTerm} (hx : x < N) (hfx : actN N f x < N) :
    x ≤ actN N f x := by
  rcases lt_or_ge x (sigN N f) with hlt | hge
  · rw [actN_fix hlt]
  · have hsig : sigN N f < N := hge.trans_lt hx
    have hmoves := actN_moves hsig
    have hgap := finite_gap f hge hfx
    omega

/-- Sig-preserving `Returns`-descent (unconditional). -/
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

/-- **General gapped crossing tower barrier (unconditional):**
Given column-4 base data `Triple c e a`, `Quad c e a ε₀`, a gapped chain `GChain a ε₀ n q`,
a return `Returns q b` (`a < b < q`), and `Triple a b q`, **every** triple `Triple i j y`
crossing `q` from `b ≤ i < q ≤ j` satisfies `c + tower (C2 (2 ^ (n + 1))) ≤ y`. -/
theorem triple_cross_column_far {q i j y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret : Returns q b) (htr_abq : Triple a b q)
    (hbi : b ≤ i) (hiq : i < q) (hqj : q ≤ j) (htr : Triple i j y) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y := by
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

/-- **General `Returns` tower barrier (unconditional):**
Under the same column-4 hypotheses, every `y > q` with `Returns y b` satisfies
`c + tower (C2 (2 ^ (n + 1))) ≤ y`. -/
theorem returns_cross_column_far {q y : ℕ}
    (t0 : Triple c e a) (z0 : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (hch : GChain a ε₀ n q)
    (hab : a < b) (hbq : b < q) (hret_qb : Returns q b) (htr_abq : Triple a b q)
    (hqy : q < y) (hret : Returns y b) :
    c + tower (C2 (2 ^ (n + 1))) ≤ y := by
  have haux : ∀ {u y : ℕ}, Returns y u → q < y → b ≤ u → u < q →
      c + tower (C2 (2 ^ (n + 1))) ≤ y := by
    intro u y hr
    induction hr with
    | @last u =>
      intro hy' _ huq
      omega
    | @step u x y hux htr _ ih =>
      intro hy' hbu huq
      rcases lt_or_ge x q with hlt | hge
      · exact ih hy' (hbu.trans hux.le) hlt
      · exact triple_cross_column_far t0 z0 ce ea aε hch hab hbq hret_qb htr_abq hbu huq hge htr
  exact haux hret hqy le_rfl hbq

/-! ## Section 3: Unconditional Seed Specializations (`q = 256, b = 4`, Bound `2 ^ (2 ^ 2059)`) -/

private theorem base_triple_012 : Triple 0 1 2 := by
  obtain ⟨c0, g0, g1, _, _⟩ := generator_small (N := 9) (by decide)
  exact (triple_iff (N := 9) (by decide) (by decide) (by decide)).mpr ⟨.gen, c0, g0, g1⟩

private theorem base_quad_0124 : Quad 0 1 2 4 := by
  obtain ⟨c0, g0, g1, g2, _⟩ := generator_small (N := 9) (by decide)
  exact ⟨9, .gen, by decide, c0, g0, g1, g2⟩

private theorem gchain_2_4_1_256 : GChain 2 4 1 256 :=
  .snoc (.nil (by decide)) (by decide) RoadStem256.triple_two_four

/-- **Unconditional gapped `Triple 2 x t` barrier:**
Every `Triple 2 x t` with `256 ≤ x` satisfies `2 ^ (2 ^ 2059) ≤ t`. -/
theorem triple_two_ge_256_far {x t : ℕ} (hx : 256 ≤ x) (htr : Triple 2 x t) :
    2 ^ (2 ^ 2059) ≤ t := by
  have hxt : x < t := by
    have := RealizeTapeGaps.triple (by omega : 2 < x) htr
    omega
  have hch : GChain 2 4 2 t := .snoc (.raise gchain_2_4_1_256 hx) hxt htr
  have hcnt := hch.column_count base_triple_012 base_quad_0124 (by decide) (by decide) (by decide)
  have hC2 : C2 (2 ^ 2) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at hcnt
  exact hcnt

/-- Exact `Returns 256 4` (unconditional). -/
theorem returns_256_four : Returns 256 4 := by
  have hr16 : Returns 16 1 := returns_sixteen (square_jump ⟨2, rfl⟩ returns_four)
  have hsq := Width.pair_square (q := 16) ⟨4, rfl⟩ hr16
  set f := pairWord 1 16
  set N := Width.level 16
  have hs : sigN N f = 1 := hsq.1
  have h1 : actN N f 1 = 16 := hsq.2.1
  have h16 : actN N f 16 = 256 := hsq.2.2
  have h0 : actN N f 0 = 0 := actN_fix (by rw [hs]; decide)
  have hstep : ∀ j < 4, 2 * actN N f (2 ^ j) ≤ actN N f (2 ^ (j + 1)) := by
    intro j hj
    have hpow : 2 ^ (j + 1) ≤ 16 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
      simpa using this
    have hact_lt : actN N f (2 ^ (j + 1)) < N :=
      (actN_mono N f hpow).trans_lt (h16.trans_lt (by decide : 256 < N))
    have hltN : 2 ^ (j + 1) < N := hpow.trans_lt (by decide : 16 < N)
    have htr := (jump_pow j).transport (Nat.two_pow_pos j)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)) hltN hact_lt
    rw [h0] at htr
    have hpos : 0 < actN N f (2 ^ j) := by
      have := actN_mono N f (Nat.one_le_two_pow (n := j))
      rw [h1] at this
      omega
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  have s0 := hstep 0 (by decide)
  have s1 := hstep 1 (by decide)
  have s2 := hstep 2 (by decide)
  have s3 := hstep 3 (by decide)
  have hN257 : N = 257 := rfl
  rw [hN257] at s0 s1 s2 s3 h1 h16
  norm_num at s0 s1 s2 s3
  rw [h1] at s0
  rw [h16] at s3
  have h4 : actN N f 4 = 64 := by rw [hN257]; omega
  have h8 : actN N f 8 = 128 := by rw [hN257]; omega
  rw [← hN257] at h1 h16
  have ht1 : Triple 1 4 16 := square_jump ⟨2, rfl⟩ returns_four
  have ht2 : Triple 4 8 16 := Four.jump.square
  have htr16_64 : Triple 16 64 256 := by
    have t := ht1.transport (by decide) (by decide) (by decide : 16 < N)
      (by rw [h16]; decide)
    rwa [h1, h4, h16] at t
  have htr64_128 : Triple 64 128 256 := by
    have t := ht2.transport (by decide) (by decide) (by decide : 16 < N)
      (by rw [h16]; decide)
    rwa [h4, h8, h16] at t
  have hr256_16 : Returns 256 16 :=
    .step (by decide : 16 < 64) htr16_64
      (.step (by decide : 64 < 128) htr64_128 (returns_pow 7).upper)
  exact .step (by decide : 4 < 16) triple_4_16_256 hr256_16

/-- **Unconditional crossing barrier at `256`:**
Every triple `Triple i j y` with `4 ≤ i < 256 ≤ j` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_cross_256_far {i j y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  have h := triple_cross_column_far base_triple_012 base_quad_0124
    (by decide) (by decide) (by decide) gchain_2_4_1_256
    (by decide) (by decide) returns_256_four RoadStem256.triple_two_four
    h4i hi256 h256j htr
  have hC2 : C2 (2 ^ (1 + 1)) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at h
  exact h

/-- For **every** `4 ≤ i < 256` and every `y`, `Triple i 256 y` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_at_256_far {i y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (htr : Triple i 256 y) :
    2 ^ (2 ^ 2059) ≤ y :=
  triple_cross_256_far h4i hi256 le_rfl htr

/-- **Unconditional `Returns y 4` tower barrier:**
Every `y > 256` with `Returns y 4` satisfies `2 ^ (2 ^ 2059) ≤ y` (no `Leveled`, no `I3`). -/
theorem returns_four_far {y : ℕ} (hy : 256 < y) (hret : Returns y 4) :
    2 ^ (2 ^ 2059) ≤ y := by
  have h := returns_cross_column_far base_triple_012 base_quad_0124
    (by decide) (by decide) (by decide) gchain_2_4_1_256
    (by decide) (by decide) returns_256_four RoadStem256.triple_two_four
    hy hret
  have hC2 : C2 (2 ^ (1 + 1)) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at h
  exact h

/-- **Unconditional refutation of `Returns y 4` on the entire interval `(256, 2 ^ (2 ^ 2059))`.** -/
theorem not_returns_four_lt_tower {y : ℕ} (hlo : 256 < y) (hhi : y < 2 ^ (2 ^ 2059)) :
    ¬ Returns y 4 :=
  fun h => (Nat.not_le_of_gt hhi) (returns_four_far hlo h)

end LogicUnity.CrossRepo.GeminiMixedReturnsFourFar

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GChain.count
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.double_gchain
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GQChain.column
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.gquad_chain
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.GChain.column_count
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_cross_column_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_cross_column_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_two_ge_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_256_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_cross_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.triple_at_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.returns_four_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourFar.not_returns_four_lt_tower
