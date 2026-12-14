import LogicUnity.CrossRepo.RnCorrespondenceCap

/-!
# LogicUnity.CrossRepo.RnTopPoint

The top-point form of a level-2 bridge B5 (Qi's patterns ↔ Carlson's `R₂`), tested at the
two targeted patterns `p_ep·N(0)` (Qi rank `ε₀+1`) and `p_ep·N(3)` (Qi rank `ε₀·ω`).
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-TOPPOINT-draft.md`.

Two general Σ₁-reflection laws, valid in every `Rₙ` with `n ≥ 2` (pure or additive):

* `pair_cap_rel` — the Σ₁ pair cap with a parameter: if `a ≤₁ v` and a `<₂`-pair lies in
  `(x, v)` for some `x < a`, then a `<₂`-pair lies in `(x, a)`. So a point that is
  `≤₁`-below a point lying above a `<₂`-pair with source `≥` it is a limit of `<₂`-pairs.
* `target_cap` — Wilken 2012 Lemma 7.2(2), generalized from `b+1` to any `v > b`: if
  `β <₂ b` and `b ≤₁ v` with `v > b`, then `β` has `<₂`-successors cofinally below `b`.

Then, with the literature facts about pure `R₂` below `ε₀·ω²·…` taken as explicit hypotheses
(`LeastPair`, `PairsBelow`, `PairsFrom`, and three named relations), the least tops of the
images of `p_ep`, `p_ep·N(0)`, `p_ep·N(3)` and of the children forest of `p_ep·N(3)`:

* `K` (image of `p_ep`, rank `ε₀`):          least top `ε₀·(ω+1)`        (`K_leastTop`)
* `K0` (image of `p_ep·N(0)`, rank `ε₀+1`):  least top `ε₀·(ω+1)+1`      (`K0_leastTop`)
* `A1` (image of `p_ep·N(3)`, rank `ε₀·ω`):  least top `ε₀·(ω²+ω+1)+1`   (`A1_leastTop`)
* `F` (children forest of `p_ep·N(3)`, rank `ε₀+1`): least top `ε₀·(ω+1)+1` (`F_leastTop`)

and the exactness of the witnessing realizations at the top point (`K0_exact`, `A1_exact`).
`theoremD_top_law_fails`: Theorem D's top law "top of a tree of rank `ω^γ` = `ω^γ` + top of
its children forest" fails at `γ = ε₀+1`: it predicts `ε₀·(ω·2+1)+1`, the truth is
`ε₀·(ω²+ω+1)+1`. The order of the four tops agrees with the order of the Qi ranks.
-/

namespace LogicUnity.CrossRepo.RnTopPoint

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap

/-! ### 1. Two Σ₁ reflection laws -/

/-- `∃ y z, y ≤₂ z ∧ y < z ∧ x < y` with the parameter `x` at index 2 under a block of two. -/
def relPairMatrix : Matrix := .neg (.conj (.conj (.row 2 0 1) (.neg (.le 1 0))) (.neg (.le 0 2)))

theorem relPairMatrix_inScope : relPairMatrix.inScope ([2].sum + 1) := by
  simp [relPairMatrix, Matrix.inScope]

theorem sigma_relPair_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (h2 : allowed 2)
    (bound : Ord) (v : ℕ → Ord) :
    sigma rows allowed additive bound relPairMatrix [2] v ↔
      ∃ p q, p < bound ∧ q < bound ∧ v 0 < p ∧ p < q ∧ rows 2 p q := by
  constructor
  · rintro ⟨w, hw, hn⟩
    simp only [sigma, relPairMatrix, Matrix.eval, not_not, not_le] at hn
    refine ⟨w ⟨0, by decide⟩, w ⟨1, by decide⟩, hw _, hw _, ?_, ?_, ?_⟩
    · simpa using hn.2
    · simpa using hn.1.2
    · simpa using hn.1.1.2
  · rintro ⟨p, q, hp, hq, hxp, hpq, h⟩
    refine ⟨fun i => if i.1 = 0 then p else q, fun i => ?_, ?_⟩
    · by_cases hi : i.1 = 0 <;> simp [hi, hp, hq]
    · simp only [sigma, relPairMatrix, Matrix.eval, not_not, not_le]
      exact ⟨⟨⟨h2, by simpa using h⟩, by simpa using hpq⟩, by simpa using hxp⟩

/-- **Σ₁ pair cap with a parameter.** If `a ≤₁ v`, `x < a`, and a `<₂`-pair lies in `(x, v)`,
then a `<₂`-pair lies in `(x, a)`. -/
theorem pair_cap_rel {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a v x p q : Ord} (hav : rows 1 a v) (hxa : x < a) (hxp : x < p) (hpq : p < q) (hqv : q < v)
    (h : rows 2 p q) :
    ∃ p' q', x < p' ∧ p' < q' ∧ q' < a ∧ rows 2 p' q' := by
  have key := ((hR.2 1 one_pos h1 a v).1 hav).2 [2] (by simp) 1 relPairMatrix
    relPairMatrix_inScope (fun _ => x) (fun _ _ => hxa)
  have hv : sigma rows allowed additive v relPairMatrix [2] (fun _ => x) :=
    (sigma_relPair_iff rows allowed additive h2 v _).2 ⟨p, q, hpq.trans hqv, hqv, hxp, hpq, h⟩
  obtain ⟨p', q', _, hq', hxp', hpq', h'⟩ :=
    (sigma_relPair_iff rows allowed additive h2 a _).1 (key.2 hv)
  exact ⟨p', q', hxp', hpq', hq', h'⟩

/-- `∃ y, β ≤₂ y ∧ δ < y`, with parameters `β` (index 1) and `δ` (index 2) under a block of one. -/
def succMatrix : Matrix := .neg (.conj (.row 2 1 0) (.neg (.le 0 2)))

theorem succMatrix_inScope : succMatrix.inScope ([1].sum + 2) := by
  simp [succMatrix, Matrix.inScope]

theorem sigma_succ_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (h2 : allowed 2)
    (bound : Ord) (v : ℕ → Ord) :
    sigma rows allowed additive bound succMatrix [1] v ↔
      ∃ y, y < bound ∧ v 1 < y ∧ rows 2 (v 0) y := by
  constructor
  · rintro ⟨w, hw, hn⟩
    simp only [sigma, succMatrix, Matrix.eval, not_not, not_le] at hn
    refine ⟨w ⟨0, by decide⟩, hw _, ?_, ?_⟩
    · simpa using hn.2
    · simpa using hn.1.2
  · rintro ⟨y, hy, hδy, h⟩
    refine ⟨fun _ => y, fun _ => hy, ?_⟩
    simp only [sigma, succMatrix, Matrix.eval, not_not, not_le]
    exact ⟨⟨h2, by simpa using h⟩, by simpa using hδy⟩

/-- **Target cap** (Wilken 2012, Lemma 7.2(2), with `b+1` generalized to any `v > b`).
If `β <₂ b` and `b ≤₁ v` with `b < v`, then above every `δ ∈ [β, b)` there is a
`<₂`-successor of `β` below `b`. -/
theorem target_cap {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {β b v δ : Ord} (hβb : β < b) (hδb : δ < b) (h : rows 2 β b) (hbv : rows 1 b v)
    (hb : b < v) :
    ∃ y, δ < y ∧ y < b ∧ rows 2 β y := by
  let par : ℕ → Ord := fun i => if i = 0 then β else δ
  have hpar : ∀ i < 2, par i < b := by
    intro i hi
    by_cases h0 : i = 0
    · simp [par, h0, hβb]
    · simp [par, h0, hδb]
  have key := ((hR.2 1 one_pos h1 b v).1 hbv).2 [1] (by simp) 2 succMatrix
    succMatrix_inScope par hpar
  have hv : sigma rows allowed additive v succMatrix [1] par :=
    (sigma_succ_iff rows allowed additive h2 v par).2 ⟨b, hb, by simpa [par] using hδb,
      by simpa [par] using h⟩
  obtain ⟨y, hy, hδy, hβy⟩ := (sigma_succ_iff rows allowed additive h2 b par).1 (key.2 hv)
  exact ⟨y, by simpa [par] using hδy, hy, by simpa [par] using hβy⟩

/-- **Roots over pairs are limits of pairs** (any `Rₙ`, `n ≥ 2`, no literature input). If
`r ≤₁ t` and a `<₂`-pair with source `≥ r` lies below `t`, then above every `x < r` there is a
`<₂`-pair below `r`. -/
theorem root_limit_of_pairs {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {r c b t : Ord} (hrt : rows 1 r t) (hrc : r ≤ c) (hcb : c < b) (hbt : b < t)
    (h : rows 2 c b) {x : Ord} (hx : x < r) :
    ∃ p q, x < p ∧ p < q ∧ q < r ∧ rows 2 p q :=
  pair_cap_rel hR h1 h2 hrt hx (hx.trans_le hrc) hcb hbt h

/-! ### 2. The ordinals -/

/-- `ε₀`. -/
noncomputable abbrev e : Ord := veblen 1 0
/-- `ε₀·ω = ω^(ε₀+1)`, the least `<₂`-source. -/
noncomputable abbrev w : Ord := e * ω

theorem e_pos : 0 < e := veblen_pos

theorem w_pos : 0 < w := mul_pos e_pos omega0_pos

theorem e_lt_w : e < w := by
  have := (mul_lt_mul_iff_right₀ e_pos).2 one_lt_omega0
  simpa [w] using this

theorem w_eq_opow : w = ω ^ (e + 1) := eps0_opow_succ.symm

theorem wω_eq_opow : w * ω = ω ^ (e + 2) := by
  rw [w_eq_opow, ← opow_succ, Order.succ_eq_add_one, add_assoc]; norm_num

theorem w_lt_wω : w < w * ω := by
  have := (mul_lt_mul_iff_right₀ w_pos).2 one_lt_omega0
  simpa using this

/-- `ε₀·(ω+1)+1 < ε₀·ω²`, and every ordinal built from `w`, `e`, `1` by addition below `w·ω`
stays below it (`w·ω = ω^(ε₀+2)` is additively principal). -/
theorem add_lt_wω {a b : Ord} (ha : a < w * ω) (hb : b < w * ω) : a + b < w * ω := by
  rw [wω_eq_opow] at *
  exact isPrincipal_add_omega0_opow _ ha hb

theorem one_lt_wω : (1 : Ord) < w * ω :=
  lt_of_le_of_lt (by simpa using (Order.one_le_iff_pos.2 e_pos)) (e_lt_w.trans w_lt_wω)

/-- **Gap below `ε₀·ω²`.** For `0 < α < ε₀·ω²` there is `x < α` such that every multiple
`w·(k+1)` above `x` has `w·(k+1) + e ≥ α`. -/
theorem gap {α : Ord} (h0 : 0 < α) (hα : α < w * ω) :
    ∃ x < α, ∀ k : ℕ, x < w * ((k : Ord) + 1) → α ≤ w * ((k : Ord) + 1) + e := by
  have hex : ∃ n : ℕ, α < w * (n : Ord) := by
    obtain ⟨c, hc, hαc⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hα
    obtain ⟨n, rfl⟩ := lt_omega0.1 hc
    exact ⟨n, hαc⟩
  classical
  let n := Nat.find hex
  have hn : α < w * (n : Ord) := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn; simp at hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmin : w * (m : Ord) ≤ α := by
    have := Nat.find_min hex (show m < n by omega)
    exact not_lt.1 this
  have hn' : α < w * ((m : Ord) + 1) := by
    rw [hm] at hn; simpa using hn
  rcases hmin.lt_or_eq with hlt | heq
  · refine ⟨w * (m : Ord), hlt, fun k hk => ?_⟩
    have hmk : (m : Ord) < (k : Ord) + 1 := (mul_lt_mul_iff_right₀ w_pos).1 hk
    have : (m : Ord) + 1 ≤ (k : Ord) + 1 := Order.add_one_le_of_lt hmk
    exact (hn'.le.trans (mul_le_mul_right this w)).trans le_self_add
  · -- α = w·m with m ≥ 1
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at heq; simp at heq; exact (h0.ne heq).elim
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    refine ⟨w * (j : Ord) + e, ?_, fun k hk => ?_⟩
    · rw [← heq]; push_cast
      rw [mul_add_one]
      exact (add_lt_add_iff_left _).2 e_lt_w
    · rw [← heq]; push_cast
      have hjk : (j : Ord) < (k : Ord) + 1 := by
        by_contra hc
        push Not at hc
        have : w * ((k : Ord) + 1) ≤ w * (j : Ord) + e :=
          (mul_le_mul_right hc w).trans le_self_add
        exact (not_lt.2 this) hk
      have : (j : Ord) + 1 ≤ (k : Ord) + 1 := Order.add_one_le_of_lt hjk
      exact (mul_le_mul_right this w).trans le_self_add

/-! ### 3. Literature input, as hypotheses (Wilken 2012 Example after Prop. 7.4; 2021 §1, §3,
Thm 4.2(a) with the example `tc(ε₀·ω²+ε₀·(ω+1)+1) = ((ε₀·ω),(ε₀+1))`) -/

/-- The pointwise least `<₂`-pair is `ε₀·ω <₂ ε₀·(ω+1)`: every pair has source `≥ ε₀·ω` and
target `≥ ε₀·(ω+1)`. -/
def LeastPair (rows : Rows) : Prop := ∀ p q, p < q → rows 2 p q → w ≤ p ∧ w + e ≤ q

/-- Below `ε₀·ω²` the `<₂`-pairs are the translated copies `ε₀·ω·(k+1) <₂ ε₀·(ω·(k+1)+1)`. -/
def PairsBelow (rows : Rows) : Prop :=
  ∀ p q, p < q → q < w * ω → rows 2 p q → ∃ k : ℕ, p = w * ((k : Ord) + 1) ∧ q = w * ((k : Ord) + 1) + e

/-- Above the `≤₁`-minimal ordinal `ε₀·ω²` the first pair is the translate of the least pair:
every pair with source `≥ ε₀·ω²` has target `≥ ε₀·ω² + ε₀·(ω+1)`. -/
def PairsFrom (rows : Rows) : Prop := ∀ p q, w * ω ≤ p → p < q → rows 2 p q → w * ω + w + e ≤ q

/-! ### 4. Root and top bounds -/

/-- **Root bound.** A point `r` that is `≤₁`-below a point `t` lying above a `<₂`-pair whose
source is `≥ r` is `≥ ε₀·ω²` (it is a limit of pairs, and none below `ε₀·ω²` is). -/
theorem root_ge {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hB : PairsBelow rows) {r c b t : Ord} (hrt : rows 1 r t) (hrc : r ≤ c) (hcb : c < b)
    (hbt : b < t) (h : rows 2 c b) : w * ω ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p₀, q₀, hpq₀, hq₀, _⟩ := pair_cap hR h1 h2 hrt hcb hbt h
  have h0 : 0 < r := (zero_le.trans_lt hpq₀).trans hq₀
  obtain ⟨x, hxr, hx⟩ := gap h0 hlt
  obtain ⟨p', q', hxp', hpq', hq'r, h'⟩ :=
    pair_cap_rel hR h1 h2 hrt hxr (hxr.trans_le hrc) hcb hbt h
  obtain ⟨k, rfl, rfl⟩ := hB p' q' hpq' (hq'r.trans hlt) h'
  exact (not_lt.2 (hx k hxp')) hq'r

/-- **Top bound for the image of `p_ep·N(3)`.** -/
theorem A1_top_ge {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hB : PairsBelow rows) (hF : PairsFrom rows) {r c b t : Ord} (hrt : rows 1 r t) (hrc : r ≤ c)
    (hcb : c < b) (hbt : b < t) (h : rows 2 c b) : w * ω + w + e + 1 ≤ t := by
  have hr := root_ge hR h1 h2 hB hrt hrc hcb hbt h
  have hb := hF c b (hr.trans hrc) hcb h
  exact Order.add_one_le_of_lt (hb.trans_lt hbt)

/-! ### 5. The four patterns and their least tops -/

/-- Image of `p_ep` (rank `ε₀`): root `0 ≤₁ 2`, pair `1 <₂ 2`. -/
def K : Pat2 := ⟨3, fun k i j => (k = 1 ∧ i.1 = 0 ∧ j.1 = 2) ∨ (k = 2 ∧ i.1 = 1 ∧ j.1 = 2)⟩
/-- Image of `p_ep·N(0)` (rank `ε₀+1`): `K` and a new root on top. -/
def K0 : Pat2 := ⟨4, fun k i j => (k = 1 ∧ i.1 = 0 ∧ j.1 = 2) ∨ (k = 2 ∧ i.1 = 1 ∧ j.1 = 2)⟩
/-- Image of `p_ep·N(3)` (rank `ε₀·ω`): `K` and a new child of the root on top. -/
def A1 : Pat2 := ⟨4, fun k i j => (k = 1 ∧ i.1 = 0 ∧ j.1 = 3) ∨ (k = 2 ∧ i.1 = 1 ∧ j.1 = 2)⟩
/-- Image of the children forest of the root of `p_ep·N(3)` (rank `ε₀+1`): pair, new root. -/
def F : Pat2 := ⟨3, fun k i j => k = 2 ∧ i.1 = 0 ∧ j.1 = 1⟩

theorem strictMono3 {f : Fin 3 → Ord} (h01 : f 0 < f 1) (h12 : f 1 < f 2) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> assumption

theorem strictMono4 {f : Fin 4 → Ord} (h01 : f 0 < f 1) (h12 : f 1 < f 2) (h23 : f 2 < f 3) :
    StrictMono f :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> assumption

theorem lt_add_one' (a : Ord) : a < a + 1 := Order.lt_add_one_iff.2 le_rfl

theorem w_lt_we : w < w + e := by simpa using (add_lt_add_iff_left w).2 e_pos

section least

variable {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
  (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)

include hR h1 h2

omit hR h1 h2 in
/-- Least top of `K` is `ε₀·(ω+1)`, given `ε₀ ≤₁ ε₀·(ω+1)` and `ε₀·ω <₂ ε₀·(ω+1)`. -/
theorem K_leastTop (hL : LeastPair rows) (hK1 : rows 1 e (w + e)) (hK2 : rows 2 w (w + e)) :
    leastVal rows K ⟨2, by decide⟩ = w + e := by
  have hcov : Cov rows K ![e, w, w + e] := by
    refine ⟨strictMono3 (by simpa using e_lt_w) (by simpa using w_lt_we), ?_⟩
    rintro k hk ⟨i, hi⟩ ⟨j, hj⟩ hr
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa
  apply le_antisymm
  · exact csInf_le' ⟨_, hcov, rfl⟩
  · refine le_csInf ⟨_, _, hcov, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hf.1 (by decide)
    exact (hL _ _ h12 (hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩))).2

omit hR h1 h2 in
/-- Least top of `K0` (image of `p_ep·N(0)`) is `ε₀·(ω+1)+1`. -/
theorem K0_leastTop (hL : LeastPair rows) (hK1 : rows 1 e (w + e)) (hK2 : rows 2 w (w + e)) :
    leastVal rows K0 ⟨3, by decide⟩ = w + e + 1 := by
  have hcov : Cov rows K0 ![e, w, w + e, w + e + 1] := by
    refine ⟨strictMono4 (by simpa using e_lt_w) (by simpa using w_lt_we)
      (by simpa using lt_add_one' (w + e)), ?_⟩
    rintro k hk ⟨i, hi⟩ ⟨j, hj⟩ hr
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa
  apply le_antisymm
  · exact csInf_le' ⟨_, hcov, rfl⟩
  · refine le_csInf ⟨_, _, hcov, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hf.1 (by decide)
    have h23 : f ⟨2, by decide⟩ < f ⟨3, by decide⟩ := hf.1 (by decide)
    have := (hL _ _ h12 (hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩))).2
    exact Order.add_one_le_of_lt (this.trans_lt h23)

omit hR h1 h2 in
/-- Least top of `F` (pair, then a new root) is `ε₀·(ω+1)+1`. -/
theorem F_leastTop (hL : LeastPair rows) (hK2 : rows 2 w (w + e)) :
    leastVal rows F ⟨2, by decide⟩ = w + e + 1 := by
  have hcov : Cov rows F ![w, w + e, w + e + 1] := by
    refine ⟨strictMono3 (by simpa using w_lt_we) (by simpa using lt_add_one' (w + e)), ?_⟩
    rintro k hk ⟨i, hi⟩ ⟨j, hj⟩ hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simpa
  apply le_antisymm
  · exact csInf_le' ⟨_, hcov, rfl⟩
  · refine le_csInf ⟨_, _, hcov, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have h01 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hf.1 (by decide)
    have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hf.1 (by decide)
    have := (hL _ _ h01 (hf.2 2 (Or.inr rfl) _ _ ⟨rfl, rfl, rfl⟩)).2
    exact Order.add_one_le_of_lt (this.trans_lt h12)

/-- Least top of `A1` (image of `p_ep·N(3)`) is `ε₀·(ω²+ω+1)+1`, given a root
`r < ε₀·(ω²+ω)` with `r ≤₁ ε₀·(ω²+ω+1)+1` and the translated pair. -/
theorem A1_leastTop (hB : PairsBelow rows) (hF : PairsFrom rows) {r : Ord}
    (hr : r < w * ω + w) (hA1 : rows 1 r (w * ω + w + e + 1))
    (hA2 : rows 2 (w * ω + w) (w * ω + w + e)) :
    leastVal rows A1 ⟨3, by decide⟩ = w * ω + w + e + 1 := by
  have hcov : Cov rows A1 ![r, w * ω + w, w * ω + w + e, w * ω + w + e + 1] := by
    refine ⟨strictMono4 (by simpa using hr) (by simpa using (add_lt_add_iff_left _).2 e_pos)
      (by simpa using lt_add_one' (w * ω + w + e)), ?_⟩
    rintro k hk ⟨i, hi⟩ ⟨j, hj⟩ hrel
    rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simpa
  apply le_antisymm
  · exact csInf_le' ⟨_, hcov, rfl⟩
  · refine le_csInf ⟨_, _, hcov, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have h01 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hf.1 (by decide)
    have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hf.1 (by decide)
    have h23 : f ⟨2, by decide⟩ < f ⟨3, by decide⟩ := hf.1 (by decide)
    exact A1_top_ge hR h1 h2 hB hF (hf.2 1 (Or.inl rfl) _ _ (Or.inl ⟨rfl, rfl, rfl⟩)) h01.le h12
      h23 (hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩))

/-- **Exactness at the top for `K0` and `F`.** In the witnessing realization
`ε₀, ε₀·ω, ε₀·(ω+1), ε₀·(ω+1)+1` the new top is `≤₁`-unrelated to every earlier point,
as the forest reading of a new root demands. -/
theorem K0_exact (hL : LeastPair rows) (hK2 : rows 2 w (w + e)) :
    ¬ rows 1 e (w + e + 1) ∧ ¬ rows 1 w (w + e + 1) ∧ ¬ rows 1 (w + e) (w + e + 1) := by
  have hlt : w + e < w + e + 1 := lt_add_one' _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, q, hpq, hq, h'⟩ := pair_cap hR h1 h2 h w_lt_we hlt hK2
    exact (not_lt.2 ((hL p q hpq h').2)) (hq.trans (e_lt_w.trans w_lt_we))
  · obtain ⟨p, q, hpq, hq, h'⟩ := pair_cap hR h1 h2 h w_lt_we hlt hK2
    exact (not_lt.2 ((hL p q hpq h').2)) (hq.trans w_lt_we)
  · obtain ⟨y, hwy, hy, h'⟩ := target_cap hR h1 h2 w_lt_we w_lt_we hK2 h hlt
    exact (not_lt.2 ((hL w y hwy h').2)) hy

/-- **Exactness at the top for `A1`.** In the witnessing realization the new child
`ε₀·(ω²+ω+1)+1` of the root is `≤₁`-unrelated to the pair, as the forest reading of a
sibling demands. -/
theorem A1_exact (hF : PairsFrom rows) (hA2 : rows 2 (w * ω + w) (w * ω + w + e)) :
    ¬ rows 1 (w * ω + w) (w * ω + w + e + 1) ∧ ¬ rows 1 (w * ω + w + e) (w * ω + w + e + 1) := by
  have hce : w * ω + w < w * ω + w + e := by simpa using (add_lt_add_iff_left _).2 e_pos
  have hlt : w * ω + w + e < w * ω + w + e + 1 := lt_add_one' _
  have hxc : w * ω < w * ω + w := by simpa using (add_lt_add_iff_left _).2 w_pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, q, hxp, hpq, hq, h'⟩ := pair_cap_rel hR h1 h2 h hxc hxc hce hlt hA2
    exact (not_lt.2 (hF p q hxp.le hpq h')) (hq.trans hce)
  · obtain ⟨y, hcy, hy, h'⟩ := target_cap hR h1 h2 hce hce hA2 h hlt
    exact (not_lt.2 (hF _ y hxc.le hcy h')) hy

end least

/-! ### 6. Theorem D's top law fails at `ε₀·ω` -/

theorem theoremD_value_lt : (ω : Ord) ^ (e + 1) + (w + e + 1) < w * ω + w + e + 1 := by
  rw [← w_eq_opow]
  have h1 : w + e + 1 < w * ω :=
    add_lt_wω (add_lt_wω w_lt_wω (e_lt_w.trans w_lt_wω)) one_lt_wω
  exact (add_lt_wω w_lt_wω h1).trans_le
    (le_self_add.trans (le_self_add.trans le_self_add))

/-- **Theorem D's top law is refuted at rank `ε₀·ω`.** Level 1 reads the top of the least
realization of a tree of rank `ω^γ` as `ω^γ` plus the top of its children forest
(`lh(ω^γ) = ω^γ + P(γ)`). For `p_ep·N(3)` (Qi rank `ω^(ε₀+1) = ε₀·ω`; children forest of rank
`ε₀+1`, image `F`) the law predicts `ω^(ε₀+1) + leastTop F = ε₀·(ω·2+1)+1`; in pure `R₂` the
least top is `ε₀·(ω²+ω+1)+1`. -/
theorem theoremD_top_law_fails {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hL : LeastPair rows) (hB : PairsBelow rows) (hF : PairsFrom rows)
    (hK2 : rows 2 w (w + e)) {r : Ord} (hr : r < w * ω + w) (hA1 : rows 1 r (w * ω + w + e + 1))
    (hA2 : rows 2 (w * ω + w) (w * ω + w + e)) :
    (ω : Ord) ^ (e + 1) + leastVal rows F ⟨2, by decide⟩ < leastVal rows A1 ⟨3, by decide⟩ := by
  rw [F_leastTop hL hK2, A1_leastTop hR h1 h2 hB hF hr hA1 hA2]
  exact theoremD_value_lt

/-- **The shifted law fits at `ε₀·ω`** (one instance, evidence for a conjecture): the least
top of `A1` is `ω^(ε₀+2) + leastTop F`, i.e. Theorem D's law with the root exponent raised by
one. At rank `ε₀` itself the unshifted law holds: `ε₀ + ε₀·(ω+1) = ε₀·(ω+1)` (`K_unshifted`). -/
theorem A1_shifted_law {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hL : LeastPair rows) (hB : PairsBelow rows) (hF : PairsFrom rows)
    (hK2 : rows 2 w (w + e)) {r : Ord} (hr : r < w * ω + w) (hA1 : rows 1 r (w * ω + w + e + 1))
    (hA2 : rows 2 (w * ω + w) (w * ω + w + e)) :
    (ω : Ord) ^ (e + 2) + leastVal rows F ⟨2, by decide⟩ = leastVal rows A1 ⟨3, by decide⟩ := by
  rw [F_leastTop hL hK2, A1_leastTop hR h1 h2 hB hF hr hA1 hA2, ← wω_eq_opow]
  simp only [add_assoc]

theorem K_unshifted : (ω : Ord) ^ e + (w + e) = w + e := by
  have hfix : (ω : Ord) ^ e = e := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt (by norm_num) 0
  rw [hfix, ← add_assoc, w_eq_opow, add_omega0_opow (by rw [← w_eq_opow]; exact e_lt_w)]

/-- **The order check.** Ranks `ε₀ < ε₀+1 < ε₀·ω` (Qi, A-R09) and least tops
`ε₀·(ω+1) < ε₀·(ω+1)+1 < ε₀·(ω²+ω+1)+1` are in the same order. -/
theorem tops_ordered : w + e < w + e + 1 ∧ w + e + 1 < w * ω + w + e + 1 := by
  refine ⟨lt_add_one' _, ?_⟩
  have h1 : w + e + 1 < w * ω :=
    add_lt_wω (add_lt_wω w_lt_wω (e_lt_w.trans w_lt_wω)) one_lt_wω
  exact h1.trans_le (le_self_add.trans (le_self_add.trans le_self_add))

end LogicUnity.CrossRepo.RnTopPoint

#print axioms LogicUnity.CrossRepo.RnTopPoint.pair_cap_rel
#print axioms LogicUnity.CrossRepo.RnTopPoint.target_cap
#print axioms LogicUnity.CrossRepo.RnTopPoint.root_ge
#print axioms LogicUnity.CrossRepo.RnTopPoint.A1_leastTop
#print axioms LogicUnity.CrossRepo.RnTopPoint.K0_leastTop
#print axioms LogicUnity.CrossRepo.RnTopPoint.A1_exact
#print axioms LogicUnity.CrossRepo.RnTopPoint.K0_exact
#print axioms LogicUnity.CrossRepo.RnTopPoint.theoremD_top_law_fails
#print axioms LogicUnity.CrossRepo.RnTopPoint.A1_shifted_law
#print axioms LogicUnity.CrossRepo.RnTopPoint.K_unshifted
#print axioms LogicUnity.CrossRepo.RnTopPoint.root_limit_of_pairs
#print axioms LogicUnity.CrossRepo.RnTopPoint.tops_ordered
