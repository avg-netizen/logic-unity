import OriginalProblems.Patterns
import LogicUnity.CrossRepo.PatternCoverings

/-!
# LogicUnity.CrossRepo.RnCorrespondenceCap

Two general laws bearing on a level-2 form of bridge B5 (Qi's patterns ↔ Carlson's `R₂`).
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-CORRESPONDENCE-draft.md`.

1. **The Σ₁ pair cap** (`pair_cap`). In any rows presenting a structure in which
   relations 1 and 2 are present (pure `R₂`, additive `R₂`, any `Rₙ` with `n ≥ 2`):
   if `a ≤₁ b` and some `<₂`-pair lies below `b`, then some `<₂`-pair lies below `a`.
   Consequence (`root_above_pair`, `root_form_obstruction`): a point that is `≤₁` below a
   later point and below a `<₂`-pair lies above a `<₂`-pair. With Wilken's least pair
   `ε₀·ω <₂ ε₀·(ω+1)` (literature, taken here as the hypothesis `PairTargetsAbove`), the
   Theorem-D root form "rank `γ` ↦ least root `ω^γ`, root `≤₁` every other point" fails at
   the first successor after a unit: `ω^(ε₀+1) = ε₀·ω < ε₀·(ω+1)`.

2. **Covering monotonicity of least values** (`leastVal_mono`) and the resulting no-go
   (`no_covering_functorial_map`). Least values of finite order-2 patterns in any rows are
   monotone under coverings (the restriction of a cover is a cover). Qi's rank is not
   (`PatternCoverings.covers_not_rank_monotone`). So no map from literal Qi patterns to
   finite order-2 patterns sends Qi's realization coverings to coverings (designated point to
   designated point) while sending ranks to least values through a strictly increasing `g`.
-/

namespace LogicUnity.CrossRepo.RnCorrespondenceCap

open OriginalProblems.Patterns Ordinal

/-! ### 1. The Σ₁ pair cap -/

/-- The prenex Σ₁ sentence `∃ x y, x <₂ y ∧ x < y` as a `Matrix` under one block of two
existential variables (the block is read as `∃ ¬ (matrix)`, hence the outer `neg`). -/
def pairMatrix : Matrix := .neg (.conj (.row 2 0 1) (.neg (.le 1 0)))

theorem pairMatrix_inScope : pairMatrix.inScope ([2].sum + 0) := by
  simp [pairMatrix, Matrix.inScope]

theorem sigma_pair_iff (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (h2 : allowed 2)
    (bound : Ord) (v : ℕ → Ord) :
    sigma rows allowed additive bound pairMatrix [2] v ↔
      ∃ p q, p < bound ∧ q < bound ∧ p < q ∧ rows 2 p q := by
  constructor
  · rintro ⟨w, hw, hn⟩
    simp only [sigma, pairMatrix, Matrix.eval, not_not, not_le] at hn
    refine ⟨w ⟨0, by decide⟩, w ⟨1, by decide⟩, hw _, hw _, ?_, ?_⟩
    · simpa using hn.2
    · simpa using hn.1.2
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    refine ⟨fun i => if i.1 = 0 then p else q, fun i => ?_, ?_⟩
    · by_cases hi : i.1 = 0 <;> simp [hi, hp, hq]
    · simp only [sigma, pairMatrix, Matrix.eval, not_not, not_le]
      exact ⟨⟨h2, by simpa using h⟩, by simpa using hpq⟩

/-- **Σ₁ pair cap.** If `a ≤₁ b` and a `<₂`-pair lies below `b`, a `<₂`-pair lies below `a`. -/
theorem pair_cap {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a b p q : Ord} (hab : rows 1 a b) (hpq : p < q) (hqb : q < b) (h : rows 2 p q) :
    ∃ p' q', p' < q' ∧ q' < a ∧ rows 2 p' q' := by
  have key := ((hR.2 1 one_pos h1 a b).1 hab).2 [2] (by simp) 0 pairMatrix
    pairMatrix_inScope (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hb : sigma rows allowed additive b pairMatrix [2] (fun _ => 0) :=
    (sigma_pair_iff rows allowed additive h2 b _).2 ⟨p, q, hpq.trans hqb, hqb, hpq, h⟩
  obtain ⟨p', q', _, hq', hpq', h'⟩ := (sigma_pair_iff rows allowed additive h2 a _).1 (key.2 hb)
  exact ⟨p', q', hpq', hq', h'⟩

/-- Literature input, as a hypothesis: every `<₂`-pair has target at least `T`.
For pure `R₂`, Wilken (2012, Example after Thm 7.4; 2021, §3) gives the pointwise least pair
`ε₀·ω <₂ ε₀·(ω+1)`, i.e. `T = ε₀·(ω+1)`. -/
def PairTargetsAbove (rows : Rows) (T : Ord) : Prop :=
  ∀ p q, p < q → rows 2 p q → T ≤ q

/-- **Re-rooting law.** A point `r` with `r ≤₁ v` and a `<₂`-pair below `v` lies strictly
above the least pair target. -/
theorem root_above_pair {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2) {T : Ord}
    (hT : PairTargetsAbove rows T) {r v z w : Ord} (hrv : rows 1 r v) (hzw : z < w)
    (hwv : w < v) (h : rows 2 z w) : T < r := by
  obtain ⟨p', q', hpq, hq, h'⟩ := pair_cap hR h1 h2 hrv hzw hwv h
  exact (hT p' q' hpq h').trans_lt hq

theorem eps0_opow_succ : (ω : Ord) ^ (veblen 1 0 + 1) = veblen 1 0 * ω := by
  have hfix : (ω : Ord) ^ veblen 1 0 = veblen 1 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt (by norm_num) 0
  rw [opow_add, opow_one, hfix]

theorem eps0_opow_succ_lt : (ω : Ord) ^ (veblen 1 0 + 1) < veblen 1 0 * (ω + 1) := by
  rw [eps0_opow_succ]
  exact (mul_lt_mul_iff_right₀ (veblen_pos (o := 1) (a := 0))).2 (lt_add_one _)

/-- **Root-form obstruction at `ε₀ + 1`.** In rows presenting order ≥ 2 whose least
`<₂`-pair target is `ε₀·(ω+1)` (pure `R₂`, by Wilken), no point `r = ω^(ε₀+1)` is `≤₁` below a
point `v` lying above a `<₂`-pair. Theorem D's tree form for rank `ε₀ + 1` (root `ω^(ε₀+1)`,
`≤₁`-below every point, including a unit's `<₂`-pair and the new last root) needs exactly that. -/
theorem root_form_obstruction {allowed : ℕ → Prop} {additive : Bool} {rows : Rows}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hT : PairTargetsAbove rows (veblen 1 0 * (ω + 1))) {v z w : Ord} (hzw : z < w)
    (hwv : w < v) (h : rows 2 z w) : ¬ rows 1 ((ω : Ord) ^ (veblen 1 0 + 1)) v := fun hrv =>
  (root_above_pair hR h1 h2 hT hrv hzw hwv h).not_gt eps0_opow_succ_lt

/-! ### 2. Least values are covering-monotone; Qi's rank is not -/

/-- A finite order-2 pattern on `n` points: relations `1` and `2` as positive diagram. -/
structure Pat2 where
  n : ℕ
  rel : ℕ → Fin n → Fin n → Prop

/-- `f` covers `P` in `rows`: strictly increasing, relations 1 and 2 kept. -/
def Cov (rows : Rows) (P : Pat2) (f : Fin P.n → Ord) : Prop :=
  StrictMono f ∧ ∀ k, (k = 1 ∨ k = 2) → ∀ i j, P.rel k i j → rows k (f i) (f j)

/-- A covering of patterns: strictly increasing, relations 1 and 2 kept. -/
def PCov (P Q : Pat2) (h : Fin P.n → Fin Q.n) : Prop :=
  StrictMono h ∧ ∀ k, (k = 1 ∨ k = 2) → ∀ i j, P.rel k i j → Q.rel k (h i) (h j)

theorem Cov.comp {rows : Rows} {P Q : Pat2} {h : Fin P.n → Fin Q.n} {f : Fin Q.n → Ord}
    (hh : PCov P Q h) (hf : Cov rows Q f) : Cov rows P (f ∘ h) :=
  ⟨hf.1.comp hh.1, fun k hk i j hij => hf.2 k hk _ _ (hh.2 k hk i j hij)⟩

/-- Least value of a designated point over all covers. -/
noncomputable def leastVal (rows : Rows) (P : Pat2) (d : Fin P.n) : Ord :=
  sInf {x | ∃ f, Cov rows P f ∧ f d = x}

/-- **Covering monotonicity** of least values (the `R`-side law). -/
theorem leastVal_mono {rows : Rows} {P Q : Pat2} {h : Fin P.n → Fin Q.n} (hh : PCov P Q h)
    (d : Fin P.n) (hQ : ∃ f, Cov rows Q f) :
    leastVal rows P d ≤ leastVal rows Q (h d) := by
  obtain ⟨f₀, hf₀⟩ := hQ
  unfold leastVal
  refine le_csInf ⟨f₀ (h d), f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have hm : f (h d) ∈ {x | ∃ g, Cov rows P g ∧ g d = x} := ⟨f ∘ h, Cov.comp hh hf, rfl⟩
  exact csInf_le' hm

open LogicUnity.CrossRepo.PatternCoverings LogicUnity.TrackA.Raw in
/-- **No covering-functorial correspondence on literal patterns.** There is no assignment
`Φ` of a finite order-2 pattern with designated point to each Qi pattern such that Qi's
realization coverings go to pattern coverings preserving the designated point, every image
has a cover, and a pattern of rank `α` has least value `g α` for one strictly increasing `g`
(for any rows whatever, in particular pure `R₂`). -/
theorem no_covering_functorial_map (rows : Rows) (Φ : Pat → Pat2) (d : ∀ P, Fin (Φ P).n)
    (g : Ordinal.{0} → Ordinal.{0}) (hg : StrictMono g)
    (hcov : ∀ P Q, Covers P Q → ∃ h, PCov (Φ P) (Φ Q) h ∧ h (d P) = d Q)
    (hne : ∀ P, ∃ f, Cov rows (Φ P) f)
    (hval : ∀ P α, HasRankRaw P α → leastVal rows (Φ P) (d P) = g α) : False := by
  obtain ⟨P, Q, -, -, hPQ, hP, hQ⟩ := covers_not_rank_monotone
  obtain ⟨h, hh, hd⟩ := hcov P Q hPQ
  have := leastVal_mono hh (d P) (hne Q)
  rw [hd, hval P 1 hP, hval Q 0 hQ] at this
  exact (hg zero_lt_one).not_ge this

end LogicUnity.CrossRepo.RnCorrespondenceCap

#print axioms LogicUnity.CrossRepo.RnCorrespondenceCap.pair_cap
#print axioms LogicUnity.CrossRepo.RnCorrespondenceCap.root_form_obstruction
#print axioms LogicUnity.CrossRepo.RnCorrespondenceCap.leastVal_mono
#print axioms LogicUnity.CrossRepo.RnCorrespondenceCap.no_covering_functorial_map
