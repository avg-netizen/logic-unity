import LogicUnity.CrossRepo.RnSigmaExactLower
import LogicUnity.CrossRepo.RnFirstPairWitness

/-!
# The nest lemma for pure order two, and the reduction of `(L₁)` to a depth bound

Lane: claudep F6 (`lanes/claudep/F6-nest-lemma`).  Setting: `presents (· ≤ 2) false rows` alone.
No ordinal arithmetic is used before section 4.

A **depth-`k` nest above `u`** is a labelling `x : ℕ → Ord` of `2k` points

`u < x 0 < x 2 < … < x (2k-2) < x (2k-1) < … < x 3 < x 1`,   `x (2j) <₂ x (2j+1)` for `j < k`,

i.e. `k` proper `<₂`-pairs `(c_j, b_j) = (x (2j), x (2j+1))`, each strictly inside the previous
one.  `x 0` is the outermost source and `x 1` the outermost target (the top of the nest).
`NestOn rows k u x` says this; `NestIn rows k u β` says such a nest exists with all points `< β`.

* `NestIn.reflect` (`Σ₁`): if `a ≤₁ b` and `u < a`, a depth-`k` nest above `u` below `b`
  gives one above `u` below `a`.
* `NestIn.lift` (`Π₂`): if `a ≤₂ b` and depth-`k` nests are cofinal below `a`, they are
  cofinal below `b`.
* **`nest_lemma`**: if `c <₂ b` and `c ≤₁ b + 1`, then for every `k` depth-`k` nests are
  cofinal below `c` and cofinal below `b`.
* `nest_inside`: in particular there is a depth-`k` nest strictly between `c` and `b`,
  so `(c, b)` is itself the outer pair of a nest of every finite depth.
* `depth_one_top`: a depth-1 nest has top `≥ ε₀·(ω+1)` (the first pair).
* `depthBound_lt_source`, `iSup_le_source_of_depthBound`, **`exclusion_of_depthBound`**,
  `iSup_lt_sibling_one_of_depthBound`: for any `E : ℕ → Ord`, **if** every depth-`(k+1)` nest
  has top `≥ E k` (hypothesis `DepthBound rows E`), then every pair `c <₂ b` with `c ≤₁ b + 1`
  has `⨆ k, E k ≤ c`, and `⨆ k, E k < B(1)`.
* `epsilon_omega_lt_sibling_one_of_depthBound`: the instance `E k = ε_k`:
  `DepthBound rows (fun k => ε_ k) → ε_ ω < B(1)`.

`DepthBound rows (fun k => ε_ k)` is **not** proved here (only its case `k = 0`, in the
stronger form `depth_one_top`); it is the missing lemma.
-/

namespace LogicUnity.CrossRepo.RnNest

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnWilkenLandmarksSibling
open Proofs.N61

variable {rows : Rows}

local notation "B" => RnLimitRowCode.value

/-! ### 1. Nests and their matrices -/

/-- Conjunction of `F 0, …, F (k-1)` (true for `k = 0`). -/
def conjRange (F : ℕ → Matrix) : ℕ → Matrix
  | 0 => .le 0 0
  | j + 1 => .conj (F j) (conjRange F j)

theorem conjRange_eval (rows : Rows) (allowed : ℕ → Prop) (additive : Bool) (v : ℕ → Ord)
    (F : ℕ → Matrix) : ∀ k, (conjRange F k).eval rows allowed additive v ↔
      ∀ j < k, (F j).eval rows allowed additive v
  | 0 => by simp [conjRange, Matrix.eval]
  | k + 1 => by
    simp only [conjRange, Matrix.eval, conjRange_eval rows allowed additive v F k]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact h j h'
      · exact h0
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

theorem conjRange_scope {n : ℕ} (hn : 0 < n) (F : ℕ → Matrix) :
    ∀ k, (∀ j < k, (F j).inScope n) → (conjRange F k).inScope n
  | 0, _ => ⟨hn, hn⟩
  | k + 1, h => ⟨h k (Nat.lt_succ_self k),
      conjRange_scope hn F k (fun j hj => h j (Nat.lt_succ_of_lt hj))⟩

/-- The `j`-th pair of a depth-`k` nest: `x (2j) <₂ x (2j+1)`, proper, above the anchor
(variable `2k`). -/
def pairAtom (k j : ℕ) : Matrix :=
  .conj (.row 2 (2 * j) (2 * j + 1))
    (.conj (.neg (.le (2 * j + 1) (2 * j))) (.neg (.le (2 * j) (2 * k))))

/-- Pair `j + 1` lies strictly inside pair `j`. -/
def linkAtom (j : ℕ) : Matrix :=
  .conj (.neg (.le (2 * j + 2) (2 * j))) (.neg (.le (2 * j + 1) (2 * j + 3)))

/-- The quantifier-free matrix of a depth-`k` nest on variables `0 … 2k-1`, anchor `2k`. -/
def nestMat (k : ℕ) : Matrix :=
  .conj (conjRange (pairAtom k) k) (conjRange linkAtom (k - 1))

/-- **A depth-`k` nest above `u`.**  Pairs `(x (2j), x (2j+1))`, `j < k`, each a proper
`<₂`-pair above `u`, pair `j + 1` strictly inside pair `j`. -/
def NestOn (rows : Rows) (k : ℕ) (u : Ord) (x : ℕ → Ord) : Prop :=
  (∀ j < k, rows 2 (x (2 * j)) (x (2 * j + 1)) ∧ x (2 * j) < x (2 * j + 1) ∧ u < x (2 * j)) ∧
    ∀ j < k - 1, x (2 * j) < x (2 * j + 2) ∧ x (2 * j + 3) < x (2 * j + 1)

/-- A depth-`k` nest above `u` with all its points below `β`. -/
def NestIn (rows : Rows) (k : ℕ) (u β : Ord) : Prop :=
  ∃ x : ℕ → Ord, (∀ i < 2 * k, x i < β) ∧ NestOn rows k u x

theorem nestMat_eval (k : ℕ) (v : ℕ → Ord) :
    (nestMat k).eval rows (· ≤ 2) false v ↔ NestOn rows k (v (2 * k)) v := by
  simp only [nestMat, Matrix.eval, conjRange_eval, pairAtom, linkAtom, NestOn, not_le,
    le_refl, true_and]

theorem nestMat_scope (k : ℕ) : (nestMat k).inScope (2 * k + 1) := by
  refine ⟨conjRange_scope (by omega) _ k (fun j hj => ?_),
    conjRange_scope (by omega) _ (k - 1) (fun j hj => ?_)⟩
  · simp only [pairAtom, Matrix.inScope]; omega
  · simp only [linkAtom, Matrix.inScope]; omega

theorem NestOn.congr {k : ℕ} {u : Ord} {x y : ℕ → Ord} (h : ∀ i < 2 * k, x i = y i)
    (hx : NestOn rows k u x) : NestOn rows k u y := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [← h (2 * j) (by omega), ← h (2 * j + 1) (by omega)]; exact h1 j hj
  · rw [← h (2 * j) (by omega), ← h (2 * j + 2) (by omega), ← h (2 * j + 3) (by omega),
      ← h (2 * j + 1) (by omega)]
    exact h2 j hj

theorem NestOn.anchor_mono {k : ℕ} {u u' : Ord} {x : ℕ → Ord} (hu : u' ≤ u)
    (hx : NestOn rows k u x) : NestOn rows k u' x :=
  ⟨fun j hj => ⟨(hx.1 j hj).1, (hx.1 j hj).2.1, hu.trans_lt (hx.1 j hj).2.2⟩, hx.2⟩

/-- The outermost source is the least source and the outermost target the greatest target. -/
theorem NestOn.outer {k : ℕ} {u : Ord} {x : ℕ → Ord} (hx : NestOn rows k u x) :
    ∀ j < k, x 0 ≤ x (2 * j) ∧ x (2 * j + 1) ≤ x 1
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | j + 1, hj => by
    have ih := NestOn.outer hx j (by omega)
    have h := hx.2 j (by omega)
    exact ⟨ih.1.trans h.1.le, h.2.le.trans ih.2⟩

/-- Every point of a nest lies in `[x 0, x 1]`. -/
theorem NestOn.between {k : ℕ} {u : Ord} {x : ℕ → Ord} (hx : NestOn rows k u x) {i : ℕ}
    (hi : i < 2 * k) : x 0 ≤ x i ∧ x i ≤ x 1 := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have h := hx.outer j (by omega)
    exact ⟨h.1, (hx.1 j (by omega)).2.1.le.trans h.2⟩
  · have h := hx.outer j (by omega)
    exact ⟨h.1.trans (hx.1 j (by omega)).2.1.le, h.2⟩

/-- `Σ₁` form: a block of `2k` existential variables with parameter `v 0`. -/
theorem sigma_nest_iff (k : ℕ) (v : ℕ → Ord) (β : Ord) :
    sigma rows (· ≤ 2) false β (.neg (nestMat k)) [2 * k] v ↔ NestIn rows k (v 0) β := by
  simp only [sigma, Matrix.eval, not_not]
  constructor
  · rintro ⟨a, ha, hev⟩
    rw [nestMat_eval] at hev
    refine ⟨fun i => if h : i < 2 * k then a ⟨i, h⟩ else v (i - 2 * k), fun i hi => ?_, ?_⟩
    · simp only [dif_pos hi]; exact ha _
    · simpa using hev
  · rintro ⟨x, hx, hN⟩
    refine ⟨fun i => x i.val, fun i => hx _ i.isLt, ?_⟩
    rw [nestMat_eval]
    simp only [lt_irrefl, dite_false, Nat.sub_self]
    exact hN.congr (fun i hi => by simp [hi])

/-- `Σ₂` form: "nests of depth `k` are not cofinal below `β`". -/
theorem sigma_cof_iff (k : ℕ) (v : ℕ → Ord) (β : Ord) :
    sigma rows (· ≤ 2) false β (.neg (nestMat k)) [1, 2 * k] v ↔
      ∃ u < β, ¬ NestIn rows k u β := by
  change (∃ a : Fin 1 → Ord, (∀ i, a i < β) ∧ ¬ sigma rows (· ≤ 2) false β (.neg (nestMat k))
    [2 * k] (fun i => if h : i < 1 then a ⟨i, h⟩ else v (i - 1))) ↔ _
  simp only [sigma_nest_iff]
  constructor
  · rintro ⟨a, ha, hn⟩
    exact ⟨a ⟨0, Nat.one_pos⟩, ha _, by simpa using hn⟩
  · rintro ⟨u, hu, hn⟩
    exact ⟨fun _ => u, fun _ => hu, by simpa using hn⟩

/-! ### 2. `Σ₁`-reflection and `Π₂`-lifting of nests -/

/-- **`Σ₁`-reflection.**  If `a ≤₁ b` and `u < a`, a depth-`k` nest above `u` below `b`
reflects to one above `u` below `a`. -/
theorem NestIn.reflect (hR : presents (· ≤ 2) false rows) {a b u : Ord} (hab : rows 1 a b)
    (hu : u < a) {k : ℕ} (h : NestIn rows k u b) : NestIn rows k u a := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have key := ((hR.2 1 Nat.one_pos h1 a b).1 hab).2 [2 * k] (by simp) 1 (.neg (nestMat k))
    (nestMat_scope k) (fun _ => u) (fun _ _ => hu)
  rw [sigma_nest_iff, sigma_nest_iff] at key
  exact key.2 h

/-- **`Π₂`-lifting.**  If `a ≤₂ b` and depth-`k` nests are cofinal below `a`, they are cofinal
below `b`. -/
theorem NestIn.lift (hR : presents (· ≤ 2) false rows) {a b : Ord} (hab : rows 2 a b) {k : ℕ}
    (h : ∀ u < a, NestIn rows k u a) : ∀ u < b, NestIn rows k u b := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hs : (OriginalProblems.Patterns.Matrix.neg (nestMat k)).inScope
      ([1, 2 * k].sum + 0) := by
    have e : [1, 2 * k].sum + 0 = 2 * k + 1 := by
      change 1 + (2 * k + 0) + 0 = 2 * k + 1; omega
    rw [e]; exact nestMat_scope k
  have key := ((hR.2 2 (by decide) h2 a b).1 hab).2 [1, 2 * k] (by simp) 0 (.neg (nestMat k))
    hs (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [sigma_cof_iff, sigma_cof_iff] at key
  intro u hu
  by_contra hn
  obtain ⟨u', hu', hn'⟩ := key.2 ⟨u, hu, hn⟩
  exact hn' (h u' hu')

/-- Prepend an outer pair `(c, b)` to a labelling. -/
def wrap (c b : Ord) (x : ℕ → Ord) : ℕ → Ord
  | 0 => c
  | 1 => b
  | i + 2 => x i

/-- A depth-`k` nest strictly inside a proper `<₂`-pair `(c, b)` gives a depth-`(k+1)` nest
with outer pair `(c, b)`. -/
theorem NestOn.wrap {k : ℕ} {u c b : Ord} {x : ℕ → Ord} (h2 : rows 2 c b) (hcb : c < b)
    (hu : u < c) (hN : NestOn rows k c x) (hx : ∀ i < 2 * k, x i < b) :
    NestOn rows (k + 1) u (wrap c b x) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · cases j with
    | zero => exact ⟨h2, hcb, hu⟩
    | succ j =>
      have h := hN.1 j (by omega)
      change rows 2 (x (2 * j)) (x (2 * j + 1)) ∧ x (2 * j) < x (2 * j + 1) ∧ u < x (2 * j)
      exact ⟨h.1, h.2.1, hu.trans h.2.2⟩
  · cases j with
    | zero =>
      have h := hN.1 0 (by omega)
      change c < x 0 ∧ x 1 < b
      exact ⟨h.2.2, hx 1 (by omega)⟩
    | succ j =>
      have h := hN.2 j (by omega)
      change x (2 * j) < x (2 * j + 2) ∧ x (2 * j + 3) < x (2 * j + 1)
      exact h

theorem wrap_lt {k : ℕ} {c b : Ord} {x : ℕ → Ord} (hcb : c < b) (hx : ∀ i < 2 * k, x i < b) :
    ∀ i < 2 * (k + 1), wrap c b x i < b + 1
  | 0, _ => hcb.trans (lt_add_one b)
  | 1, _ => lt_add_one b
  | i + 2, hi => (hx i (by omega)).trans (lt_add_one b)

/-! ### 3. The nest lemma -/

/-- **Nest lemma.**  If `c <₂ b` (proper) and `c ≤₁ b + 1`, then for every `k`, depth-`k`
nests of `<₂`-pairs are cofinal below `c`, and cofinal below `b`. -/
theorem nest_lemma (hR : presents (· ≤ 2) false rows) {c b : Ord} (hcb : c < b)
    (h2 : rows 2 c b) (h1 : rows 1 c (b + 1)) :
    ∀ k, (∀ u < c, NestIn rows k u c) ∧ (∀ u < b, NestIn rows k u b)
  | 0 => by
    have h0 : ∀ u β : Ord, NestIn rows 0 u β := fun u β =>
      ⟨fun _ => 0, fun i hi => absurd hi (by omega),
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    exact ⟨fun u _ => h0 u c, fun u _ => h0 u b⟩
  | k + 1 => by
    obtain ⟨x, hx, hN⟩ := (nest_lemma hR hcb h2 h1 k).2 c hcb
    have hc : ∀ u < c, NestIn rows (k + 1) u c := fun u hu =>
      NestIn.reflect hR h1 hu ⟨wrap c b x, wrap_lt hcb hx, hN.wrap h2 hcb hu hx⟩
    exact ⟨hc, NestIn.lift hR h2 hc⟩

/-- Under the hypotheses of the nest lemma, `(c, b)` strictly contains a nest of every depth:
`c < x 0`, all points `< b`. -/
theorem nest_inside (hR : presents (· ≤ 2) false rows) {c b : Ord} (hcb : c < b)
    (h2 : rows 2 c b) (h1 : rows 1 c (b + 1)) (k : ℕ) : NestIn rows k c b :=
  (nest_lemma hR hcb h2 h1 k).2 c hcb

/-- Under the hypotheses of the nest lemma, `(c, b)` is the outer pair of a nest of every
depth `k + 1`, above any `u < c`. -/
theorem nest_outer (hR : presents (· ≤ 2) false rows) {c b u : Ord} (hcb : c < b)
    (h2 : rows 2 c b) (h1 : rows 1 c (b + 1)) (hu : u < c) (k : ℕ) :
    ∃ x : ℕ → Ord, NestOn rows (k + 1) u x ∧ x 0 = c ∧ x 1 = b := by
  obtain ⟨x, hx, hN⟩ := nest_inside hR hcb h2 h1 k
  exact ⟨wrap c b x, hN.wrap h2 hcb hu hx, rfl, rfl⟩

/-! ### 4. Depth bounds: the base case, and the reduction of `(L₁)` -/

/-- **Depth one.**  The top of a depth-1 nest is at least `ε₀·(ω+1)` (the first pair). -/
theorem depth_one_top (hR : presents (· ≤ 2) false rows) {u : Ord} {x : ℕ → Ord}
    (h : NestOn rows 1 u x) : ε₀ * (ω + 1) ≤ x 1 := by
  have h0 := h.1 0 (by omega)
  have := RnFirstPairMinima.firstTarget_le (rows := rows) h0.2.1 h0.1
  rwa [(RnFirstPairWitness.firstPair_eq_of_presents hR).2] at this

/-- The source of a depth-1 nest is at least `ε₀·ω`. -/
theorem depth_one_source (hR : presents (· ≤ 2) false rows) {u : Ord} {x : ℕ → Ord}
    (h : NestOn rows 1 u x) : ε₀ * ω ≤ x 0 := by
  have h0 := h.1 0 (by omega)
  have := RnFirstPairMinima.firstSource_le (rows := rows) h0.2.1 h0.1
  rwa [(RnFirstPairWitness.firstPair_eq_of_presents hR).1] at this

/-- **The depth-bound hypothesis**: every depth-`(k+1)` nest has top (outermost target)
at least `E k`. -/
def DepthBound (rows : Rows) (E : ℕ → Ord) : Prop :=
  ∀ (k : ℕ) (u : Ord) (x : ℕ → Ord), NestOn rows (k + 1) u x → E k ≤ x 1

/-- Under a depth bound `E`, the source of any pair `c <₂ b` with `c ≤₁ b + 1` (and some
point `r` below `c`) lies strictly above every `E k`. -/
theorem depthBound_lt_source (hR : presents (· ≤ 2) false rows) {E : ℕ → Ord}
    (hD : DepthBound rows E) {r c b : Ord} (hrc : r < c) (hcb : c < b) (h2 : rows 2 c b)
    (h1 : rows 1 c (b + 1)) (k : ℕ) : E k < c := by
  obtain ⟨x, hx, hN⟩ := (nest_lemma hR hcb h2 h1 (k + 1)).1 r hrc
  exact (hD k r x hN).trans_lt (hx 1 (by omega))

theorem iSup_le_source_of_depthBound (hR : presents (· ≤ 2) false rows) {E : ℕ → Ord}
    (hD : DepthBound rows E) {r c b : Ord} (hrc : r < c) (hcb : c < b) (h2 : rows 2 c b)
    (h1 : rows 1 c (b + 1)) : (⨆ k, E k) ≤ c :=
  Ordinal.iSup_le fun k => (depthBound_lt_source hR hD hrc hcb h2 h1 k).le

/-- **Exclusion from a depth bound**, in the shape of hypothesis `hL` of
`RnSigmaExact.iSup_le_iterationSup_of_exclusion`, for every `n ≥ 1`: a pair `c <₂ b` with
`c ≤₁ b + n` has `⨆ k, E k ≤ c < b`. -/
theorem exclusion_of_depthBound (hR : presents (· ≤ 2) false rows) {E : ℕ → Ord}
    (hD : DepthBound rows E) (n : ℕ) (hn : 1 ≤ n) (r c b : Ord) (hrc : r < c) (hcb : c < b)
    (_hr : rows 1 r (b + (n : Ord))) (hc : rows 1 c (b + (n : Ord))) (h2 : rows 2 c b) :
    (⨆ k, E k) ≤ c ∧ (⨆ k, E k) < b := by
  have h1' : (· ≤ 2) (1 : ℕ) := by decide
  have hle : b + 1 ≤ b + (n : Ord) := by
    have : (1 : Ord) ≤ (n : Ord) := by exact_mod_cast hn
    exact add_le_add le_rfl this
  have h1 : rows 1 c (b + 1) :=
    rowOne_between hR h1' (hcb.le.trans le_self_add) hle hc
  have := iSup_le_source_of_depthBound hR hD hrc hcb h2 h1
  exact ⟨this, this.trans_lt hcb⟩

/-- **`⨆ k, E k < B(1)`** under a depth bound `E`. -/
theorem iSup_lt_sibling_one_of_depthBound (hR : presents (· ≤ 2) false rows) {E : ℕ → Ord}
    (hD : DepthBound rows E) : (⨆ k, E k) < B 1 := by
  obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := value_pair hR 1
  have h := (exclusion_of_depthBound hR hD 1 le_rfl r c b hrc hcb hr hc hp).2
  rw [hv]
  exact h.trans_le le_self_add

/-- **The instance `E k = ε_k`.**  If every depth-`(k+1)` nest has top at least `ε_k`, then
`ε_ω < B(1)`; in particular `σ ≠ ε_ω`.  The hypothesis is the missing lemma. -/
theorem epsilon_omega_lt_sibling_one_of_depthBound (hR : presents (· ≤ 2) false rows)
    (hD : DepthBound rows (fun k => ε_ (k : Ord))) : ε_ ω < B 1 := by
  have h := iSup_lt_sibling_one_of_depthBound hR hD
  rwa [apply_omega0_of_isNormal (isNormal_veblen 1)] at h

/-- Under the same hypothesis, `ε_ω < σ`. -/
theorem epsilon_omega_lt_sigma_of_depthBound (hR : presents (· ≤ 2) false rows)
    (hD : DepthBound rows (fun k => ε_ (k : Ord))) :
    ε_ ω < RnLimitIterationCode.iterationSup :=
  (epsilon_omega_lt_sibling_one_of_depthBound hR hD).trans
    (RnLimitIterationCode.value_lt_iterationSup hR 1)

/-- The case `k = 0` of the depth bound for `E k = ε_k` holds. -/
theorem depthBound_epsilon_zero (hR : presents (· ≤ 2) false rows) {u : Ord} {x : ℕ → Ord}
    (h : NestOn rows 1 u x) : ε_ ((0 : ℕ) : Ord) ≤ x 1 := by
  have h1 := depth_one_top hR h
  have h2 : ε₀ ≤ ε₀ * (ω + 1) := by
    simpa only [mul_one] using mul_le_mul' (le_refl ε₀) (le_add_self (a := (1 : Ord)) (b := ω))
  simpa using h2.trans h1

/-! ### 5. The least nest tops `T k`, unconditionally below `B(1)` -/

/-- Dropping the outer pair of a depth-`(k+1)` nest leaves a depth-`k` nest above `x 0`. -/
theorem NestOn.unwrap {k : ℕ} {u : Ord} {x : ℕ → Ord} (hx : NestOn rows (k + 1) u x) :
    NestOn rows k (x 0) (fun i => x (i + 2)) := by
  have hy : NestOn rows k u (fun i => x (i + 2)) :=
    ⟨fun j hj => hx.1 (j + 1) (by omega), fun j hj => hx.2 (j + 1) (by omega)⟩
  refine ⟨fun j hj => ⟨(hy.1 j hj).1, (hy.1 j hj).2.1, ?_⟩, hy.2⟩
  have h02 : x 0 < x 2 := (hx.2 0 (by omega)).1
  exact h02.trans_le (hy.outer j hj).1

/-- `T k`: the least top (outermost target) of a depth-`(k+1)` nest. -/
noncomputable def nestTop (rows : Rows) (k : ℕ) : Ord :=
  sInf {t | ∃ u x, NestOn rows (k + 1) u x ∧ x 1 = t}

theorem nestTop_le {k : ℕ} {u : Ord} {x : ℕ → Ord} (h : NestOn rows (k + 1) u x) :
    nestTop rows k ≤ x 1 :=
  csInf_le' ⟨u, x, h, rfl⟩

/-- Nests of every depth exist (below the source of the `B(1)`-pair). -/
theorem exists_nest (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ∃ u x, NestOn rows (k + 1) u x ∧ x 1 < B 1 := by
  obtain ⟨r, c, b, hrc, hcb, -, hc, hp, hv⟩ := value_pair hR 1
  have h1 : rows 1 c (b + 1) := by simpa using hc
  obtain ⟨x, hx, hN⟩ := (nest_lemma hR hcb hp h1 (k + 1)).1 r hrc
  refine ⟨r, x, hN, ?_⟩
  rw [hv]
  exact (hx 1 (by omega)).trans (hcb.trans_le le_self_add)

theorem nestTop_attained (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ∃ u x, NestOn rows (k + 1) u x ∧ x 1 = nestTop rows k := by
  obtain ⟨u, x, h, -⟩ := exists_nest hR k
  exact csInf_mem (s := {t | ∃ u x, NestOn rows (k + 1) u x ∧ x 1 = t}) ⟨x 1, u, x, h, rfl⟩

/-- `DepthBound rows E` says exactly `E k ≤ T k` for all `k`. -/
theorem depthBound_iff (hR : presents (· ≤ 2) false rows) (E : ℕ → Ord) :
    DepthBound rows E ↔ ∀ k, E k ≤ nestTop rows k := by
  constructor
  · intro h k
    obtain ⟨u, x, hN, hx⟩ := nestTop_attained hR k
    rw [← hx]; exact h k u x hN
  · intro h k u x hN
    exact (h k).trans (nestTop_le hN)

/-- **`ε₀·(ω+1) ≤ T 0`.** -/
theorem epsilon_mul_le_nestTop_zero (hR : presents (· ≤ 2) false rows) :
    ε₀ * (ω + 1) ≤ nestTop rows 0 := by
  obtain ⟨u, x, hN, hx⟩ := nestTop_attained hR 0
  rw [← hx]; exact depth_one_top hR hN

/-- **`T k < T (k+1)`.** -/
theorem nestTop_lt_succ (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    nestTop rows k < nestTop rows (k + 1) := by
  obtain ⟨u, x, hN, hx⟩ := nestTop_attained hR (k + 1)
  have h31 : x 3 < x 1 := (hN.2 0 (by omega)).2
  rw [← hx]
  exact (nestTop_le hN.unwrap).trans_lt h31

/-- **`T k < B(1)` for every `k`, and `⨆ k, T k < B(1)`** (unconditional). -/
theorem iSup_nestTop_lt_sibling_one (hR : presents (· ≤ 2) false rows) :
    (⨆ k, nestTop rows k) < B 1 :=
  iSup_lt_sibling_one_of_depthBound hR (fun _ _ _ h => nestTop_le h)

theorem nestTop_lt_sibling_one (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    nestTop rows k < B 1 :=
  (Ordinal.le_iSup (fun k => nestTop rows k) k).trans_lt (iSup_nestTop_lt_sibling_one hR)

end LogicUnity.CrossRepo.RnNest

#print axioms LogicUnity.CrossRepo.RnNest.depthBound_iff
#print axioms LogicUnity.CrossRepo.RnNest.epsilon_mul_le_nestTop_zero
#print axioms LogicUnity.CrossRepo.RnNest.nestTop_lt_succ
#print axioms LogicUnity.CrossRepo.RnNest.iSup_nestTop_lt_sibling_one
#print axioms LogicUnity.CrossRepo.RnNest.nestTop_lt_sibling_one
#print axioms LogicUnity.CrossRepo.RnNest.NestIn.reflect
#print axioms LogicUnity.CrossRepo.RnNest.NestIn.lift
#print axioms LogicUnity.CrossRepo.RnNest.nest_lemma
#print axioms LogicUnity.CrossRepo.RnNest.nest_inside
#print axioms LogicUnity.CrossRepo.RnNest.nest_outer
#print axioms LogicUnity.CrossRepo.RnNest.depth_one_top
#print axioms LogicUnity.CrossRepo.RnNest.depth_one_source
#print axioms LogicUnity.CrossRepo.RnNest.depthBound_lt_source
#print axioms LogicUnity.CrossRepo.RnNest.exclusion_of_depthBound
#print axioms LogicUnity.CrossRepo.RnNest.iSup_lt_sibling_one_of_depthBound
#print axioms LogicUnity.CrossRepo.RnNest.epsilon_omega_lt_sibling_one_of_depthBound
#print axioms LogicUnity.CrossRepo.RnNest.epsilon_omega_lt_sigma_of_depthBound
#print axioms LogicUnity.CrossRepo.RnNest.depthBound_epsilon_zero
