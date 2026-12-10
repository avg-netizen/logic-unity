import LogicUnity.TrackC.ProofsReal
import LogicUnity.Lanes.AstraC.OrbitRecurrence

/-!
# LogicUnity.TrackC.ProofsAlternation

The alternation principle for upper triangular interpretations, in every dimension
(C-R15).  For an upper triangular interpretation of dimension `d` and words `p, u, x, y`,
the sequence `g j = V(p uʲ x) − V(p uʲ y)` cannot alternate in sign over `d + 1`
consecutive exponents with the last sign strict.  Hence a chain of `d + 1` derivations of
alternating direction between `p uʲ x` and `p uʲ y`, the last one using every rule,
excludes a strict rule (`triangular_no_strict_of_chain`).  The same holds for real
combinations of several suffixes with coefficients of sum zero
(`triangular_alternation_sum`).

The proof does not use Cayley–Hamilton: for an upper triangular matrix `U`, the operator
`U − U m m` maps vectors supported on the first `m + 1` coordinates to vectors supported
on the first `m`, and on the sequences this is `g ↦ (j ↦ g (j+1) − U m m * g j)`.

`dim3_upper_triangular_real'` is the instance `d = 3` with the four derivations of the
lane `AstraC` (3 → 5, 9 → 5, 9 → 17, 33 → 17).
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-- The word `u` repeated `k` times. -/
def wpow (u : List Sym) : ℕ → List Sym
  | 0 => []
  | k + 1 => u ++ wpow u k

theorem MatrixInterp.eval_wpow (I : MatrixInterp d) (u : List Sym) (k : ℕ) :
    I.eval (wpow u k) = I.eval u ^ k := by
  induction k with
  | zero => simp [wpow, MatrixInterp.eval]
  | succ k ih => rw [wpow, I.eval_append, ih, pow_succ']

/-- Words of an upper triangular interpretation are upper triangular. -/
theorem MatrixInterp.eval_upper (I : MatrixInterp d) (h : I.IsUpperTriangular) (w : List Sym) :
    ∀ i j : Fin (d + 1), j < i → I.eval w i j = 0 := by
  induction w with
  | nil =>
    intro i j hij
    simp [MatrixInterp.eval, hij.ne']
  | cons σ w ih =>
    intro i j hij
    simp only [MatrixInterp.eval, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [h σ i k hk, zero_mul]
    · rw [ih k j (lt_of_lt_of_le hij (not_lt.1 hk)), mul_zero]

/-! ### The abstract statement -/

/-- Vectors supported on the first `m` coordinates. -/
def Supp (m : ℕ) (v : Fin (d + 1) → ℝ) : Prop := ∀ i : Fin (d + 1), m ≤ i.val → v i = 0

/-- The scalar sequence `k ↦ l · Uᵏ v`. -/
def sq (l : Fin (d + 1) → ℝ) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (k : ℕ) : ℝ := l ⬝ᵥ ((U ^ k) *ᵥ v)

theorem sq_step (l : Fin (d + 1) → ℝ) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (μ : ℝ) (k : ℕ) :
    sq l U (μ • v - U *ᵥ v) k = μ * sq l U v k - sq l U v (k + 1) := by
  unfold sq
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]

theorem supp_step {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hU : ∀ i j, j < i → U i j = 0)
    {m : ℕ} (hm : m < d + 1) {v : Fin (d + 1) → ℝ} (hv : Supp (m + 1) v) :
    Supp m (U ⟨m, hm⟩ ⟨m, hm⟩ • v - U *ᵥ v) := by
  intro i hi
  have hsum : (U *ᵥ v) i = U i i * v i := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_single i
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hU i j h, zero_mul]
      · rw [hv j (by have : i.val < j.val := h; omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsum]
  rcases Nat.eq_or_lt_of_le hi with h | h
  · have e : i = ⟨m, hm⟩ := Fin.ext h.symm
    rw [e]; ring
  · rw [hv i (by omega)]; ring

/-- **The alternation principle.**  If `U` is upper triangular with non-negative diagonal
and `v` is supported on the first `m` coordinates, the sequence `l · Uʲ v` cannot have
`(-1)ʲ g j ≥ 0` for `j < m` and `(-1)ᵐ g m > 0`. -/
theorem alternation (l : Fin (d + 1) → ℝ) {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hU : ∀ i j, j < i → U i j = 0) (hpos : ∀ i, 0 ≤ U i i) :
    ∀ m, m ≤ d + 1 → ∀ v : Fin (d + 1) → ℝ, Supp m v →
      (∀ j < m, 0 ≤ (-1 : ℝ) ^ j * sq l U v j) → (-1 : ℝ) ^ m * sq l U v m ≤ 0 := by
  intro m
  induction m with
  | zero =>
    intro _ v hv _
    have e : v = 0 := funext fun i => hv i (Nat.zero_le _)
    simp [sq, e]
  | succ m ih =>
    intro hm v hv h
    have hm' : m < d + 1 := hm
    have hμ := hpos ⟨m, hm'⟩
    have key := ih (Nat.le_of_lt hm') _ (supp_step hU hm' hv) (by
      intro j hj
      rw [sq_step]
      have h1 := h j (Nat.lt_succ_of_lt hj)
      have h2 := h (j + 1) (Nat.succ_lt_succ hj)
      rw [pow_succ] at h2
      have e : (-1 : ℝ) ^ j * (U ⟨m, hm'⟩ ⟨m, hm'⟩ * sq l U v j - sq l U v (j + 1)) =
          U ⟨m, hm'⟩ ⟨m, hm'⟩ * ((-1) ^ j * sq l U v j) + (-1) ^ j * (-1) * sq l U v (j + 1) := by
        ring
      rw [e]
      exact add_nonneg (mul_nonneg hμ h1) h2)
    rw [sq_step] at key
    have h1 := mul_nonneg hμ (h m (Nat.lt_succ_self m))
    rw [pow_succ]
    have e : (-1 : ℝ) ^ m * (U ⟨m, hm'⟩ ⟨m, hm'⟩ * sq l U v m - sq l U v (m + 1)) =
        U ⟨m, hm'⟩ ⟨m, hm'⟩ * ((-1) ^ m * sq l U v m) + (-1) ^ m * (-1) * sq l U v (m + 1) := by
      ring
    rw [e] at key
    linarith

/-! ### Interpretations -/

/-- The value of a word: the top-right entry. -/
def MatrixInterp.val (I : MatrixInterp d) (w : List Sym) : ℝ := I.eval w 0 (Fin.last d)

theorem val_sq (I : MatrixInterp d) (p u x : List Sym) (k : ℕ) :
    I.val (p ++ wpow u k ++ x) =
      sq (fun i => I.eval p 0 i) (I.eval u) (fun j => I.eval x j (Fin.last d)) k := by
  unfold MatrixInterp.val sq
  rw [I.eval_append, I.eval_append, I.eval_wpow, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec]

/-- **Alternation for upper triangular interpretations, every dimension.**  The
differences `V(p uʲ x) − V(p uʲ y)` cannot alternate weakly for `j < d` and strictly
continue at `j = d`. -/
theorem triangular_alternation (I : MatrixInterp d) (ht : I.IsUpperTriangular)
    (p u x y : List Sym)
    (h : ∀ j < d, 0 ≤ (-1 : ℝ) ^ j *
      (I.val (p ++ wpow u j ++ x) - I.val (p ++ wpow u j ++ y))) :
    (-1 : ℝ) ^ d * (I.val (p ++ wpow u d ++ x) - I.val (p ++ wpow u d ++ y)) ≤ 0 := by
  let l : Fin (d + 1) → ℝ := fun i => I.eval p 0 i
  let v : Fin (d + 1) → ℝ := fun j => I.eval x j (Fin.last d) - I.eval y j (Fin.last d)
  have e : ∀ k, I.val (p ++ wpow u k ++ x) - I.val (p ++ wpow u k ++ y) = sq l (I.eval u) v k := by
    intro k
    rw [val_sq, val_sq]
    unfold sq
    rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    rfl
  have hv : Supp d v := by
    intro i hi
    have ei : i = Fin.last d := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    simp only [v]
    rw [ei, I.eval_bottom x (Fin.last d), I.eval_bottom y (Fin.last d)]
    simp
  have := alternation l (I.eval_upper ht u) (fun i => I.eval_nonneg u i i) d (Nat.le_succ d) v hv
    (fun j hj => by rw [← e]; exact h j hj)
  rw [← e] at this
  exact this

/-- **Chains.**  In dimension `d`, a chain of `d + 1` derivations of alternating direction
between `p uʲ x` and `p uʲ y` (`j = 0, …, d`; from `x` to `y` at even `j`), the last of
them replayed and using every rule, excludes a strict rule in every upper triangular
interpretation with first diagonal entries at least 1. -/
theorem triangular_no_strict_of_chain (I : MatrixInterp d) (ht : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (p u x y : List Sym)
    (heven : ∀ j < d, j % 2 = 0 → Rewrites (p ++ wpow u j ++ x) (p ++ wpow u j ++ y))
    (hodd : ∀ j < d, j % 2 = 1 → Rewrites (p ++ wpow u j ++ y) (p ++ wpow u j ++ x))
    (path : List (Rule × ℕ)) (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path)
    (hlast_even : d % 2 = 0 →
      runDerivation path (p ++ wpow u d ++ x) = some (p ++ wpow u d ++ y))
    (hlast_odd : d % 2 = 1 →
      runDerivation path (p ++ wpow u d ++ y) = some (p ++ wpow u d ++ x)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  have key := triangular_alternation I ht p u x y (by
    intro j hj
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow, one_mul]
      exact sub_nonneg.mpr (I.rewrites_matGE hw (heven j hj (Nat.even_iff.1 he)) 0 (Fin.last d))
    · rw [ho.neg_one_pow]
      have := I.rewrites_matGE hw (hodd j hj (Nat.odd_iff.1 ho)) 0 (Fin.last d)
      unfold MatrixInterp.val
      linarith)
  rcases Nat.even_or_odd d with he | ho
  · rw [he.neg_one_pow, one_mul] at key
    exact no_strict_of_cert I hw h00 path _ _ (hlast_even (Nat.even_iff.1 he)) pos hmem
      (sub_nonpos.mp key)
  · rw [ho.neg_one_pow] at key
    refine no_strict_of_cert I hw h00 path _ _ (hlast_odd (Nat.odd_iff.1 ho)) pos hmem ?_
    unfold MatrixInterp.val at key
    linarith

/-! ### Arbitrary levels -/

/-- Sequences annihilated by a product of `n` factors `E − lam`, `lam ≥ 0` (`E` the shift). -/
def Ann : ℕ → (ℕ → ℝ) → Prop
  | 0, g => ∀ k, g k = 0
  | n + 1, g => ∃ lam : ℝ, 0 ≤ lam ∧ Ann n (fun k => g (k + 1) - lam * g k)

theorem ann_neg : ∀ (n : ℕ) (g : ℕ → ℝ), Ann n g → Ann n (fun k => -g k)
  | 0, g, h => fun k => by simp [h k]
  | n + 1, g, ⟨lam, hl, h⟩ => ⟨lam, hl, by
      have e : (fun k => -g (k + 1) - lam * -g k) = fun k => -(g (k + 1) - lam * g k) := by
        funext k; ring
      rw [e]
      exact ann_neg n _ h⟩

/-- Discrete Rolle, without division: if `σ g` is `≤ 0` at `a` and all `σ (g (m+1) − lam g m)`
are negative on `[a, b)`, then `σ g` is negative at `b`. -/
theorem rolle_neg {g : ℕ → ℝ} {lam σ : ℝ} (hl : 0 ≤ lam) {a : ℕ} (ha : σ * g a ≤ 0) :
    ∀ b, a < b → (∀ m, a ≤ m → m < b → σ * (g (m + 1) - lam * g m) < 0) → σ * g b < 0 := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hab hm
    have hb : σ * g b ≤ 0 := by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hab) with e | e
      · rw [← e]; exact ha
      · exact (ih e (fun m h1 h2 => hm m h1 (Nat.lt_succ_of_lt h2))).le
    have := hm b (Nat.lt_succ_iff.1 hab) (Nat.lt_succ_self b)
    nlinarith [mul_nonneg hl (neg_nonneg.2 hb)]

theorem rolle_nonpos {g : ℕ → ℝ} {lam σ : ℝ} (hl : 0 ≤ lam) {a : ℕ} (ha : σ * g a ≤ 0) :
    ∀ b, a < b → (∀ m, a ≤ m → m < b → σ * (g (m + 1) - lam * g m) ≤ 0) → σ * g b ≤ 0 := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hab hm
    have hb : σ * g b ≤ 0 := by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hab) with e | e
      · rw [← e]; exact ha
      · exact ih e (fun m h1 h2 => hm m h1 (Nat.lt_succ_of_lt h2))
    have := hm b (Nat.lt_succ_iff.1 hab) (Nat.lt_succ_self b)
    nlinarith [mul_nonneg hl (neg_nonneg.2 hb)]

/-- **Alternation at arbitrary levels.**  A sequence annihilated by `n` factors `E − lam`,
`lam ≥ 0`, cannot alternate weakly at levels `ks 0 < … < ks (n-1)` and strictly continue
at a level `ks n > ks (n-1)`. -/
theorem ann_alternation : ∀ (n : ℕ) (g : ℕ → ℝ), Ann n g → ∀ ks : ℕ → ℕ,
    (∀ i < n, ks i < ks (i + 1)) → (∀ i < n, 0 ≤ (-1 : ℝ) ^ i * g (ks i)) →
    (-1 : ℝ) ^ n * g (ks n) ≤ 0
  | 0, g, h, ks, _, _ => by simp [h (ks 0)]
  | n + 1, g, ⟨lam, hl, hA⟩, ks, hk, hs => by
    by_contra hcon
    have hcon : 0 < (-1 : ℝ) ^ (n + 1) * g (ks (n + 1)) := not_le.1 hcon
    have H : ∀ i, ∃ m, i ≤ n → (ks i ≤ m ∧ m < ks (i + 1) ∧
        0 ≤ (-1 : ℝ) ^ (i + 1) * (g (m + 1) - lam * g m) ∧
        (i = n → 0 < (-1 : ℝ) ^ (i + 1) * (g (m + 1) - lam * g m))) := by
      intro i
      by_cases hi : i ≤ n
      · have ha : (-1 : ℝ) ^ (i + 1) * g (ks i) ≤ 0 := by
          have := hs i (Nat.lt_succ_of_le hi)
          rw [pow_succ]; linarith
        rcases Nat.eq_or_lt_of_le hi with e | e
        · -- the last interval: strict
          subst e
          by_contra hno
          have hall : ∀ m, ks i ≤ m → m < ks (i + 1) →
              (-1 : ℝ) ^ (i + 1) * (g (m + 1) - lam * g m) ≤ 0 := by
            intro m h1 h2
            by_contra hpos
            exact hno ⟨m, fun _ => ⟨h1, h2, (not_le.1 hpos).le, fun _ => not_le.1 hpos⟩⟩
          have := rolle_nonpos hl ha (ks (i + 1)) (hk i (Nat.lt_succ_self i)) hall
          linarith
        · by_contra hno
          have hall : ∀ m, ks i ≤ m → m < ks (i + 1) →
              (-1 : ℝ) ^ (i + 1) * (g (m + 1) - lam * g m) < 0 := by
            intro m h1 h2
            by_contra hpos
            exact hno ⟨m, fun _ => ⟨h1, h2, not_lt.1 hpos, fun h => absurd h (Nat.ne_of_lt e)⟩⟩
          have := rolle_neg hl ha (ks (i + 1)) (hk i (Nat.lt_succ_of_lt e)) hall
          have := hs (i + 1) (Nat.succ_lt_succ e)
          linarith
      · exact ⟨0, fun h => absurd h hi⟩
    choose ms hms using H
    have key := ann_alternation n _ (ann_neg n _ hA) ms
      (fun i hi => lt_of_lt_of_le (hms i (Nat.le_of_lt hi)).2.1 (hms (i + 1) hi).1)
      (fun i hi => by
        have := (hms i (Nat.le_of_lt hi)).2.2.1
        rw [pow_succ] at this
        linarith)
    have := (hms n (Nat.le_refl n)).2.2.2 rfl
    rw [pow_succ] at this
    linarith

theorem sq_step' (l : Fin (d + 1) → ℝ) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v : Fin (d + 1) → ℝ) (μ : ℝ) (k : ℕ) :
    sq l U (U *ᵥ v - μ • v) k = sq l U v (k + 1) - μ * sq l U v k := by
  unfold sq
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]

/-- The sequences `l · Uᵏ v` of an upper triangular matrix with non-negative diagonal, `v`
supported on the first `m` coordinates, are annihilated by `m` factors. -/
theorem ann_sq (l : Fin (d + 1) → ℝ) {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hU : ∀ i j, j < i → U i j = 0) (hpos : ∀ i, 0 ≤ U i i) :
    ∀ m, m ≤ d + 1 → ∀ v : Fin (d + 1) → ℝ, Supp m v → Ann m (sq l U v) := by
  intro m
  induction m with
  | zero =>
    intro _ v hv k
    have e : v = 0 := funext fun i => hv i (Nat.zero_le _)
    simp [sq, e]
  | succ m ih =>
    intro hm v hv
    have hm' : m < d + 1 := hm
    refine ⟨U ⟨m, hm'⟩ ⟨m, hm'⟩, hpos _, ?_⟩
    have hs : Supp m (U *ᵥ v - U ⟨m, hm'⟩ ⟨m, hm'⟩ • v) := by
      intro i hi
      have := supp_step hU hm' hv i hi
      simp only [Pi.sub_apply] at this ⊢
      linarith
    have := ih (Nat.le_of_lt hm') _ hs
    have e : (fun k => sq l U v (k + 1) - U ⟨m, hm'⟩ ⟨m, hm'⟩ * sq l U v k) =
        sq l U (U *ᵥ v - U ⟨m, hm'⟩ ⟨m, hm'⟩ • v) := by
      funext k; rw [sq_step']
    rw [e]
    exact this

/-- **Alternation at arbitrary levels, upper triangular interpretations.**  For levels
`ks 0 < ks 1 < … < ks d`, the differences `V(p u^(ks j) x) − V(p u^(ks j) y)` cannot
alternate weakly for `j < d` and strictly continue at `j = d`. -/
theorem triangular_alternation_levels (I : MatrixInterp d) (ht : I.IsUpperTriangular)
    (p u x y : List Sym) (ks : ℕ → ℕ) (hk : ∀ i < d, ks i < ks (i + 1))
    (h : ∀ j < d, 0 ≤ (-1 : ℝ) ^ j *
      (I.val (p ++ wpow u (ks j) ++ x) - I.val (p ++ wpow u (ks j) ++ y))) :
    (-1 : ℝ) ^ d * (I.val (p ++ wpow u (ks d) ++ x) - I.val (p ++ wpow u (ks d) ++ y)) ≤ 0 := by
  let l : Fin (d + 1) → ℝ := fun i => I.eval p 0 i
  let v : Fin (d + 1) → ℝ := fun j => I.eval x j (Fin.last d) - I.eval y j (Fin.last d)
  have e : ∀ k, I.val (p ++ wpow u k ++ x) - I.val (p ++ wpow u k ++ y) = sq l (I.eval u) v k := by
    intro k
    rw [val_sq, val_sq]
    unfold sq
    rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    rfl
  have hv : Supp d v := by
    intro i hi
    have ei : i = Fin.last d := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    simp only [v]
    rw [ei, I.eval_bottom x (Fin.last d), I.eval_bottom y (Fin.last d)]
    simp
  have hA := ann_sq l (I.eval_upper ht u) (fun i => I.eval_nonneg u i i) d (Nat.le_succ d) v hv
  have := ann_alternation d _ hA ks hk (fun j hj => by rw [← e]; exact h j hj)
  rw [← e] at this
  exact this

/-! ### Sums of comparisons -/

theorem sq_add (l : Fin (d + 1) → ℝ) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (v w : Fin (d + 1) → ℝ) (k : ℕ) : sq l U (v + w) k = sq l U v k + sq l U w k := by
  unfold sq; rw [Matrix.mulVec_add, dotProduct_add]

theorem sq_smul (l : Fin (d + 1) → ℝ) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (c : ℝ) (v : Fin (d + 1) → ℝ) (k : ℕ) : sq l U (c • v) k = c * sq l U v k := by
  unfold sq; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- A real combination of the values of the words `p uᵏ x`, `x` ranging over a list of
suffixes with coefficients. -/
def comb (I : MatrixInterp d) (p u : List Sym) (L : List (ℝ × List Sym)) (k : ℕ) : ℝ :=
  (L.map fun cx => cx.1 * I.val (p ++ wpow u k ++ cx.2)).sum

def combVec (I : MatrixInterp d) (L : List (ℝ × List Sym)) : Fin (d + 1) → ℝ :=
  fun j => (L.map fun cx => cx.1 * I.eval cx.2 j (Fin.last d)).sum

theorem comb_sq (I : MatrixInterp d) (p u : List Sym) (L : List (ℝ × List Sym)) (k : ℕ) :
    comb I p u L k = sq (fun i => I.eval p 0 i) (I.eval u) (combVec I L) k := by
  induction L with
  | nil =>
    have e0 : combVec I [] = 0 := by funext j; simp [combVec]
    simp [comb, e0, sq]
  | cons cx L ih =>
    have e : combVec I (cx :: L) =
        cx.1 • (fun j => I.eval cx.2 j (Fin.last d)) + combVec I L := by
      funext j; simp [combVec]
    rw [e, sq_add, sq_smul, ← ih, ← val_sq]
    simp [comb]

theorem combVec_last (I : MatrixInterp d) (L : List (ℝ × List Sym)) :
    combVec I L (Fin.last d) = (L.map Prod.fst).sum := by
  induction L with
  | nil => simp [combVec]
  | cons cx L ih =>
    have e : combVec I (cx :: L) (Fin.last d) =
        cx.1 * I.eval cx.2 (Fin.last d) (Fin.last d) + combVec I L (Fin.last d) := by
      simp [combVec]
    rw [e, ih, I.eval_bottom cx.2 (Fin.last d)]
    simp

/-- **Alternation for sums** (flows).  A combination of the values of words `p uʲ xᵢ`
with coefficients of sum zero cannot alternate weakly for `j < d` and strictly continue
at `j = d`. -/
theorem triangular_alternation_sum (I : MatrixInterp d) (ht : I.IsUpperTriangular)
    (p u : List Sym) (L : List (ℝ × List Sym)) (hL : (L.map Prod.fst).sum = 0)
    (h : ∀ j < d, 0 ≤ (-1 : ℝ) ^ j * comb I p u L j) :
    (-1 : ℝ) ^ d * comb I p u L d ≤ 0 := by
  have hv : Supp d (combVec I L) := by
    intro i hi
    have ei : i = Fin.last d := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    rw [ei, combVec_last, hL]
  have := alternation (fun i => I.eval p 0 i) (I.eval_upper ht u) (fun i => I.eval_nonneg u i i)
    d (Nat.le_succ d) (combVec I L) hv (fun j hj => by rw [← comb_sq]; exact h j hj)
  rw [← comb_sq] at this
  exact this

/-! ### The instance `d = 3` -/

open LogicUnity.Lanes.AstraC in
/-- Real upper triangular dimension 3, from the general chain theorem and the four
derivations 3 → 5, 9 → 5, 9 → 17, 33 → 17. -/
theorem dim3_upper_triangular_real' (I : MatrixInterp 3) (ht : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) : ∀ r, ¬ I.StrictlyOrients r := by
  obtain ⟨h01, h21, h23, h43⟩ := four_runs
  refine triangular_no_strict_of_chain I ht hw h00 [.lmark] [.f] [.t, .rmark] [.f, .t, .rmark]
    ?_ ?_ path33to17 path33pos path33mem (fun h => by omega) (fun _ => h43)
  · intro j hj hp
    have : j = 0 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · exact runDerivation_sound _ _ _ h01
    · exact runDerivation_sound _ _ _ h23
  · intro j hj hp
    have : j = 1 := by omega
    subst this
    exact runDerivation_sound _ _ _ h21

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.alternation
#print axioms LogicUnity.TrackC.triangular_alternation
#print axioms LogicUnity.TrackC.ann_alternation
#print axioms LogicUnity.TrackC.triangular_alternation_levels
#print axioms LogicUnity.TrackC.triangular_alternation_sum
#print axioms LogicUnity.TrackC.triangular_no_strict_of_chain
#print axioms LogicUnity.TrackC.dim3_upper_triangular_real'
