import LogicUnity.CrossRepo.RnInitialReduct

/-!
# R3FirstReduct

General initial-reduct law for the `presents` semantics: if the top row
`n+1` of a presentation of rows `≤ n+1` is equality below `T`, then rows
`0..n` agree, at every target `≤ T`, with any presentation of rows `≤ n`
(same additivity flag). This is Wilken's Lemma 21.7.5 ("A glimpse of
Σ₃-elementarity", 2020, p. 426) in the case `m = n+1`, phrased with a
target threshold rather than "the least β".

The case `n = 1` is `RnInitialReduct.first_agreement_of_diagonal`. The case
`n = 2` (pure R₃ against pure R₂) is `lower_two_agreement_of_rowTargets`.
-/

namespace LogicUnity.CrossRepo.R3FirstReduct

open Ordinal OriginalProblems.Patterns
open Proofs.N27

/-- Replace the atom of row `t` by equality. -/
def eraseTop (t : ℕ) : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .row k i j => if k = t then .eqn i j else .row k i j
  | .add i j l => .add i j l
  | .neg p => .neg (eraseTop t p)
  | .conj p q => .conj (eraseTop t p) (eraseTop t q)

/-- Replace the atom of row `t` by falsity (it is not in the smaller language). -/
def maskTop (t : ℕ) : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .row k i j => if k = t then .neg (.eqn i i) else .row k i j
  | .add i j l => .add i j l
  | .neg p => .neg (maskTop t p)
  | .conj p q => .conj (maskTop t p) (maskTop t q)

theorem eraseTop_scope (t : ℕ) (p : Matrix) (m : ℕ) (hs : p.inScope m) :
    (eraseTop t p).inScope m := by
  induction p with
  | eqn i j => exact hs
  | le i j => exact hs
  | row k i j =>
      by_cases hk : k = t <;> simpa [eraseTop, hk, Matrix.inScope] using hs
  | add i j l => exact hs
  | neg p ih => exact ih hs
  | conj p q ihp ihq => exact ⟨ihp hs.1, ihq hs.2⟩

theorem maskTop_scope (t : ℕ) (p : Matrix) (m : ℕ) (hs : p.inScope m) :
    (maskTop t p).inScope m := by
  induction p with
  | eqn i j => exact hs
  | le i j => exact hs
  | row k i j =>
      by_cases hk : k = t
      · exact (by simpa [maskTop, hk, Matrix.inScope] using
          (show i < m ∧ i < m from ⟨hs.1, hs.1⟩))
      · simpa [maskTop, hk, Matrix.inScope] using hs
  | add i j l => exact hs
  | neg p ih => exact ih hs
  | conj p q ihp ihq => exact ⟨ihp hs.1, ihq hs.2⟩

theorem eraseTop_eval {n : ℕ} {ad : Bool} {R S : Rows} {B : Ord}
    (hA : AgreeBelow (· ≤ n) R S B)
    (hdiag : ∀ x y, x < B → y < B → (R (n+1) x y ↔ x = y)) :
    ∀ (p : Matrix) (m : ℕ) (v : ℕ → Ord),
      p.inScope m → (∀ i < m, v i < B) →
      (p.eval R (· ≤ n+1) ad v ↔ (eraseTop (n+1) p).eval S (· ≤ n) ad v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .row k i j, m, v, hs, hv => by
      by_cases hk : k = n+1
      · subst k
        simpa [eraseTop, Matrix.eval] using hdiag (v i) (v j) (hv i hs.1) (hv j hs.2)
      · simp only [eraseTop, if_neg hk, Matrix.eval]
        constructor
        · rintro ⟨hk2, hrel⟩
          have hk1 : k ≤ n := by omega
          exact ⟨hk1, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).1 hrel⟩
        · rintro ⟨hk1, hrel⟩
          exact ⟨by omega, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).2 hrel⟩
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .neg p, m, v, hs, hv => not_congr (eraseTop_eval hA hdiag p m v hs hv)
  | .conj p q, m, v, hs, hv =>
      and_congr (eraseTop_eval hA hdiag p m v hs.1 hv)
        (eraseTop_eval hA hdiag q m v hs.2 hv)

theorem maskTop_eval {n : ℕ} {ad : Bool} {R S : Rows} {B : Ord}
    (hA : AgreeBelow (· ≤ n) R S B) :
    ∀ (p : Matrix) (m : ℕ) (v : ℕ → Ord),
      p.inScope m → (∀ i < m, v i < B) →
      (p.eval S (· ≤ n) ad v ↔ (maskTop (n+1) p).eval R (· ≤ n+1) ad v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .row k i j, m, v, hs, hv => by
      by_cases hk : k = n+1
      · subst k
        simp [maskTop, Matrix.eval]
      · simp only [maskTop, if_neg hk, Matrix.eval]
        constructor
        · rintro ⟨hk1, hrel⟩
          exact ⟨by omega, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).2 hrel⟩
        · rintro ⟨hk2, hrel⟩
          have hk1 : k ≤ n := by omega
          exact ⟨hk1, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).1 hrel⟩
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .neg p, m, v, hs, hv => not_congr (maskTop_eval hA p m v hs hv)
  | .conj p q, m, v, hs, hv =>
      and_congr (maskTop_eval hA p m v hs.1 hv)
        (maskTop_eval hA q m v hs.2 hv)

/-- **General initial reduct (Lemma 21.7.5, m = n+1).** If row `n+1` is
diagonal below `T`, then every row `k ≤ n` of `R` agrees with the
corresponding row of any presentation of rows `≤ n`, at every target `≤ T`.
Sources are unrestricted. -/
theorem lower_agreement_of_diagonal {n : ℕ} {ad : Bool} {R S : Rows} {T : Ord}
    (hR : presents (· ≤ n+1) ad R) (hS : presents (· ≤ n) ad S)
    (hdiag : ∀ x y, x < T → y < T → (R (n+1) x y ↔ x = y)) :
    ∀ b, b ≤ T → ∀ k, k ≤ n → ∀ a, (R k a b ↔ S k a b) := by
  intro b
  refine WellFoundedLT.induction
    (motive := fun b => b ≤ T → ∀ k, k ≤ n → ∀ a, (R k a b ↔ S k a b)) b ?_
  intro b ih hb k hk a
  have hA : AgreeBelow (· ≤ n) R S b := fun k' hk' x y _ hy =>
    ih y hy (hy.le.trans hb) k' hk' x
  have hD : ∀ x y, x < b → y < b → (R (n+1) x y ↔ x = y) :=
    fun x y hx hy => hdiag x y (hx.trans_le hb) (hy.trans_le hb)
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a b).trans (hS.1 a b).symm
  rw [hR.2 k hpos (by omega), hS.2 k hpos hk]
  refine and_congr_right fun hab => ?_
  constructor
  · intro h blocks hlen m p hs v hv
    have hstep := h blocks hlen m (maskTop (n+1) p) (maskTop_scope _ p _ hs) v hv
    have hvb : ∀ i < m, v i < b := fun i hi => (hv i hi).trans_le hab
    exact (RnInitialReduct.sigma_translate (maskTop_eval hA p) blocks a m v hab hs hvb).trans
      (hstep.trans (RnInitialReduct.sigma_translate (maskTop_eval hA p) blocks b m v le_rfl
        hs hvb).symm)
  · intro h blocks hlen m p hs v hv
    have hstep := h blocks hlen m (eraseTop (n+1) p) (eraseTop_scope _ p _ hs) v hv
    have hvb : ∀ i < m, v i < b := fun i hi => (hv i hi).trans_le hab
    exact (RnInitialReduct.sigma_translate (eraseTop_eval hA hD p) blocks a m v hab hs hvb).trans
      (hstep.trans (RnInitialReduct.sigma_translate (eraseTop_eval hA hD p) blocks b m v le_rfl
        hs hvb).symm)

/-- Every proper row-`j` pair has target at least `T`. -/
def RowTargetsAbove (R : Rows) (j : ℕ) (T : Ord) : Prop :=
  ∀ p q, p < q → R j p q → T ≤ q

/-- A target threshold for row `n+1` makes that row diagonal below it. -/
theorem diagonal_of_rowTargets {n : ℕ} {ad : Bool} {R : Rows} {T : Ord}
    (hR : presents (· ≤ n+1) ad R) (hT : RowTargetsAbove R (n+1) T)
    (x y : Ord) (_hx : x < T) (hy : y < T) :
    R (n+1) x y ↔ x = y := by
  constructor
  · intro hxy
    have hle : x ≤ y := ((hR.2 (n+1) (by omega) le_rfl x y).1 hxy).1
    by_contra hne
    exact hy.not_ge (hT x y (lt_of_le_of_ne hle hne) hxy)
  · rintro rfl
    exact (hR.2 (n+1) (by omega) le_rfl x x).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem lower_agreement_of_rowTargets {n : ℕ} {ad : Bool} {R S : Rows} {T : Ord}
    (hR : presents (· ≤ n+1) ad R) (hS : presents (· ≤ n) ad S)
    (hT : RowTargetsAbove R (n+1) T) :
    ∀ b, b ≤ T → ∀ k, k ≤ n → ∀ a, (R k a b ↔ S k a b) :=
  lower_agreement_of_diagonal hR hS (diagonal_of_rowTargets hR hT)

/-- **R₃ initial reduct.** Below (and at) a threshold for proper row-3
targets, rows 1 and 2 of a pure-R₃ presentation agree with the canonical
pure-R₂ presentation. -/
theorem lower_two_agreement_of_rowTargets {R : Rows} {T : Ord}
    (hR : presents (· ≤ 3) false R) (hT : RowTargetsAbove R 3 T) :
    ∀ b, b ≤ T → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ canon (· ≤ 2) false k a b) :=
  lower_agreement_of_rowTargets (n := 2) hR (presents_canon _ _) hT

end LogicUnity.CrossRepo.R3FirstReduct

#print axioms LogicUnity.CrossRepo.R3FirstReduct.lower_agreement_of_diagonal
#print axioms LogicUnity.CrossRepo.R3FirstReduct.lower_two_agreement_of_rowTargets
