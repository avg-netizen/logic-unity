-- Origin: logic-unity, module LogicUnity.CrossRepo.RnInitialReduct; 172 of 206 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnCorrespondenceCap
import LogicUnity.CrossRepo.RnExtentGap
import Proofs.N27.Presents

/-! # RnInitialReduct

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnInitialReduct:
`eraseSecond`, `eraseSecond_scope`, `eraseSecond_eval`, `sigma_translate`, `second_diagonal_of_pairTargets`,
`first_agreement_canon`.
-/

namespace LogicUnity.CrossRepo.RnInitialReduct

open Ordinal OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentGap

open Proofs.N27

/-- Replace the row-2 atom by equality. Other atoms are retained. -/
def eraseSecond : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .row k i j => if k = 2 then .eqn i j else .row k i j
  | .add i j l => .add i j l
  | .neg p => .neg (eraseSecond p)
  | .conj p q => .conj (eraseSecond p) (eraseSecond q)

/-- A row-2 atom is false in the pure-R₁ language; preserve that meaning
when interpreting the formula in the expanded pure-R₂ language. -/
def maskSecond : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .row k i j => if k = 2 then .neg (.eqn i i) else .row k i j
  | .add i j l => .add i j l
  | .neg p => .neg (maskSecond p)
  | .conj p q => .conj (maskSecond p) (maskSecond q)

theorem eraseSecond_scope (p : Matrix) (m : ℕ) (hs : p.inScope m) :
    (eraseSecond p).inScope m := by
  induction p with
  | eqn i j => exact hs
  | le i j => exact hs
  | row k i j =>
      by_cases hk : k = 2 <;> simpa [eraseSecond, hk, Matrix.inScope] using hs
  | add i j l => exact hs
  | neg p ih => exact ih hs
  | conj p q ihp ihq => exact ⟨ihp hs.1, ihq hs.2⟩

theorem maskSecond_scope (p : Matrix) (m : ℕ) (hs : p.inScope m) :
    (maskSecond p).inScope m := by
  induction p with
  | eqn i j => exact hs
  | le i j => exact hs
  | row k i j =>
      by_cases hk : k = 2
      · exact (by simpa [maskSecond, hk, Matrix.inScope] using
          (show i < m ∧ i < m from ⟨hs.1, hs.1⟩))
      · simpa [maskSecond, hk, Matrix.inScope] using hs
  | add i j l => exact hs
  | neg p ih => exact ih hs
  | conj p q ihp ihq => exact ⟨ihp hs.1, ihq hs.2⟩

theorem eraseSecond_eval {R S : Rows} {B : Ord}
    (hA : AgreeBelow (· ≤ 1) R S B)
    (hdiag : ∀ x y, x < B → y < B → (R 2 x y ↔ x = y)) :
    ∀ (p : Matrix) (m : ℕ) (v : ℕ → Ord),
      p.inScope m → (∀ i < m, v i < B) →
      (p.eval R (· ≤ 2) false v ↔ (eraseSecond p).eval S (· ≤ 1) false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .row k i j, m, v, hs, hv => by
      by_cases hk : k = 2
      · subst k
        simpa [eraseSecond, Matrix.eval] using hdiag (v i) (v j) (hv i hs.1) (hv j hs.2)
      · simp only [eraseSecond, if_neg hk, Matrix.eval]
        constructor
        · rintro ⟨hk2, hrel⟩
          have hk1 : k ≤ 1 := by omega
          exact ⟨hk1, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).1 hrel⟩
        · rintro ⟨hk1, hrel⟩
          exact ⟨by omega, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).2 hrel⟩
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .neg p, m, v, hs, hv => not_congr (eraseSecond_eval hA hdiag p m v hs hv)
  | .conj p q, m, v, hs, hv =>
      and_congr (eraseSecond_eval hA hdiag p m v hs.1 hv)
        (eraseSecond_eval hA hdiag q m v hs.2 hv)

theorem maskSecond_eval {R S : Rows} {B : Ord}
    (hA : AgreeBelow (· ≤ 1) R S B) :
    ∀ (p : Matrix) (m : ℕ) (v : ℕ → Ord),
      p.inScope m → (∀ i < m, v i < B) →
      (p.eval S (· ≤ 1) false v ↔ (maskSecond p).eval R (· ≤ 2) false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .row k i j, m, v, hs, hv => by
      by_cases hk : k = 2
      · subst k
        simp [maskSecond, Matrix.eval]
      · simp only [maskSecond, if_neg hk, Matrix.eval]
        constructor
        · rintro ⟨hk1, hrel⟩
          exact ⟨by omega, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).2 hrel⟩
        · rintro ⟨hk2, hrel⟩
          have hk1 : k ≤ 1 := by omega
          exact ⟨hk1, (hA k hk1 _ _ (hv i hs.1) (hv j hs.2)).1 hrel⟩
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .neg p, m, v, hs, hv => not_congr (maskSecond_eval hA p m v hs hv)
  | .conj p q, m, v, hs, hv =>
      and_congr (maskSecond_eval hA p m v hs.1 hv)
        (maskSecond_eval hA q m v hs.2 hv)

/-- Any bounded matrix equivalence lifts through every finite alternating
quantifier prefix, without changing the prefix length. -/
theorem sigma_translate {R S : Rows} {allowed allowed' : ℕ → Prop}
    {additive additive' : Bool} {B : Ord} {p q : Matrix}
    (heval : ∀ (m : ℕ) (v : ℕ → Ord), p.inScope m →
      (∀ i < m, v i < B) →
      (p.eval R allowed additive v ↔ q.eval S allowed' additive' v)) :
    ∀ (blocks : List ℕ) (bound : Ord) (n : ℕ) (v : ℕ → Ord),
      bound ≤ B → p.inScope (blocks.sum + n) → (∀ i < n, v i < B) →
      (sigma R allowed additive bound p blocks v ↔
        sigma S allowed' additive' bound q blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact heval n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_translate heval ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]
        exact lt_of_lt_of_le (ha _) hb
      · simp only [hik, dite_false]
        exact hv _ (by omega)

/-- If row 2 is diagonal below T, the expanded language has the same
first-row relation at every target at most T as any pure-R₁ presentation.
The source coordinate
is unrestricted; a backward pair is false in both presentations. -/
theorem first_agreement_of_diagonal {R S : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false R) (hS : presents (· ≤ 1) false S)
    (hdiag : ∀ x y, x < T → y < T → (R 2 x y ↔ x = y)) :
    ∀ b, b ≤ T → ∀ a, (R 1 a b ↔ S 1 a b) := by
  intro b
  refine WellFoundedLT.induction
    (motive := fun b => b ≤ T → ∀ a, (R 1 a b ↔ S 1 a b)) b ?_
  intro b ih hb a
  have hA : AgreeBelow (· ≤ 1) R S b := by
    intro k hk x y _ hy
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (hR.1 x y).trans (hS.1 x y).symm
    · have hk1 : k = 1 := by omega
      subst k
      exact ih y hy (hy.le.trans hb) x
  have hD : ∀ x y, x < b → y < b → (R 2 x y ↔ x = y) :=
    fun x y hx hy => hdiag x y (hx.trans_le hb) (hy.trans_le hb)
  rw [hR.2 1 (by decide) (by decide), hS.2 1 (by decide) (by decide)]
  refine and_congr_right fun hab => ?_
  constructor
  · intro h blocks hlen n p hs v hv
    have hstep := h blocks hlen n (maskSecond p) (maskSecond_scope p _ hs) v hv
    have hvb : ∀ i < n, v i < b := fun i hi => (hv i hi).trans_le hab
    exact (sigma_translate (maskSecond_eval hA p) blocks a n v hab hs hvb).trans
      (hstep.trans (sigma_translate (maskSecond_eval hA p) blocks b n v le_rfl hs hvb).symm)
  · intro h blocks hlen n p hs v hv
    have hstep := h blocks hlen n (eraseSecond p) (eraseSecond_scope p _ hs) v hv
    have hvb : ∀ i < n, v i < b := fun i hi => (hv i hi).trans_le hab
    exact (sigma_translate (eraseSecond_eval hA hD p) blocks a n v hab hs hvb).trans
      (hstep.trans (sigma_translate (eraseSecond_eval hA hD p) blocks b n v le_rfl hs hvb).symm)

/-- A first-target threshold forces row 2 to be equality below it. -/
theorem second_diagonal_of_pairTargets {R : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false R) (hT : PairTargetsAbove R T)
    (x y : Ord) (_hx : x < T) (hy : y < T) :
    R 2 x y ↔ x = y := by
  constructor
  · intro hxy
    have hle : x ≤ y := ((hR.2 2 (by decide) (by decide) x y).1 hxy).1
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hle hne
    exact hy.not_ge (hT x y hlt hxy)
  · rintro rfl
    exact second_refl_of_presents hR (by decide) x

/-- **Initial reduct law.** Only the least-target bound is assumed; no
arithmetic description of row 1 is needed. -/
theorem first_agreement_of_pairTargets {R S : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false R) (hS : presents (· ≤ 1) false S)
    (hT : PairTargetsAbove R T) :
    ∀ b, b ≤ T → ∀ a, (R 1 a b ↔ S 1 a b) :=
  first_agreement_of_diagonal hR hS (second_diagonal_of_pairTargets hR hT)

/-- Specialization to the verified canonical pure-R₁ presentation. -/
theorem first_agreement_canon {R : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false R) (hT : PairTargetsAbove R T) :
    ∀ b, b ≤ T → ∀ a, (R 1 a b ↔ canon (· ≤ 1) false 1 a b) :=
  first_agreement_of_pairTargets hR (presents_canon _ _) hT

end LogicUnity.CrossRepo.RnInitialReduct
