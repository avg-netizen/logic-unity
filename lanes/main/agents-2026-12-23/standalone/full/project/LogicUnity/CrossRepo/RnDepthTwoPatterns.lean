-- Origin: logic-unity, module LogicUnity.CrossRepo.RnDepthTwoPatterns; 234 of 400 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnNestLemma

/-! # RnDepthTwoPatterns

13 of the 28 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnDepthTwo:
`ren`, `ren_eval`, `ren_scope`, `eval_congr`, `Ex`, `Ex.lt`, `Ex.le`, `Ex.guard`, `Ex.comp`, `Ex.reflect`,
`Ex.lift`, `rowOne_of_rowTwo`.
-/

namespace LogicUnity.CrossRepo.RnDepthTwo

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnNest

open Proofs.N61

variable {rows : Rows}

/-! ### 1. Renaming and scope congruence for matrices -/

def ren (f : ℕ → ℕ) : Matrix → Matrix
  | .eqn i j => .eqn (f i) (f j)
  | .le i j => .le (f i) (f j)
  | .row k i j => .row k (f i) (f j)
  | .add i j l => .add (f i) (f j) (f l)
  | .neg p => .neg (ren f p)
  | .conj p q => .conj (ren f p) (ren f q)

theorem ren_eval {allowed : ℕ → Prop} {additive : Bool} (f : ℕ → ℕ) (v : ℕ → Ord) :
    ∀ p : Matrix, (ren f p).eval rows allowed additive v ↔
      p.eval rows allowed additive (fun i => v (f i))
  | .eqn _ _ => Iff.rfl
  | .le _ _ => Iff.rfl
  | .row _ _ _ => Iff.rfl
  | .add _ _ _ => Iff.rfl
  | .neg p => not_congr (ren_eval f v p)
  | .conj p q => and_congr (ren_eval f v p) (ren_eval f v q)

theorem ren_scope {m n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < m, f i < n) :
    ∀ p : Matrix, p.inScope m → (ren f p).inScope n
  | .eqn _ _, h => ⟨hf _ h.1, hf _ h.2⟩
  | .le _ _, h => ⟨hf _ h.1, hf _ h.2⟩
  | .row _ _ _, h => ⟨hf _ h.1, hf _ h.2⟩
  | .add _ _ _, h => ⟨hf _ h.1, hf _ h.2.1, hf _ h.2.2⟩
  | .neg p, h => ren_scope hf p h
  | .conj p q, h => ⟨ren_scope hf p h.1, ren_scope hf q h.2⟩

theorem eval_congr {allowed : ℕ → Prop} {additive : Bool} {m : ℕ} {v w : ℕ → Ord}
    (hv : ∀ i < m, v i = w i) :
    ∀ p : Matrix, p.inScope m →
      (p.eval rows allowed additive v ↔ p.eval rows allowed additive w)
  | .eqn i j, h => by simp only [Matrix.eval, hv i h.1, hv j h.2]
  | .le i j, h => by simp only [Matrix.eval, hv i h.1, hv j h.2]
  | .row k i j, h => by simp only [Matrix.eval, hv i h.1, hv j h.2]
  | .add i j l, h => by simp only [Matrix.eval, hv i h.1, hv j h.2.1, hv l h.2.2]
  | .neg p, h => not_congr (eval_congr hv p h)
  | .conj p q, h => and_congr (eval_congr hv p h.1) (eval_congr hv q h.2)

/-! ### 2. Existential binary predicates -/

/-- `Φ u y` is existential with witnesses `≤ y`.  Variables `0 … n-1` are witnesses,
`n` is `y`, `n+1` is the anchor `u`. -/
def Ex (rows : Rows) (Φ : Ord → Ord → Prop) : Prop :=
  ∃ (n : ℕ) (p : Matrix), p.inScope (n + 2) ∧ ∀ u y, Φ u y ↔
    ∃ v : ℕ → Ord, (∀ i < n, v i ≤ y) ∧ v n = y ∧ v (n + 1) = u ∧
      p.eval rows (· ≤ 2) false v

theorem Ex.lt : Ex rows (fun u y => u < y) := by
  refine ⟨0, .neg (.le 0 1), ⟨by omega, by omega⟩, fun u y => ?_⟩
  constructor
  · intro h
    refine ⟨fun i => if i = 0 then y else u, by simp, by simp, by simp, ?_⟩
    simpa [Matrix.eval] using h
  · rintro ⟨v, -, h0, h1, h⟩
    simp only [zero_add] at h1
    simpa only [Matrix.eval, h0, h1, not_le] using h

theorem Ex.le : Ex rows (fun u y => u ≤ y) := by
  refine ⟨0, .le 1 0, ⟨by omega, by omega⟩, fun u y => ?_⟩
  constructor
  · intro h
    refine ⟨fun i => if i = 0 then y else u, by simp, by simp, by simp, ?_⟩
    simpa [Matrix.eval] using h
  · rintro ⟨v, -, h0, h1, h⟩
    simp only [zero_add] at h1
    simpa only [Matrix.eval, h0, h1] using h

theorem Ex.guard {Φ : Ord → Ord → Prop} (h : Ex rows Φ) {k : ℕ} (hk : k ≤ 2) :
    Ex rows (fun u y => Φ u y ∧ rows k u y) := by
  obtain ⟨n, p, hs, hp⟩ := h
  refine ⟨n, .conj p (.row k (n + 1) n), ⟨hs, by omega, by omega⟩, fun u y => ?_⟩
  refine (and_congr_left' (hp u y)).trans ?_
  constructor
  · rintro ⟨⟨v, h1, h2, h3, h4⟩, hr⟩
    refine ⟨v, h1, h2, h3, h4, hk, ?_⟩
    rw [h2, h3]; exact hr
  · rintro ⟨v, h1, h2, h3, h4, -, hr⟩
    rw [h2, h3] at hr
    exact ⟨⟨v, h1, h2, h3, h4⟩, hr⟩

theorem Ex.comp {A B : Ord → Ord → Prop} (hA : Ex rows A) (hB : Ex rows B)
    (hle : ∀ z y, B z y → z ≤ y) : Ex rows (fun u y => ∃ z, A u z ∧ B z y) := by
  obtain ⟨m, p, hps, hp⟩ := hA
  obtain ⟨n, q, hqs, hq⟩ := hB
  let f : ℕ → ℕ := fun i => if i < m then i else if i = m then m + n else m + n + 2
  let g : ℕ → ℕ := fun i => if i < n then m + i else if i = n then m + n + 1 else m + n
  refine ⟨m + n + 1, .conj (conjRange (fun i => .le i (m + n)) m)
    (.conj (ren f p) (ren g q)), ⟨conjRange_scope (by omega) _ m
      (fun j hj => ⟨by omega, by omega⟩), ren_scope ?_ p hps, ren_scope ?_ q hqs⟩,
    fun u y => ?_⟩
  · intro i hi; simp only [f]; split_ifs <;> omega
  · intro i hi; simp only [g]; split_ifs <;> omega
  constructor
  · rintro ⟨z, hAz, hBz⟩
    have hzy := hle z y hBz
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := (hp u z).1 hAz
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := (hq z y).1 hBz
    let v : ℕ → Ord := fun i => if i < m then a i else if i < m + n then b (i - m)
      else if i = m + n then z else if i = m + n + 1 then y else u
    have vz : v (m + n) = z := by simp [v]
    have vy : v (m + n + 1) = y := by
      simp only [v]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have vu : v (m + n + 1 + 1) = u := by
      simp only [v]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have va : ∀ i < m, v i = a i := fun i hi => by simp only [v, if_pos hi]
    have vb : ∀ i < n, v (m + i) = b i := fun i hi => by
      simp only [v]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    refine ⟨v, fun i hi => ?_, vy, vu, ?_, ?_, ?_⟩
    · rcases lt_or_ge i m with h | h
      · rw [va i h]; exact (ha1 i h).trans hzy
      · rcases lt_or_ge i (m + n) with h' | h'
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [vb j (by omega)]; exact hb1 j (by omega)
        · obtain rfl : i = m + n := by omega
          rw [vz]; exact hzy
    · rw [conjRange_eval]
      intro j hj
      change v j ≤ v (m + n)
      rw [va j hj, vz]; exact ha1 j hj
    · rw [ren_eval]
      refine (eval_congr (m := m + 2) (fun i hi => ?_) p hps).1 ha4
      simp only [f]
      split_ifs with h h'
      · exact (va i h).symm
      · rw [h', vz, ha2]
      · obtain rfl : i = m + 1 := by omega
        rw [ha3]; exact vu.symm
    · rw [ren_eval]
      refine (eval_congr (m := n + 2) (fun i hi => ?_) q hqs).1 hb4
      simp only [g]
      split_ifs with h h'
      · exact (vb i h).symm
      · rw [h', vy, hb2]
      · obtain rfl : i = n + 1 := by omega
        rw [vz, hb3]
  · rintro ⟨v, h1, h2, h3, h4, h5, h6⟩
    rw [conjRange_eval] at h4
    rw [ren_eval] at h5 h6
    refine ⟨v (m + n), (hp _ _).2 ⟨fun i => v (f i), fun i hi => ?_, ?_, ?_, h5⟩,
      (hq _ _).2 ⟨fun i => v (g i), fun i hi => ?_, ?_, ?_, h6⟩⟩
    · have : f i = i := by simp only [f, if_pos hi]
      simp only [this]; exact h4 i hi
    · simp [f]
    · have : f (m + 1) = m + n + 1 + 1 := by
        simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
      simp only [this]; exact h3
    · have : g i = m + i := by simp only [g, if_pos hi]
      simp only [this]; exact h1 _ (by omega)
    · have : g n = m + n + 1 := by simp [g]
      simp only [this]; exact h2
    · have : g (n + 1) = m + n := by
        simp only [g]; rw [if_neg (by omega), if_neg (by omega)]
      simp only [this]

theorem sigma_ex_iff {Φ : Ord → Ord → Prop} {n : ℕ} {p : Matrix} (hs : p.inScope (n + 2))
    (hp : ∀ u y, Φ u y ↔ ∃ v : ℕ → Ord, (∀ i < n, v i ≤ y) ∧ v n = y ∧ v (n + 1) = u ∧
      p.eval rows (· ≤ 2) false v) (v : ℕ → Ord) (β : Ord) :
    sigma rows (· ≤ 2) false β
      (.neg (.conj (conjRange (fun i => .le i n) n) p)) [n + 1] v ↔
        ∃ y < β, Φ (v 0) y := by
  simp only [sigma, Matrix.eval, not_not, conjRange_eval]
  constructor
  · rintro ⟨a, ha, hle, hev⟩
    refine ⟨a ⟨n, by omega⟩, ha _, (hp _ _).2 ⟨_, fun i hi => ?_, ?_, ?_, hev⟩⟩
    · have := hle i hi
      simpa only [show n < n + 1 by omega, dite_true] using this
    · simp
    · simp
  · rintro ⟨y, hy, hΦ⟩
    obtain ⟨w, h1, h2, h3, h4⟩ := (hp _ _).1 hΦ
    have hw : ∀ i < n + 2, w i =
        (fun i => if h : i < n + 1 then (fun j : Fin (n + 1) => w j.val) ⟨i, h⟩
          else v (i - (n + 1))) i := by
      intro i hi
      by_cases h : i < n + 1
      · simp only [dif_pos h]
      · obtain rfl : i = n + 1 := by omega
        simp [h3]
    refine ⟨fun j => w j.val, fun j => ?_, fun i hi => ?_, (eval_congr hw p hs).1 h4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 j.isLt with h | h
      · exact (h1 _ h).trans_lt hy
      · change w j.val < β
        rw [h, h2]; exact hy
    · have hi' := hw i (by omega)
      have hn' := hw n (by omega)
      beta_reduce at hi' hn'
      rw [← hi', ← hn', h2]
      exact h1 i hi

/-- **`Σ₁`-reflection** of an existential predicate. -/
theorem Ex.reflect (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {a b u : Ord} (hab : rows 1 a b) (hu : u < a)
    (h : ∃ y < b, Φ u y) : ∃ y < a, Φ u y := by
  obtain ⟨n, p, hs, hp⟩ := hΦ
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have hsc : (OriginalProblems.Patterns.Matrix.neg
      (.conj (conjRange (fun i => .le i n) n) p)).inScope
      ([n + 1].sum + 1) := by
    have e : [n + 1].sum + 1 = n + 2 := by simp
    rw [e]
    exact ⟨conjRange_scope (by omega) _ n (fun j hj => ⟨by omega, by omega⟩), hs⟩
  have key := ((hR.2 1 Nat.one_pos h1 a b).1 hab).2 [n + 1] (by simp) 1 _ hsc
    (fun _ => u) (fun _ _ => hu)
  rw [sigma_ex_iff hs hp, sigma_ex_iff hs hp] at key
  exact key.2 h

/-- **`Π₂`-lifting** of cofinal realizability of an existential predicate. -/
theorem Ex.lift (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {a b : Ord} (hab : rows 2 a b)
    (h : ∀ u < a, ∃ y < a, Φ u y) : ∀ u < b, ∃ y < b, Φ u y := by
  obtain ⟨n, p, hs, hp⟩ := hΦ
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  set P : Matrix := .neg (.conj (conjRange (fun i => .le i n) n) p) with hP
  have hsc : P.inScope ([1, n + 1].sum + 0) := by
    have e : [1, n + 1].sum + 0 = n + 2 := by
      change 1 + (n + 1 + 0) + 0 = n + 2; omega
    rw [e]
    exact ⟨conjRange_scope (by omega) _ n (fun j hj => ⟨by omega, by omega⟩), hs⟩
  have cof : ∀ β : Ord, sigma rows (· ≤ 2) false β P [1, n + 1] (fun _ => 0) ↔
      ∃ u < β, ¬ ∃ y < β, Φ u y := by
    intro β
    change (∃ a : Fin 1 → Ord, (∀ i, a i < β) ∧ ¬ sigma rows (· ≤ 2) false β P [n + 1]
      (fun i => if h : i < 1 then a ⟨i, h⟩ else (fun _ => 0) (i - 1))) ↔ _
    constructor
    · rintro ⟨a, ha, hn⟩
      rw [hP, sigma_ex_iff hs hp] at hn
      exact ⟨a ⟨0, Nat.one_pos⟩, ha _, by simpa using hn⟩
    · rintro ⟨u, hu, hn⟩
      refine ⟨fun _ => u, fun _ => hu, ?_⟩
      rw [hP, sigma_ex_iff hs hp]
      simpa using hn
  have key := ((hR.2 2 (by decide) h2 a b).1 hab).2 [1, n + 1] (by simp) 0 P hsc
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [cof, cof] at key
  intro u hu
  by_contra hn
  obtain ⟨u', hu', hn'⟩ := key.2 ⟨u, hu, hn⟩
  exact hn' (h u' hu')

theorem rowOne_of_rowTwo (hR : presents (· ≤ 2) false rows) {a b : Ord} (h : rows 2 a b) :
    rows 1 a b := by
  have h' := (hR.2 2 (by decide) (by decide) a b).1 h
  exact (hR.2 1 (by decide) (by decide) a b).2
    ⟨h'.1, fun bl hl n p hs v hv => h'.2 bl (by omega) n p hs v hv⟩

end LogicUnity.CrossRepo.RnDepthTwo
