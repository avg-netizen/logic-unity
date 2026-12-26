import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Two commuting maps: no fixed number of points is enough, even with all words

For `k ≥ 1` take the pairs `(a, y)` of natural numbers in lexicographic order (type `ω²`), with
`f (a, y) = (a + 1, y)` and `g (a, y) = (a + 1, y + k)`. The maps commute and have no fixed point;
the word with `i` letters `f` and `j` letters `g` is `act k (i, j)`.

* `same`: for `n ≤ k + 2` the signed patterns on `n` points, for any set of words, are the same for
  `k` and for `k + 1`.
* `differ`: one pattern on `k + 3` points, with the words `f` and `g` only, occurs for `k + 1` and
  not for `k`: a point, its two images, and `k` points strictly between these.

General facts about increasing maps; nothing here is about tapes or movers.
-/

namespace LogicUnity.CrossRepo.RoadFoothills.Ladder

def act (k : ℕ) (w p : ℕ × ℕ) : ℕ × ℕ := (p.1 + w.1 + w.2, p.2 + k * w.2)

/-- The lexicographic order. -/
def Lt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

theorem act_lt {k w p q} (h : Lt p q) : Lt (act k w p) (act k w q) := by
  unfold Lt act at *; simp only; omega

/-- The signed pattern `E` for the words in `W` occurs on `n` points in increasing order. -/
def Shows (k n : ℕ) (W : Set (ℕ × ℕ)) (E : Fin n → Fin n → Set (ℕ × ℕ)) : Prop :=
  ∃ P : Fin n → ℕ × ℕ, (∀ i j, i < j → Lt (P i) (P j)) ∧
    ∀ i j, ∀ w ∈ W, act k w (P i) = P j ↔ w ∈ E i j

theorem act_eq {k w p q} : act k w p = q ↔ q.1 = p.1 + w.1 + w.2 ∧ q.2 = p.2 + k * w.2 := by
  unfold act; rw [Prod.ext_iff]; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩

/-- Transport along a map of the second coordinate. -/
theorem transport {k l n W E} (P : Fin n → ℕ × ℕ) (φ : ℕ → ℕ)
    (mono : ∀ i j, (P i).2 < (P j).2 → φ (P i).2 < φ (P j).2)
    (link : ∀ i j b, (P j).2 = (P i).2 + k * b ↔ φ (P j).2 = φ (P i).2 + l * b)
    (h : (∀ i j, i < j → Lt (P i) (P j)) ∧ ∀ i j, ∀ w ∈ W, act k w (P i) = P j ↔ w ∈ E i j) :
    Shows l n W E := by
  refine ⟨fun i => ((P i).1, φ (P i).2), fun i j ij => ?_, fun i j w hw => ?_⟩
  · rcases h.1 i j ij with a | ⟨a, b⟩
    · exact Or.inl a
    · exact Or.inr ⟨a, mono i j b⟩
  · rw [← h.2 i j w hw, act_eq, act_eq, link i j w.2]

theorem split_lt {k q r q' r' : ℕ} (h : r < k) (h' : r' < k) (l : ℕ) (hl : k ≤ l) :
    k * q + r < k * q' + r' ↔ l * q + r < l * q' + r' := by
  have key : ∀ m, k ≤ m → (m * q + r < m * q' + r' ↔ q < q' ∨ q = q' ∧ r < r') := fun m hm => by
    rcases lt_trichotomy q q' with a | rfl | a
    · have : m * (q + 1) ≤ m * q' := Nat.mul_le_mul_left m a
      rw [mul_add, mul_one] at this
      constructor
      · intro _; exact Or.inl a
      · intro _; omega
    · simp
    · have : m * (q' + 1) ≤ m * q := Nat.mul_le_mul_left m a
      rw [mul_add, mul_one] at this
      constructor
      · intro _; omega
      · rintro (b | b) <;> omega
  rw [key k le_rfl, key l hl]

theorem split_eq {k q r q' r' b : ℕ} (h : r < k) (h' : r' < k) (l : ℕ) (hl : k ≤ l) :
    k * q' + r' = k * q + r + k * b ↔ l * q' + r' = l * q + r + l * b := by
  have a := split_lt (q := q') (r := r') (q' := q + b) (r' := r) h' h l hl
  have c := split_lt (q := q + b) (r := r) (q' := q') (r' := r') h h' l hl
  rw [mul_add, mul_add] at a c
  omega

theorem up {k n W E} (hk : 0 < k) (h : Shows k n W E) : Shows (k+1) n W E := by
  obtain ⟨P, hP⟩ := h
  have d : ∀ y, k * (y / k) + y % k = y := fun y => Nat.div_add_mod y k
  have m : ∀ y, y % k < k := fun y => Nat.mod_lt y hk
  refine transport P (fun y => (k+1) * (y / k) + y % k) (fun i j l => ?_) (fun i j b => ?_) hP
  · have := (split_lt (q := (P i).2 / k) (q' := (P j).2 / k) (m (P i).2) (m (P j).2) (k+1)
      (by omega)).mp (by rw [d, d]; exact l)
    exact this
  · have := split_eq (q := (P i).2 / k) (q' := (P j).2 / k) (b := b) (m (P i).2) (m (P j).2) (k+1)
      (by omega)
    rw [d, d] at this
    exact this

/-- One residue is missing. -/
theorem down_missing {k n W E} {P : Fin n → ℕ × ℕ} {r : ℕ} (hr : r ≤ k)
    (miss : ∀ i, (P i).2 % (k+1) ≠ r)
    (hP : (∀ i j, i < j → Lt (P i) (P j)) ∧ ∀ i j, ∀ w ∈ W, act (k+1) w (P i) = P j ↔ w ∈ E i j) :
    Shows k n W E := by
  let s := k - r
  have d : ∀ y, (k+1) * ((y + s) / (k+1)) + (y + s) % (k+1) = y + s := fun y => Nat.div_add_mod _ _
  have m : ∀ i, ((P i).2 + s) % (k+1) < k := fun i => by
    have h1 : ((P i).2 + s) % (k+1) < k+1 := Nat.mod_lt _ (by omega)
    have h2 : ((P i).2 + s) % (k+1) ≠ k := fun e => miss i (by
      have h3 : ((P i).2 + s) % (k+1) = (r + s) % (k+1) := by
        rw [e, show r + s = k by omega, Nat.mod_eq_of_lt (by omega)]
      have h4 : (P i).2 % (k+1) = r % (k+1) := Nat.ModEq.add_right_cancel' s h3
      rwa [Nat.mod_eq_of_lt (show r < k+1 by omega)] at h4)
    omega
  refine transport P (fun y => k * ((y + s) / (k+1)) + (y + s) % (k+1)) (fun i j l => ?_)
    (fun i j b => ?_) hP
  · exact (split_lt (m i) (m j) (k+1) (by omega)).mpr (by rw [d, d]; omega)
  · have := split_eq (q := ((P i).2 + s) / (k+1)) (q' := ((P j).2 + s) / (k+1)) (b := b)
      (m i) (m j) (k+1) (by omega)
    rw [d, d] at this
    rw [this]; omega

/-- All residues occur and there are at most `k + 2` points: at most one pair is linked. -/
theorem one_pair {k n : ℕ} (hn : n ≤ k + 2) (c : Fin n → Fin (k+1)) (sur : Function.Surjective c)
    {p q p' q' : Fin n} (pq : p < q) (e : c p = c q) (pq' : p' < q') (e' : c p' = c q') :
    p = p' ∧ q = q' := by
  classical
  have ex : ∀ r, ∃ i, c i = r ∧ ∀ j, c j = r → i ≤ j := fun r => by
    obtain ⟨i, hi, l⟩ := Finset.exists_min_image (Finset.univ.filter fun i => c i = r) id
      (by obtain ⟨i, h⟩ := sur r; exact ⟨i, by simp [h]⟩)
    exact ⟨i, by simpa using hi, fun j h => l j (by simp [h])⟩
  choose s hs hm using ex
  have inj : Function.Injective s := fun a b h => by rw [← hs a, h, hs b]
  let T := Finset.univ \ Finset.univ.image s
  have card : T.card ≤ 1 := by
    have : T.card = n - (k+1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ inj]
      simp
    omega
  have inT : ∀ {a b : Fin n}, a < b → c a = c b → b ∈ T := fun {a b} ab h => by
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
    intro r hr
    have : c b = r := by rw [← hr, hs]
    exact absurd (hm r a (h.trans this)) (by rw [hr]; exact not_le.mpr ab)
  have one := Finset.card_le_one.mp card
  have qq := one _ (inT pq e) _ (inT pq' e')
  subst qq
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy p p' with a | a | a
  · exact absurd (one _ (inT a (e.trans e'.symm)) _ (inT pq e)) pq'.ne
  · exact a
  · exact absurd (one _ (inT a (e'.trans e.symm)) _ (inT pq e)) pq.ne

theorem down {k n W E} (hk : 0 < k) (hn : n ≤ k + 2) (h : Shows (k+1) n W E) : Shows k n W E := by
  obtain ⟨P, hP⟩ := h
  by_cases sur : ∀ r ≤ k, ∃ i, (P i).2 % (k+1) = r
  swap
  · push Not at sur
    obtain ⟨r, hr, miss⟩ := sur
    exact down_missing hr miss hP
  let c : Fin n → Fin (k+1) := fun i => ⟨(P i).2 % (k+1), Nat.mod_lt _ (by omega)⟩
  have cs : Function.Surjective c := fun r => by
    obtain ⟨i, hi⟩ := sur r (by omega); exact ⟨i, Fin.ext hi⟩
  -- links go up, and join equal residues
  have link : ∀ i j w, act (k+1) w (P i) = P j → i ≠ j → i < j ∧ c i = c j := by
    intro i j w e ne
    rw [act_eq] at e
    refine ⟨?_, Fin.ext ?_⟩
    · rcases lt_or_gt_of_ne ne with a | a
      · exact a
      · have := hP.1 j i a
        have : (k+1) * w.2 ≥ 0 := Nat.zero_le _
        unfold Lt at *; omega
    · show (P i).2 % (k+1) = (P j).2 % (k+1)
      rw [e.2, Nat.add_mul_mod_self_left]
  have self : ∀ (l : ℕ) (x w : ℕ × ℕ), act l w x = x ↔ w = (0, 0) := fun l x w => by
    rw [act_eq, Prod.ext_iff]
    constructor
    · rintro ⟨h, _⟩; constructor <;> simp only <;> omega
    · rintro ⟨h, h'⟩; simp only at h h'; rw [h, h']; simp
  by_cases ex : ∃ p q w, p ≠ q ∧ act (k+1) w (P p) = P q
  swap
  · push Not at ex
    refine ⟨fun i => (0, i.1), fun i j ij => Or.inr ⟨rfl, ij⟩, fun i j w hw => ?_⟩
    rw [← hP.2 i j w hw]
    by_cases e : i = j
    · subst e; rw [self, self]
    · refine iff_of_false (fun h => ?_) (ex i j w e)
      rw [act_eq] at h
      have w2 : w.2 = 0 := by have := h.1; simp only at this; omega
      have := h.2; simp only [w2, mul_zero, add_zero] at this
      exact e (Fin.ext this.symm)
  obtain ⟨p, q, v, ne, e⟩ := ex
  obtain ⟨pq, cpq⟩ := link p q v e ne
  have v0 : 0 < v.1 + v.2 := by
    rcases Nat.eq_zero_or_pos (v.1 + v.2) with h | h
    · have : v = (0, 0) := by ext <;> simp only <;> omega
      subst this
      have e' := (self (k+1) (P p) (0,0)).mpr rfl
      have := hP.1 p q pq
      rw [← e, e'] at this
      unfold Lt at this; omega
    · exact h
  obtain ⟨K, hK⟩ : ∃ K, K = k * (v.1 + v.2) := ⟨_, rfl⟩
  have jK : k * v.2 ≤ K := by rw [hK]; exact Nat.mul_le_mul_left k (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = K + 2 * n + 5 := ⟨_, rfl⟩
  let Q : Fin n → ℕ × ℕ := fun i =>
    if i < p then (0, i.1) else if i = p then (0, M) else if i < q then (0, M + K + 1 + i.1)
    else if i = q then (v.1 + v.2, M + k * v.2) else (v.1 + v.2, 3 * M + i.1)
  have Q1 : ∀ i, i < p → Q i = (0, i.1) := fun i h => by simp only [Q, if_pos h]
  have Q2 : Q p = (0, M) := by simp [Q]
  have Q3 : ∀ i, p < i → i < q → Q i = (0, M + K + 1 + i.1) := fun i h h' => by
    simp only [Q, if_neg h.not_gt, if_neg h.ne', if_pos h']
  have Q4 : Q q = (v.1 + v.2, M + k * v.2) := by
    simp only [Q, if_neg pq.not_gt, if_neg pq.ne', if_neg (lt_irrefl q), if_pos]
  have Q5 : ∀ i, q < i → Q i = (v.1 + v.2, 3 * M + i.1) := fun i h => by
    simp only [Q, if_neg (pq.trans h).not_gt, if_neg (pq.trans h).ne', if_neg h.not_gt, if_neg h.ne']
  have cases : ∀ i, i < p ∨ i = p ∨ (p < i ∧ i < q) ∨ i = q ∨ q < i := fun i => by omega
  refine ⟨Q, fun i j ij => ?_, fun i j w hw => ?_⟩
  · have := i.2; have := j.2
    rcases cases i with a | rfl | ⟨a, a'⟩ | rfl | a <;>
      rcases cases j with b | rfl | ⟨b, b'⟩ | rfl | b <;>
      first
        | (exfalso; omega)
        | (rw [Q1 _ a, Q1 _ b]; unfold Lt; dsimp only; omega)
        | (rw [Q1 _ a, Q2]; unfold Lt; dsimp only; omega)
        | (rw [Q1 _ a, Q3 _ b b']; unfold Lt; dsimp only; omega)
        | (rw [Q1 _ a, Q4]; unfold Lt; dsimp only; omega)
        | (rw [Q1 _ a, Q5 _ b]; unfold Lt; dsimp only; omega)
        | (rw [Q2, Q3 _ b b']; unfold Lt; dsimp only; omega)
        | (rw [Q2, Q4]; unfold Lt; dsimp only; omega)
        | (rw [Q2, Q5 _ b]; unfold Lt; dsimp only; omega)
        | (rw [Q3 _ a a', Q3 _ b b']; unfold Lt; dsimp only; omega)
        | (rw [Q3 _ a a', Q4]; unfold Lt; dsimp only; omega)
        | (rw [Q3 _ a a', Q5 _ b]; unfold Lt; dsimp only; omega)
        | (rw [Q4, Q5 _ b]; unfold Lt; dsimp only; omega)
        | (rw [Q5 _ a, Q5 _ b]; unfold Lt; dsimp only; omega)
  · rw [← hP.2 i j w hw]
    by_cases eij : i = j
    · subst eij; rw [self, self]
    by_cases pair : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := pair
      -- the linked pair: the same words
      have old : act (k+1) w (P i) = P j ↔ w = v := by
        constructor
        · intro h
          rw [act_eq] at h e
          have h2 : (k+1) * w.2 = (k+1) * v.2 := by omega
          have h2 := Nat.eq_of_mul_eq_mul_left (by omega) h2
          ext
          · omega
          · exact h2
        · rintro rfl; exact e
      rw [old, Q2, Q4, act_eq]
      constructor
      · rintro ⟨h, h'⟩
        simp only at h h'
        have h2 : k * v.2 = k * w.2 := by omega
        have h2 := Nat.eq_of_mul_eq_mul_left hk h2
        ext <;> omega
      · rintro rfl; simp
    · refine iff_of_false (fun h => ?_) (fun h => ?_)
      · rw [act_eq] at h
        obtain ⟨h, h'⟩ := h
        have := i.2; have := j.2
        -- a link has at most the length of `v`
        have bound : w.1 + w.2 ≤ v.1 + v.2 → k * w.2 ≤ K := fun l => by
          rw [hK]; exact Nat.mul_le_mul_left k (by omega)
        have zero : w.2 = 0 → k * w.2 = 0 := fun l => by rw [l, mul_zero]
        have nij : i.1 ≠ j.1 := fun h => eij (Fin.ext h)
        rcases cases i with a | rfl | ⟨a, a'⟩ | rfl | a <;>
          rcases cases j with b | rfl | ⟨b, b'⟩ | rfl | b <;>
          first
            | exact eij rfl
            | exact pair ⟨rfl, rfl⟩
            | (simp only [Q1 _ a, Q1 _ b] at h h'; have := zero (by omega); omega)
            | (simp only [Q1 _ a, Q2] at h h'; have := zero (by omega); omega)
            | (simp only [Q1 _ a, Q3 _ b b'] at h h'; have := zero (by omega); omega)
            | (simp only [Q1 _ a, Q4] at h h'; have := bound (by omega); omega)
            | (simp only [Q1 _ a, Q5 _ b] at h h'; have := bound (by omega); omega)
            | (simp only [Q2, Q1 _ b] at h h'; have := zero (by omega); omega)
            | (simp only [Q2, Q3 _ b b'] at h h'; have := zero (by omega); omega)
            | (simp only [Q2, Q5 _ b] at h h'; have := bound (by omega); omega)
            | (simp only [Q3 _ a a', Q1 _ b] at h h'; have := zero (by omega); omega)
            | (simp only [Q3 _ a a', Q2] at h h'; have := zero (by omega); omega)
            | (simp only [Q3 _ a a', Q3 _ b b'] at h h'; have := zero (by omega); omega)
            | (simp only [Q3 _ a a', Q4] at h h'; have := bound (by omega); omega)
            | (simp only [Q3 _ a a', Q5 _ b] at h h'; have := bound (by omega); omega)
            | (simp only [Q4, Q1 _ b] at h h'; omega)
            | (simp only [Q4, Q2] at h h'; omega)
            | (simp only [Q4, Q3 _ b b'] at h h'; omega)
            | (simp only [Q4, Q5 _ b] at h h'; have := zero (by omega); omega)
            | (simp only [Q5 _ a, Q1 _ b] at h h'; omega)
            | (simp only [Q5 _ a, Q2] at h h'; omega)
            | (simp only [Q5 _ a, Q3 _ b b'] at h h'; omega)
            | (simp only [Q5 _ a, Q4] at h h'; have := zero (by omega); omega)
            | (simp only [Q5 _ a, Q5 _ b] at h h'; have := zero (by omega); omega)
      · obtain ⟨l, cl⟩ := link i j w h eij
        have := one_pair hn c cs l cl pq cpq
        exact pair this

/-- For `n ≤ k + 2` points the patterns for `k` and `k + 1` are the same. -/
theorem same {k n : ℕ} (hk : 0 < k) (hn : n ≤ k + 2) (W E) : Shows k n W E ↔ Shows (k+1) n W E :=
  ⟨up hk, down hk hn⟩

/-- A point, its image by `f`, `k` points without a link, its image by `g`. -/
def E (k : ℕ) : Fin (k+3) → Fin (k+3) → Set (ℕ × ℕ) := fun i j =>
  {w | i.1 = 0 ∧ (j.1 = 1 ∧ w = (1, 0) ∨ j.1 = k + 2 ∧ w = (0, 1))}

/-- On `k + 3` points they differ. -/
theorem differ (k : ℕ) : Shows (k+1) (k+3) {(1, 0), (0, 1)} (E k) ∧
    ¬ Shows k (k+3) {(1, 0), (0, 1)} (E k) := by
  constructor
  · refine ⟨fun i => if i.1 = 0 then (0, 0) else (1, i.1 - 1), fun i j ij => ?_, fun i j w hw => ?_⟩
    · have : i.1 < j.1 := ij
      by_cases hi : i.1 = 0
      · simp only [hi, if_true, if_neg (show j.1 ≠ 0 by omega), Lt]; omega
      · simp only [if_neg hi, if_neg (show j.1 ≠ 0 by omega)]; unfold Lt; dsimp only; omega
    · have := j.2
      rw [act_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      simp only [E, Set.mem_setOf_eq]
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> rcases hw with rfl | rfl <;>
        simp [hi, hj] <;> omega
  · rintro ⟨P, lt, h⟩
    have hf := (h ⟨0, by omega⟩ ⟨1, by omega⟩ (1,0) (by simp)).mpr (by simp [E])
    have hg := (h ⟨0, by omega⟩ ⟨k+2, by omega⟩ (0,1) (by simp)).mpr (by simp [E])
    rw [act_eq] at hf hg
    have grow : ∀ m (hm : m + 1 < k + 3), (P ⟨1, by omega⟩).1 < (P ⟨m+1, hm⟩).1 ∨
        (P ⟨m+1, hm⟩).1 = (P ⟨1, by omega⟩).1 ∧ (P ⟨1, by omega⟩).2 + m ≤ (P ⟨m+1, hm⟩).2 := by
      intro m
      induction m with
      | zero => intro _; exact Or.inr ⟨rfl, le_rfl⟩
      | succ m ih =>
        intro hm
        have a := ih (by omega)
        have b := lt ⟨m+1, by omega⟩ ⟨m+1+1, hm⟩ (by simp)
        unfold Lt at b; omega
    have := grow (k+1) (by omega)
    simp only [mul_one, mul_zero] at hf hg this
    have e : (P ⟨k+1+1, by omega⟩) = P ⟨k+2, by omega⟩ := rfl
    rw [e] at this
    omega

end LogicUnity.CrossRepo.RoadFoothills.Ladder

#print axioms LogicUnity.CrossRepo.RoadFoothills.Ladder.same
#print axioms LogicUnity.CrossRepo.RoadFoothills.Ladder.differ
