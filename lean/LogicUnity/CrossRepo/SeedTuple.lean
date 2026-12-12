import LogicUnity.CrossRepo.SeedSplit
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! Simultaneous extension of finite seed tuples and its converse. -/

namespace LogicUnity.CrossRepo.Seed

/-- The order and truncated distances of all pairs of entries of a seed tuple. -/
def Match {ι : Type} (k : ℕ) (v w : ι → ℕ) : Prop :=
  ∀ i j, Same k (v i) (v j) (w i) (w j)

theorem Match.symm {ι : Type} {k : ℕ} {v w : ι → ℕ} (H : Match k v w) :
    Match k w v :=
  fun i j => (H i j).symm

private theorem same_diag {k z t : ℕ} (h : min (k-1) z = min (k-1) t) :
    Same k z z t t := by
  simp [Same, h]

-- With the other three entries fixed, the admissible values form an interval.
private theorem reply_between {k a z c lo t hi : ℕ}
    (L : Same k a z c lo) (R : Same k a z c hi) (hl : lo ≤ t) (hr : t ≤ hi) :
    Same k a z c t := by
  have left : a ≤ z ↔ c ≤ t := ⟨fun h => (L.1.mp h).trans hl,
    fun h => R.1.mpr (h.trans hr)⟩
  have right : z ≤ a ↔ t ≤ c := ⟨fun h => hr.trans (R.2.1.mp h),
    fun h => L.2.1.mpr (hl.trans h)⟩
  refine ⟨left, right, ?_⟩
  rcases le_total a z with az | za
  · have cl := L.1.mp az
    have cr := R.1.mp az
    have ct := left.mp az
    have low := L.2.2
    have high := R.2.2
    simp only [min_eq_left az, min_eq_left cl, min_eq_left cr, min_eq_left ct,
      max_eq_right az, max_eq_right cl, max_eq_right cr, max_eq_right ct] at low high ⊢
    exact ⟨low.1, by omega⟩
  · have lc := L.2.1.mp za
    have rc := R.2.1.mp za
    have tc := right.mp za
    have low := L.2.2
    have high := R.2.2
    simp only [min_eq_right za, min_eq_right lc, min_eq_right rc, min_eq_right tc,
      max_eq_left za, max_eq_left lc, max_eq_left rc, max_eq_left tc] at low high ⊢
    exact ⟨by omega, by omega⟩

-- In a finite family of nonempty intervals, choose the largest least element.
-- Pairwise intersection ensures that this element also lies in every other interval.
private theorem common_reply {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → ℕ → Prop)
    (pair : ∀ i j, ∃ t, P i t ∧ P j t)
    (between : ∀ i {a b c}, P i a → P i c → a ≤ b → b ≤ c → P i b) :
    ∃ t, ∀ i, P i t := by
  classical
  have exists_reply (i : ι) : ∃ t, P i t := by
    obtain ⟨t, ht, _⟩ := pair i i
    exact ⟨t, ht⟩
  let lower (i : ι) := Nat.find (exists_reply i)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ lower Finset.univ_nonempty
  refine ⟨lower j, fun i => ?_⟩
  obtain ⟨t, hi, hjt⟩ := pair i j
  exact between i (Nat.find_spec (exists_reply i)) hi
    (hj i (Finset.mem_univ i)) (Nat.find_min' (exists_reply j) hjt)

/-- Any new seed of one tuple admits a matching seed of the other tuple at
half the distance bound. The same result in the other direction follows by symmetry. -/
theorem Match.extend {ι : Type} [Fintype ι] {k : ℕ} {v w : ι → ℕ}
    (hk : 0 < k) (H : Match (2*k) v w) (z : ℕ) :
    ∃ t, Match k (fun i : Option ι => i.elim z v) (fun i : Option ι => i.elim t w) := by
  rcases isEmpty_or_nonempty ι with h | h
  · refine ⟨z, fun i j => ?_⟩
    cases i with
    | some i => exact isEmptyElim i
    | none =>
      cases j with
      | some j => exact isEmptyElim j
      | none => exact same_diag rfl
  letI : Nonempty ι := h
  have pair (i j : ι) : ∃ t, Same k (v i) z (w i) t ∧ Same k (v j) z (w j) t := by
    obtain ⟨t, hi, hj⟩ := same_split hk (H i j) z
    exact ⟨t, hi, hj.flip⟩
  obtain ⟨t, reply⟩ := common_reply (fun i t => Same k (v i) z (w i) t) pair
    (fun _ {_ _ _} L R hl hr => reply_between L R hl hr)
  refine ⟨t, fun i j => ?_⟩
  rcases i with _ | i <;> rcases j with _ | j
  · obtain ⟨i⟩ := h
    have hi := reply i
    apply same_diag
    change min (k-1) z = min (k-1) t
    by_cases hz : z ≤ v i
    · have ht := hi.2.1.mp hz
      simpa [min_eq_right hz, min_eq_right ht] using hi.2.2.1
    · have hz' : v i ≤ z := by omega
      have ht := hi.1.mp hz'
      have lo := hi.2.2.1
      have gap := hi.2.2.2
      simp only [min_eq_left hz', min_eq_left ht, max_eq_right hz', max_eq_right ht] at lo gap
      omega
  · exact (reply j).flip
  · exact reply i
  · exact (H i j).weaken hk

-- Inspect the prefix of length k−1 and the next k positions in one move.
private theorem prefix_bound {k a c : ℕ}
    (forth : ∀ z, ∃ t, Same k a z c t) : min (2*k-1) a ≤ c := by
  let z := min (k-1) (a-k)
  have za : z ≤ a := by dsimp [z]; omega
  obtain ⟨t, H⟩ := forth z
  have tc := H.2.1.mp za
  have start := H.2.2.1
  have gap := H.2.2.2
  simp only [min_eq_right za, min_eq_right tc, max_eq_left za, max_eq_left tc] at start gap
  have zt : z ≤ t := by dsimp [z] at *; omega
  have hg : min k a ≤ c-t := by dsimp [z] at *; omega
  dsimp [z] at zt
  omega

-- Splitting at distance k from the left endpoint tests both halves of a gap.
private theorem gap_bound {k a b c d : ℕ} (ab : a ≤ b)
    (forth : ∀ z, ∃ t, Same k a z c t ∧ Same k z b t d) :
    min (2*k) (b-a) ≤ d-c := by
  let z := a + min k (b-a)
  have az : a ≤ z := by dsimp [z]; omega
  have zb : z ≤ b := by dsimp [z]; omega
  obtain ⟨t, L, R⟩ := forth z
  have ct := L.1.mp az
  have td := R.1.mp zb
  have low := L.2.2.2
  have high := R.2.2.2
  simp only [min_eq_left az, min_eq_left ct, max_eq_right az, max_eq_right ct] at low
  simp only [min_eq_left zb, min_eq_left td, max_eq_right zb, max_eq_right td] at high
  dsimp [z] at low high
  omega

/-- If both tuples answer every one-point extension at distance bound `k`,
their existing entries already agree at distance bound `2*k`. -/
theorem Match.of_extensions {ι : Type} {k : ℕ} {v w : ι → ℕ}
    (forth : ∀ z, ∃ t, Match k (fun i : Option ι => i.elim z v) (fun i : Option ι => i.elim t w))
    (back : ∀ t, ∃ z, Match k (fun i : Option ι => i.elim t w) (fun i : Option ι => i.elim z v)) :
    Match (2*k) v w := by
  obtain ⟨t, H⟩ := forth 0
  have base : Match k v w := fun i j => H (some i) (some j)
  have start (i : ι) : min (2*k-1) (v i) = min (2*k-1) (w i) := by
    have forward : min (2*k-1) (v i) ≤ w i := by
      apply prefix_bound
      intro z
      obtain ⟨t, H⟩ := forth z
      exact ⟨t, H (some i) none⟩
    have backward : min (2*k-1) (w i) ≤ v i := by
      apply prefix_bound
      intro t
      obtain ⟨z, H⟩ := back t
      exact ⟨z, H (some i) none⟩
    omega
  have ordered (i j : ι) (ij : v i ≤ v j) : Same (2*k) (v i) (v j) (w i) (w j) := by
    have ij' := (base i j).1.mp ij
    have forward : min (2*k) (v j - v i) ≤ w j - w i := by
      apply gap_bound ij
      intro z
      obtain ⟨t, H⟩ := forth z
      exact ⟨t, H (some i) none, H none (some j)⟩
    have backward : min (2*k) (w j - w i) ≤ v j - v i := by
      apply gap_bound ij'
      intro t
      obtain ⟨z, H⟩ := back t
      exact ⟨z, H (some i) none, H none (some j)⟩
    refine ⟨(base i j).1, (base i j).2.1, ?_⟩
    simp only [min_eq_left ij, min_eq_left ij', max_eq_right ij, max_eq_right ij']
    exact ⟨start i, by omega⟩
  intro i j
  rcases le_total (v i) (v j) with ij | ji
  · exact ordered i j ij
  · exact (ordered j i ji).flip

/-- The finite back-and-forth game with `n` moves remaining. At zero moves
the two tuples must agree on order, which also determines equality. -/
def BackAndForth : ℕ → {ι : Type} → (ι → ℕ) → (ι → ℕ) → Prop
  | 0, _, v, w => ∀ i j, v i ≤ v j ↔ w i ≤ w j
  | n+1, ι, v, w =>
    (∀ z, ∃ t, BackAndForth n (fun i : Option ι => i.elim z v) (fun i : Option ι => i.elim t w)) ∧
    (∀ t, ∃ z, BackAndForth n (fun i : Option ι => i.elim t w) (fun i : Option ι => i.elim z v))

/-- Pairwise distances truncated at `2^n` and initial segments truncated
at `2^n-1` exactly characterize the `n`-move game. -/
theorem match_iff_backAndForth (n : ℕ) {ι : Type} [Fintype ι] (v w : ι → ℕ) :
    Match (2^n) v w ↔ BackAndForth n v w := by
  induction n generalizing ι with
  | zero =>
    constructor
    · exact fun H i j => (H i j).1
    · intro H i j
      refine ⟨H i j, H j i, rfl, ?_⟩
      have ij := H i j
      have ji := H j i
      change min 1 (max (v i) (v j) - min (v i) (v j)) =
        min 1 (max (w i) (w j) - min (w i) (w j))
      omega
  | succ n ih =>
    change Match (2^(n+1)) v w ↔ (_ ∧ _)
    rw [pow_succ, mul_comm (2^n) 2]
    have hk : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
    constructor
    · intro H
      refine ⟨fun z => ?_, fun t => ?_⟩
      · obtain ⟨t, H'⟩ := H.extend hk z
        exact ⟨t, (ih _ _).mp H'⟩
      · obtain ⟨z, H'⟩ := H.symm.extend hk t
        exact ⟨z, (ih _ _).mp H'⟩
    · rintro ⟨forth, back⟩
      apply Match.of_extensions
      · intro z
        obtain ⟨t, H⟩ := forth z
        exact ⟨t, (ih _ _).mpr H⟩
      · intro t
        obtain ⟨z, H⟩ := back t
        exact ⟨z, (ih _ _).mpr H⟩

end LogicUnity.CrossRepo.Seed
