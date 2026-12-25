import LogicUnity.CrossRepo.RoadPatMatRefl
import LogicUnity.CrossRepo.RoadPatMatStd

/-!
# The patterns of resemblance of order N reach the Bashicu matrices with N rows

Column `i` of a matrix is point `i` of a pattern, and `i ≤ₖ j` for `1 ≤ k ≤ N` iff `i = j` or column `i` is a
`(k-1)`-ancestor of column `j`. `val A` is the value of this pattern with an isolated point on top.

* `cov_expand`: in every presentation with the rows `1, …, N`, a covering of `A` whose last value is `β` gives one of
  `expand A n` below `β`.
* `val_lt : Lt A B → val A < val B`; `lt_wf`: expansion of matrices with `N` rows ends, for all matrices.
* `type_std_le : type of the standard matrices with N rows ≤ canonicalAnswer N`.
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {A : ℕ → Prop} {b : Bool} {N : ℕ}

theorem row_tr (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hA : A k) {x y z : Ord} (h : R k x y) (h' : R k y z) :
    R k x z := by
  have H := (hR.2 k hk hA x y).1 h
  have H' := (hR.2 k hk hA y z).1 h'
  exact (hR.2 k hk hA x z).2 ⟨H.1.trans H'.1, fun bs hbs n p hp v hv =>
    (H.2 bs hbs n p hp v hv).trans (H'.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H.1)⟩

/-- `f 0, …, f (L-1)` cover the first `L` columns of `a`, for `N` rows. -/
def CovF (R : Rows) (N : ℕ) (a : ℕ → ℕ → ℕ) (L : ℕ) (f : ℕ → Ord) : Prop :=
  (∀ i j, i < j → j < L → f i < f j) ∧ ∀ k, 1 ≤ k → k ≤ N → ∀ i j, j < L → Anc a k i j → R k (f i) (f j)

theorem CovF.congr {a a' : ℕ → ℕ → ℕ} {L : ℕ} {f : ℕ → Ord} (h : CovF R N a L f)
    (e : ∀ p < L, ∀ m < N, a p m = a' p m) : CovF R N a' L f :=
  ⟨h.1, fun k h1 h2 i j hj hij => h.2 k h1 h2 i j hj
    ((anc_congr fun p hp m hm => e p (by omega) m (by omega)).2 hij)⟩

theorem CovF.mono {a : ℕ → ℕ → ℕ} {L M : ℕ} {f : ℕ → Ord} (h : CovF R N a L f) (l : M ≤ L) : CovF R N a M f :=
  ⟨fun i j hij hj => h.1 i j hij (hj.trans_le l), fun k h1 h2 i j hj => h.2 k h1 h2 i j (hj.trans_le l)⟩

/-- **The step.** A covering of the columns `0, …, L` gives one of the copies `0, …, n`, in which the last copy has
the values of the columns `r, …, L-1`. -/
theorem cov_copies (hR : presents A b R) (hA : ∀ k, 1 ≤ k → k ≤ N → A k) {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} (hr : r < L)
    (hP : Anc a (m₀ + 1) r L) (hm : m₀ < N) {f : ℕ → Ord} (hf : CovF R N a (L + 1) f) (n : ℕ) :
    ∃ g, CovF R N (Ex a r L m₀) (ps r L n (L - r)) g ∧ ∀ i < L - r, g (ps r L n i) = f (r + i) := by
  induction n with
  | zero =>
    have e : ps r L 0 (L - r) = L := by rw [ps_zero]; omega
    refine ⟨f, ?_, fun i _ => by rw [ps_zero]⟩
    rw [e]
    exact (hf.mono (Nat.le_succ L)).congr fun p hp m _ => (ex_old hp m).symm
  | succ n ih =>
    obtain ⟨g, hg, hgf⟩ := ih
    obtain ⟨s, hs⟩ : ∃ s, s = L - r := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = ps r L n 0 := ⟨_, rfl⟩
    have e0 : ∀ i, ps r L n i = q + i := fun i => by rw [hq]; simp only [ps]; omega
    have e1 : ∀ i, ps r L (n + 1) i = q + s + i := fun i => by
      rw [hq, hs]; simp only [ps, Nat.succ_mul]; omega
    rw [← hs] at hg hgf ⊢
    have s0 : 0 < s := by omega
    have hαβ : f r < f L := hf.1 r L hr (Nat.lt_succ_self L)
    have hrel : R (m₀ + 1) (f r) (f L) := hf.2 _ (by omega) hm r L (Nat.lt_succ_self L) hP
    have g0 : g q = f r := by have := hgf 0 s0; rwa [e0] at this
    obtain ⟨y', t1, t2, t3, t4, t5, t6⟩ := reflect hR (n := m₀ + 1) (by omega)
      (fun k h1 h2 => hA k h1 (by omega)) hαβ hrel (s := q) (t := s) (K := N) hA (fun i => g i)
      (fun j => f (r + j)) (fun i => g0 ▸ hg.1 i q i.isLt (by rw [e0]; omega))
      (fun j => by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · simp [h]
        · exact (hf.1 r (r + j) (by omega) (by omega)).le)
      (fun j => hf.1 (r + j) L (by omega) (Nat.lt_succ_self L))
    let g' : ℕ → Ord := fun p => if p < q then g p else if h : p - q < s then y' ⟨p - q, h⟩ else f (r + (p - (q + s)))
    have v1 : ∀ p < q, g' p = g p := fun p hp => if_pos hp
    have v2 : ∀ i (hi : i < s), g' (q + i) = y' ⟨i, hi⟩ := fun i hi => by
      have h1 : ¬ q + i < q := by omega
      have h2 : q + i - q < s := by omega
      simp only [g', if_neg h1, dif_pos h2]
      congr 1; exact Fin.ext (by simp)
    have v3 : ∀ i, g' (q + s + i) = f (r + i) := fun i => by
      have h1 : ¬ q + s + i < q := by omega
      have h2 : ¬ q + s + i - q < s := by omega
      simp only [g', if_neg h1, dif_neg h2]
      congr 2; omega
    have cs : ∀ p, p < q + s + s → p < q ∨ (∃ i, i < s ∧ p = q + i) ∨ ∃ i, i < s ∧ p = q + s + i := fun p hp => by
      rcases Nat.lt_or_ge p q with h | h
      · exact .inl h
      · rcases Nat.lt_or_ge p (q + s) with h' | h'
        · exact .inr (.inl ⟨p - q, by omega, by omega⟩)
        · exact .inr (.inr ⟨p - (q + s), by omega, by omega⟩)
    refine ⟨g', ⟨?_, ?_⟩, fun i _ => by rw [e1, v3]⟩
    · intro i j hij hj
      rw [e1] at hj
      rcases cs i (by omega) with hi | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases cs j hj with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [v1 i hi, v1 j h]; exact hg.1 i j hij (by rw [e0]; omega)
      · rw [v1 i hi, v2 j h]; exact t2 ⟨i, hi⟩ ⟨j, h⟩
      · rw [v1 i hi, v3 j]
        have := hg.1 i (q + j) (by omega) (by rw [e0]; omega)
        rwa [← e0, hgf j h] at this
      · omega
      · rw [v2 i hi, v2 j h]; exact t3 ⟨i, hi⟩ ⟨j, h⟩ (hf.1 _ _ (by simp only; omega) (by simp only; omega))
      · rw [v2 i hi, v3 j]
        refine (t1 ⟨i, hi⟩).trans_le ?_
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · simp [h0]
        · exact (hf.1 r (r + j) (by omega) (by omega)).le
      · omega
      · omega
      · rw [v3 i, v3 j]; exact hf.1 _ _ (by omega) (by omega)
    · intro k h1 h2 i j hj hij
      have hlt := hij.lt
      rw [e1] at hj
      rcases cs i (by omega) with hi | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases cs j hj with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [v1 i hi, v1 j h]; exact hg.2 k h1 h2 i j (by rw [e0]; omega) hij
      · rw [v1 i hi, v2 j h]
        have := hg.2 k h1 h2 i (q + j) (by rw [e0]; omega) hij
        rw [← e0, hgf j h] at this
        exact t4 k h1 h2 ⟨i, hi⟩ ⟨j, h⟩ this
      · rw [v1 i hi, v3 j]
        rw [← e1] at hij
        have := hg.2 k h1 h2 i (ps r L n j) (by rw [e0, e0]; omega)
          (copy_far hr hP (by rw [e0]; omega) (by omega) hij)
        rwa [hgf j h] at this
      · omega
      · rw [v2 i hi, v2 j h]
        have := hg.2 k h1 h2 (q + i) (q + j) (by rw [e0]; omega) hij
        rw [← e0, ← e0, hgf j h, hgf i hi] at this
        exact t5 k h1 h2 ⟨i, hi⟩ ⟨j, h⟩ this
      · rw [v2 i hi, v3 j]
        rw [← e1, ← e0] at hij
        obtain ⟨c1, c2, c3⟩ := copy_cross hr hP (Nat.lt_succ_self n) (by omega) (by omega) hij
        have u := t6 k h1 (by omega) ⟨i, hi⟩ (hf.2 k h1 h2 (r + i) L (Nat.lt_succ_self L) c2)
        rcases c3 with rfl | c3
        · exact u
        · exact row_tr hR h1 (hA k h1 h2) u (hf.2 k h1 h2 r (r + j) (by omega) c3)
      · omega
      · omega
      · rw [v3 i, v3 j]
        rw [← e1, ← e1] at hij
        exact hf.2 k h1 h2 _ _ (by omega) ((copy_within hr hP (n + 1) (by omega) (by omega)).1 hij)

/-- **A covering of a matrix gives coverings of its expansions below its last value.** -/
theorem cov_expand (hR : presents A b R) (hA : ∀ k, 1 ≤ k → k ≤ N → A k) (M : Mx N) (hM : M ≠ []) {f : ℕ → Ord}
    (hf : CovF R N (ent M) M.length f) (n : ℕ) :
    ∃ g, CovF R N (ent (expand M n)) (expand M n).length g ∧ ∀ i < (expand M n).length, g i < f (M.length - 1) := by
  obtain ⟨L, hL⟩ : ∃ L, M.length = L + 1 := ⟨M.length - 1, by have := List.length_pos_iff.2 hM; omega⟩
  have hL' : M.length - 1 = L := by omega
  rcases c : root (ent M) (M.length - 1) N with _ | q
  · rw [expand_none c, hL', List.length_dropLast, hL']
    refine ⟨f, (hf.mono (by omega : L ≤ M.length)).congr fun p hp m hm => ?_, fun i hi => hf.1 i L hi (by omega)⟩
    have h1 : p < M.length := by omega
    have h2 : p < M.dropLast.length := by rw [List.length_dropLast]; omega
    rw [ent_eq h1 ⟨m, hm⟩, ent_eq h2 ⟨m, hm⟩, List.getElem_dropLast]
  · obtain ⟨c1, c2, c3, -⟩ := root_some c
    rw [hL'] at c2 c3
    rw [hL] at hf
    obtain ⟨g, hg, hgf⟩ := cov_copies hR hA c2 c3.anc c1 hf n
    have hlen : (expand M n).length = ps q.2 L n (L - q.2) := by
      rw [expand_some c, hL']; simp only [List.length_map, List.length_range, ps, Nat.succ_mul]; omega
    rw [hlen, hL']
    refine ⟨g, hg.congr fun p hp m hm => ?_, fun i hi => ?_⟩
    · have h2 : p < (expand M n).length := by rw [hlen]; exact hp
      rw [ent_eq h2 ⟨m, hm⟩]
      rw [List.getElem_of_eq (expand_some c n) h2, List.getElem_map, List.getElem_range, hL']
    · have e : g (ps q.2 L n (L - q.2 - 1)) = f (q.2 + (L - q.2 - 1)) := hgf _ (by omega)
      have h3 : g i ≤ g (ps q.2 L n (L - q.2 - 1)) := by
        rcases Nat.lt_or_ge i (ps q.2 L n (L - q.2 - 1)) with h | h
        · exact (hg.1 _ _ h (ps_lt_same.2 (by omega))).le
        · have : i = ps q.2 L n (L - q.2 - 1) := by simp only [ps] at *; omega
          rw [this]
      exact h3.trans_lt (e ▸ hf.1 _ _ (by omega) (Nat.lt_succ_self L))

/-! ### The value of a matrix -/

/-- The pattern of `M`, with an isolated point on top. -/
def code (M : Mx N) : ℕ :=
  encodeMatrix N (M.length + 1) (fun k i j => decide (i = j ∨ (j < M.length ∧ Anc (ent M) k i j)))

theorem size_code (M : Mx N) : size (code M) = M.length + 1 := size_encodeMatrix _ _ _

theorem rel_code (M : Mx N) {k i j : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ N) (hi : i < M.length + 1) (hj : j < M.length + 1) :
    rel (code M) k i j ↔ i = j ∨ (j < M.length ∧ Anc (ent M) k i j) := by
  unfold code
  rw [rel_encodeMatrix _ _ _ h1 h2 hi hj, decide_eq_true_iff]

theorem pattern_code (M : Mx N) : pattern N (code M) := by
  refine ⟨by rw [size_code]; omega, fun k hk x hx y hy z hz => ?_⟩
  rw [size_code] at hx hy hz
  have r0 : ∀ i j, rel (code M) 0 i j ↔ i ≤ j := fun i j => by simp [rel]
  have r1 : ∀ i j, i < M.length + 1 → j < M.length + 1 →
      (rel (code M) (k + 1) i j ↔ i = j ∨ (j < M.length ∧ Anc (ent M) (k + 1) i j)) :=
    fun i j hi hj => rel_code M (by omega) hk hi hj
  have rk : ∀ i j, i < M.length + 1 → j < M.length + 1 → (i = j ∨ (j < M.length ∧ Anc (ent M) k i j)) →
      rel (code M) k i j := fun i j hi hj h => by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [r0]
      rcases h with h | h
      · exact h.le
      · exact h.2.lt.le
    · exact (rel_code M hp (by omega) hi hj).2 h
  have rk' : ∀ i j, i < M.length + 1 → j < M.length → rel (code M) k i j → i = j ∨ Anc (ent M) k i j :=
    fun i j hi hj h => by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · rw [r0] at h
        exact (Nat.eq_or_lt_of_le h).imp id fun h => h
      · exact ((rel_code M hp (by omega) hi (by omega)).1 h).imp id And.right
  have le : ∀ i j, i < M.length + 1 → j < M.length + 1 → rel (code M) k i j → i ≤ j := fun i j hi hj h => by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact (r0 i j).1 h
    · rcases (rel_code M hp (by omega) hi hj).1 h with h | h
      · exact h.le
      · exact h.2.lt.le
  refine ⟨(r1 x x hx hx).2 (.inl rfl), fun h => ?_, fun h h' => ?_, fun h h' h3 => ?_⟩
  · exact rk x y hx hy (((r1 x y hx hy).1 h).imp id fun h => ⟨h.1, h.2.pred⟩)
  · rw [r1 _ _ hx hy] at h; rw [r1 _ _ hy hz] at h'; rw [r1 _ _ hx hz]
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact .inr h
      · exact .inr ⟨h'.1, h.2.trans h'.2⟩
  · rw [r1 _ _ hx hy]; rw [r1 _ _ hx hz] at h3
    have l1 := le x y hx hy h
    have l2 := le y z hy hz h'
    rcases h3 with rfl | ⟨h3, h4⟩
    · exact .inl (by omega)
    · rcases rk' y z hy h3 h' with rfl | h5
      · exact .inr ⟨h3, h4⟩
      · rcases Nat.eq_or_lt_of_le l1 with rfl | l1
        · exact .inl rfl
        · exact .inr ⟨by have := h5.lt; omega, h4.of_prev h5 l1⟩

/-- The value of `M`: the least last value of the coverings of its pattern with an isolated point on top. -/
noncomputable def val (M : Mx N) : Ord := canonicalValue N (code M)

/-- The rows that define `canonicalAnswer`. -/
noncomputable abbrev Rw : Rows := canon (fun _ => True) false

theorem hRw : presents (fun _ => True) false Rw := presents_canon _ _

theorem exists_cov (M : Mx N) : ∃ f, CovF Rw N (ent M) M.length f ∧ ∀ i < M.length, f i < val M := by
  obtain ⟨f, ⟨h1, h2⟩, hg⟩ := (canonicalValue_spec (pattern_code M)).1
  have hs := size_code M
  refine ⟨fun i => if h : i < size (code M) then f ⟨i, h⟩ else 0, ⟨fun i j hij hj => ?_, fun k k1 k2 i j hj hij => ?_⟩,
    fun i hi => ?_⟩
  · have a1 : i < size (code M) := by omega
    have a2 : j < size (code M) := by omega
    simp only [dif_pos a1, dif_pos a2]
    exact h1 hij
  · have := hij.lt
    have a1 : i < size (code M) := by omega
    have a2 : j < size (code M) := by omega
    simp only [dif_pos a1, dif_pos a2]
    exact h2 k k2 ⟨i, a1⟩ ⟨j, a2⟩ ((rel_code M k1 k2 (by omega) (by omega)).2 (.inr ⟨hj, hij⟩))
  · have a1 : i < size (code M) := by omega
    simp only [dif_pos a1]
    exact (h1 (show (⟨i, a1⟩ : Fin (size (code M))) < ⟨M.length, by omega⟩ from hi)).trans_le (hg.2 ⟨_, rfl⟩)

theorem val_le (M : Mx N) {f : ℕ → Ord} (hf : CovF Rw N (ent M) M.length f) {γ : Ord} (hγ : ∀ i < M.length, f i < γ) :
    val M ≤ γ := by
  have hs := size_code M
  let F : Fin (size (code M)) → Ord := fun i => if i.val < M.length then f i else γ
  have hF : StrictMono F := fun i j hij => by
    have hij' : i.val < j.val := hij
    have hi : i.val < M.length := by have := j.isLt; omega
    by_cases hj : j.val < M.length
    · simp only [F, if_pos hi, if_pos hj]; exact hf.1 _ _ hij' hj
    · simp only [F, if_pos hi, if_neg hj]; exact hγ _ hi
  refine (canonicalValue_spec (pattern_code M)).2 ⟨F, ⟨hF, fun k hk i j hij => ?_⟩, ⟨⟨M.length, by omega⟩, by simp [F]⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact (hRw.1 _ _).2 (hF.monotone (show i.val ≤ j.val by simpa [rel] using hij))
    · rcases (rel_code M hp hk (hs ▸ i.isLt) (hs ▸ j.isLt)).1 hij with h | ⟨h, h'⟩
      · obtain rfl := Fin.ext h
        exact row_reflexive hRw hp trivial _
      · have hi : i.val < M.length := h'.lt.trans h
        simp only [F, if_pos hi, if_pos h]
        exact hf.2 k hp hk _ _ h h'
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < M.length
    · simp only [F, if_pos hi]; exact (hγ _ hi).le
    · simp only [F, if_neg hi]; exact le_rfl

/-- `val M` is the least strict bound of the coverings of `M` itself; for a nonempty matrix with least last value
`β` it is `β + 1`, and 0 for the empty one. -/
theorem val_isLeast (M : Mx N) : IsLeast {γ | ∃ f, CovF Rw N (ent M) M.length f ∧ ∀ i < M.length, f i < γ} (val M) :=
  ⟨exists_cov M, fun _ ⟨_, hf, h⟩ => val_le M hf h⟩

/-- **An expansion has a smaller value.** -/
theorem val_expand_lt (M : Mx N) (hM : M ≠ []) (n : ℕ) : val (expand M n) < val M := by
  obtain ⟨f, hf, hv⟩ := exists_cov M
  obtain ⟨g, hg, hgf⟩ := cov_expand hRw (fun _ _ _ => trivial) M hM hf n
  exact (val_le _ hg hgf).trans_lt (hv _ (by have := List.length_pos_iff.2 hM; omega))

theorem val_lt {M M' : Mx N} (h : Lt M M') : val M < val M' := by
  induction h with
  | single h => obtain ⟨h1, n, rfl⟩ := h; exact val_expand_lt _ h1 n
  | tail _ h ih => obtain ⟨h1, n, rfl⟩ := h; exact ih.trans (val_expand_lt _ h1 n)

/-- **Expansion ends:** for all matrices with `N` rows, standard or not, and all choices of the numbers `n`. -/
theorem lt_wf (N : ℕ) : WellFounded (@Lt N) :=
  Subrelation.wf (fun h => val_lt h) (InvImage.wf val wellFounded_lt)

/-! ### The end theorem -/

/-- The standard matrices with `N` rows, ordered by expansion (equivalently, by `std_lt_iff`, lexicographically). -/
def StdLt (N : ℕ) (M M' : {M : Mx N // Std N M}) : Prop := Lt M.1 M'.1

/-- **The standard matrices with `N` rows are well-ordered.** -/
instance stdLt_wo (N : ℕ) : IsWellOrder _ (StdLt N) :=
  { wf := InvImage.wf Subtype.val (lt_wf N)
    trichotomous := fun M M' h h' => by
      rcases std_total M.2 M'.2 with h1 | h1 | h1
      · exact absurd h1 h
      · exact Subtype.ext h1
      · exact absurd h1 h' }

theorem val_mem (M : Mx N) : val M ∈ canonicalRange N := ⟨code M, pattern_code M, rfl⟩

/-- **For every `N`, the patterns of resemblance of order `N` are at least as long as the standard Bashicu matrices
with `N` rows.** -/
theorem type_std_le (N : ℕ) : Ordinal.type (StdLt N) ≤ canonicalAnswer N := by
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun M => rangeShrink N ⟨val M.1, val_mem M.1⟩) ?_⟩
  intro M M' h
  change (rangeShrink N).symm (rangeShrink N _) < (rangeShrink N).symm (rangeShrink N _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact val_lt h

#print axioms cov_expand
#print axioms lt_wf
#print axioms type_std_le

end LogicUnity.CrossRepo.PatMat
