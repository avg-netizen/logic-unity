-- Origin: logic-unity, module LogicUnity.CrossRepo.RnPatternWQODichotomy; 137 of 1263 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnRespectingForestWQO

/-! # RnPatternWQODichotomy

11 of the 81 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnPatternWQODichotomy:
`pattern2_wqo`, `encodePattern`, `encodePattern_size`, `encodePattern_rel`.
-/

namespace LogicUnity.CrossRepo.RnPatternWQODichotomy

open Ordinal

open OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnKruskalCover

open LogicUnity.CrossRepo.RnRespectingForestWQO

open Proofs.N61

section FullOrder2WQO

/-- In any valid order-2 pattern, `pred2 c x` is linearly ordered by `rel c 2`:
any `a < b` in `pred2 c x` satisfy `rel c 2 a b`. -/
theorem rel2_of_mem_pred2 {c : ℕ} (hc : pattern 2 c) {x a b : ℕ}
    (hx : x < size c) (ha : a ∈ pred2 c x) (hb : b ∈ pred2 c x) (hab : a < b) :
    rel c 2 a b := by
  have hc1 := pat2_to_pat1 hc
  rw [mem_pred2] at ha hb
  have ha_sz : a < size c := ha.1.trans hx
  have hb_sz : b < size c := hb.1.trans hx
  have h1ax : rel c 1 a x := pat2_sub1 hc ha_sz hx ha.2
  have h1bx : rel c 1 b x := pat2_sub1 hc hb_sz hx hb.2
  have h1ab : rel c 1 a b := pat1_comparable hc1 ha_sz hb_sz hx h1ax h1bx (le_of_lt hab)
  exact pat2_respect hc ha_sz hb_sz hx h1ab h1bx ha.2

/-- Any valid order-2 pattern `c` covers into any valid order-2 pattern `d` containing
a node `x` with `size c ≤ depth2 d x`. -/
theorem codeCovers_of_size_le_depth2 {c d x : ℕ}
    (hc : pattern 2 c) (hd : pattern 2 d) (hx : x < size d) (hdep : size c ≤ depth2 d x) :
    CodeCovers c d := by
  classical
  have hc1 := pat2_to_pat1 hc
  have hd1 := pat2_to_pat1 hd
  let S : Finset ℕ := pred2 d x
  have hScard : size c ≤ S.card := hdep
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun i =>
    if hi : i < size c then e ⟨i, lt_of_lt_of_le hi hScard⟩ else 0
  have hg_mem : ∀ i (hi : i < size c), g i ∈ S := by
    intro i hi
    simp only [g, dif_pos hi]
    exact S.orderEmbOfFin_mem rfl ⟨i, lt_of_lt_of_le hi hScard⟩
  have hg_lt : ∀ i < size c, g i < size d := by
    intro i hi
    have hmem := mem_pred2.mp (hg_mem i hi)
    exact hmem.1.trans hx
  have hg_mono : ∀ i j, i < j → j < size c → g i < g j := by
    intro i j hij hj
    have hi : i < size c := hij.trans hj
    simp only [g, dif_pos hi, dif_pos hj]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  refine codeCovers_of g hg_lt hg_mono (fun r hr i hi j hj hrel => ?_)
  have hle : i ≤ j := by
    rcases hr with rfl | rfl
    · exact pat1_le hc1 hi hj hrel
    · exact pat1_le hc1 hi hj (pat2_sub1 hc hi hj hrel)
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rcases hr with rfl | rfl
    · exact pat1_refl hd1 (hg_lt i hi)
    · exact pat2_refl hd (hg_lt i hi)
  · have h2 : rel d 2 (g i) (g j) :=
      rel2_of_mem_pred2 hd hx (hg_mem i hi) (hg_mem j hj) (hg_mono i j hlt hj)
    rcases hr with rfl | rfl
    · exact pat2_sub1 hd (hg_lt i hi) (hg_lt j hj) h2
    · exact h2

/-- `depth2 c x ≤ x` for every `c` and `x`. -/
theorem depth2_le_self (c x : ℕ) : depth2 c x ≤ x := by
  classical
  have hsub : pred2 c x ⊆ Finset.range x := Finset.filter_subset _ _
  calc depth2 c x = (pred2 c x).card := rfl
    _ ≤ (Finset.range x).card := Finset.card_le_card hsub
    _ = x := Finset.card_range x

/-- **Carlson (2016) Theorem 4.1: Full Unbounded-Depth Covering-WQO for All Order-2 Patterns.**
Every infinite sequence of valid order-2 patterns `c : ℕ → ℕ` (with NO bound on `<₂`-depth)
has `i < j` with `CodeCovers (c i) (c j)`. -/
theorem pattern2_wqo (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) := by
  classical
  by_cases hbdd : ∃ k : ℕ, ∀ n, ∀ x < size (c n), depth2 (c n) x < k
  · obtain ⟨k, hk⟩ := hbdd
    exact pattern2_boundedDepth_wqo k c hc hk
  · push Not at hbdd
    obtain ⟨j, x, hx, hdep⟩ := hbdd (size (c 0))
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      have hle := depth2_le_self (c 0) x
      omega
    exact ⟨0, j, hj_pos, codeCovers_of_size_le_depth2 (hc 0) (hc j) hx hdep⟩

end FullOrder2WQO

section BitEncoder

/-- Bitwise OR of `1 <<< b` for all `b` in a list. -/
def orBits : List ℕ → ℕ
  | [] => 0
  | b :: bs => (1 <<< b) ||| orBits bs

theorem testBit_one_shiftLeft (b t : ℕ) : (1 <<< b).testBit t = decide (t = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : b ≤ t
  · simp only [h]
    cases htb : t - b with
    | zero =>
      have hEq : t = b := by omega
      subst hEq; simp
    | succ d =>
      have hNe : t ≠ b := by omega
      have h1 : (1 : ℕ).testBit (d + 1) = false := by
        rw [Nat.testBit_succ]; simp
      simp [h1, hNe]
  · have hNe : t ≠ b := by omega
    simp [h, hNe]

theorem testBit_orBits (l : List ℕ) (t : ℕ) : (orBits l).testBit t = true ↔ t ∈ l := by
  induction l with
  | nil => simp [orBits]
  | cons b bs ih =>
    rw [orBits, Nat.testBit_or, testBit_one_shiftLeft]
    simp [ih]

/-- List of all encoded bit positions `(k, (i, j))` with `1 ≤ k ≤ n`, `i < m`, `j < m`,
and `R k i j = true`. -/
def patternBitList (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) : List ℕ :=
  (List.range n).flatMap fun k0 =>
    let k := k0 + 1
    (List.range m).flatMap fun i =>
      (List.range m).filterMap fun j =>
        if R k i j then some (Nat.pair k (Nat.pair i j)) else none

/-- Encode an order-`n` finite relational structure on `Fin m` into an original `ℕ` code. -/
def encodePattern (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) : ℕ :=
  Nat.pair m (orBits (patternBitList n m R))

theorem encodePattern_size (n m : ℕ) (R : ℕ → ℕ → ℕ → Bool) :
    size (encodePattern n m R) = m := by
  simp [encodePattern, size, Nat.unpair_pair]

theorem encodePattern_rel {n m : ℕ} {R : ℕ → ℕ → ℕ → Bool} {k i j : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi : i < m) (hj : j < m) :
    rel (encodePattern n m R) k i j ↔ R k i j = true := by
  have hk0 : k ≠ 0 := by omega
  simp only [rel, if_neg hk0, encodePattern, Nat.unpair_pair, testBit_orBits, patternBitList,
    List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨k0, hk0_lt, i', hi', j', hj', hsome⟩
    split_ifs at hsome with hR
    injection hsome with hpair
    have h1 := congrArg (fun x => x.unpair.1) hpair
    have h2 := congrArg (fun x => x.unpair.2.unpair.1) hpair
    have h3 := congrArg (fun x => x.unpair.2.unpair.2) hpair
    simp only [Nat.unpair_pair] at h1 h2 h3
    subst h1; subst h2; subst h3
    exact hR
  · intro hR
    refine ⟨k - 1, by omega, i, hi, j, hj, ?_⟩
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq, if_pos hR]

end BitEncoder

end LogicUnity.CrossRepo.RnPatternWQODichotomy
