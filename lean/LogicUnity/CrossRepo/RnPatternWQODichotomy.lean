import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# Full Carlson (2016) Pattern-WQO Dichotomy

Component 5 of the I-1 programme (*WQO under coverings & concrete mathematical incompleteness*).

Formalizes the complete dichotomy of Timothy J. Carlson,
*Generalizing Kruskal's theorem to pairs of cohabitating trees*
(Arch. Math. Logic 55 (2016), 37–48, §§4–5), directly on `OriginalProblems.Patterns.pattern`:

1. **Full Unbounded-Depth Covering-WQO for Order-2 Patterns (Carlson 2016, Theorem 4.1):**
   * `pattern2_wqo`: ALL valid order-2 patterns (`pattern 2 c`, with NO bound on `<₂`-depth)
     are well-quasi-ordered under Carlson's order-2 covering `CodeCovers`, closing the
     bounded-depth caveat of `RnRespectingForestWQO` (A-R1135).
   * `ii4_pattern2_covers`: discharges `OriginalProblems.Patterns.ii4 2 (fun _ => True) CodeCovers`.
   * `pattern2_wqo_value` & `pattern2_wqo_valueIndex`: simultaneous monotonicity of
     `canonicalValue 2` and Carlson's `κ`-index (`valueIndex`) in every pure-`R₂` presentation.

2. **Order-2 Patterns Are NOT WQO Under Exact Embeddings (Carlson 2016, Theorem 4.3 / Corollary 4.4):**
   * `embBadCode n`: explicit family of valid `pattern 2` natural-number codes of size `2n + 8`
     encoding Carlson's lexicographically ordered substructures `P_n ⊆ ({0,1}*, ≤₁, ≤₂)`.
   * `embBadCode_pattern`: `∀ n, pattern 2 (embBadCode n)`.
   * `embBadCode_not_emb_unordered`: for all `i < j`, `¬ CodeEmbUnordered 2 (embBadCode i) (embBadCode j)`
     (even forgetting the linear order `≤₀`).
   * `pattern2_not_wqo_emb` & `not_ii4_pattern2_emb`: refutes WQO under `CodeEmbN 2`
     (and `CodeEmbUnordered 2`).

3. **Order-3 Patterns of `<₃`-Height 1 Are NOT WQO Under Coverings (Carlson 2016, Theorem 5.1 / Corollary 5.2):**
   * `cov3BadCode n`: explicit family of valid `pattern 3` natural-number codes of size `2n + 8`
     and `<₃`-height 1 encoding Carlson's substructures `Q_n ⊆ ({0,1}*, ≤₁, ≤₂, ≤₃)`.
   * `cov3BadCode_pattern` & `cov3BadCode_depth3_le_one`: `∀ n, pattern 3 (cov3BadCode n)` and
     every node has at most one strict `<₃`-predecessor.
   * `cov3BadCode_not_covers_unordered`: for all `i < j`,
     `¬ CodeCoversUnordered 3 (cov3BadCode i) (cov3BadCode j)` (even forgetting `≤₀`).
   * `pattern3_height1_not_wqo_covers`, `pattern3_not_wqo_covers`, and `not_ii4_pattern3_covers`.

4. **Concrete `< ε₀` corroboration** via `R1Calculator.endpoint` and `R1Calculator.intervalCheck`
   (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnPatternWQODichotomy

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnKappaIndex
open Proofs.N61

/-! ### 1. General Order-`n` Coverings and Exact Embeddings -/

section Morphisms

/-- Order-`n` covering of original codes (strictly increasing in `≤₀` and preserving
`rel · k` for `1 ≤ k ≤ n`). -/
def CodeCoversN (n c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c), rel c k i j → rel d k (g i) (g j)

/-- Order-`n` exact embedding of original codes (strictly increasing in `≤₀` and preserving
and reflecting `rel · k` for `1 ≤ k ≤ n`). -/
def CodeEmbN (n c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c), rel c k i j ↔ rel d k (g i) (g j)

/-- Unordered (forgetting `≤₀`) order-`n` covering: injective and preserving `rel · k`
for `1 ≤ k ≤ n`. -/
def CodeCoversUnordered (n c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    Function.Injective g ∧ ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c),
      rel c k i j → rel d k (g i) (g j)

/-- Unordered (forgetting `≤₀`) order-`n` exact embedding: injective and preserving and
reflecting `rel · k` for `1 ≤ k ≤ n`. -/
def CodeEmbUnordered (n c d : ℕ) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    Function.Injective g ∧ ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c),
      rel c k i j ↔ rel d k (g i) (g j)

theorem codeCoversN_imp_unordered {n c d : ℕ} (h : CodeCoversN n c d) :
    CodeCoversUnordered n c d := by
  obtain ⟨g, hmono, hrel⟩ := h
  exact ⟨g, hmono.injective, hrel⟩

theorem codeEmbN_imp_unordered {n c d : ℕ} (h : CodeEmbN n c d) :
    CodeEmbUnordered n c d := by
  obtain ⟨g, hmono, hrel⟩ := h
  exact ⟨g, hmono.injective, hrel⟩

theorem codeCoversN_one_iff {c d : ℕ} : CodeCoversN 1 c d ↔ CodeCovers1 c d := by
  constructor
  · rintro ⟨g, hmono, hrel⟩
    exact ⟨g, hmono, fun i j h => hrel 1 le_rfl le_rfl i j h⟩
  · rintro ⟨g, hmono, hrel⟩
    exact ⟨g, hmono, fun k hk1 hk2 i j h => by
      have hk : k = 1 := by omega
      subst hk; exact hrel i j h⟩

theorem codeCoversN_two_iff {c d : ℕ} : CodeCoversN 2 c d ↔ CodeCovers c d := by
  constructor
  · rintro ⟨g, hmono, hrel⟩
    refine ⟨g, hmono, fun k hk i j h => ?_⟩
    rcases hk with rfl | rfl
    · exact hrel 1 (by omega) (by omega) i j h
    · exact hrel 2 (by omega) (by omega) i j h
  · rintro ⟨g, hmono, hrel⟩
    refine ⟨g, hmono, fun k hk1 hk2 i j h => ?_⟩
    have hk : k = 1 ∨ k = 2 := by omega
    exact hrel k hk i j h

/-- The set of strict `rel c 3`-predecessors of `i`. -/
noncomputable def pred3 (c i : ℕ) : Finset ℕ := by
  classical exact (Finset.range i).filter (fun a => rel c 3 a i)

/-- The `<₃`-chain depth of node `i` in code `c`. -/
noncomputable def depth3 (c i : ℕ) : ℕ := (pred3 c i).card

end Morphisms

/-! ### 2. Carlson (2016) Theorem 4.1: Full Unbounded-Depth Covering-WQO for Order-2 Patterns -/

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

/-- Discharges `OriginalProblems.Patterns.ii4` for ALL valid order-2 patterns under `CodeCovers`. -/
theorem ii4_pattern2_covers :
    OriginalProblems.Patterns.ii4 2 (fun _ => True) CodeCovers := by
  intro f hf
  exact pattern2_wqo f (fun n => (hf n).1)

/-- Full unbounded-depth covering-WQO with `canonicalValue 2` monotonicity in every
pure-`R₂` presentation. -/
theorem pattern2_wqo_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) := by
  obtain ⟨i, j, hij, hcov⟩ := pattern2_wqo c hc
  have hvi : valueIs rows 2 (c i) (canonicalValue 2 (c i)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc i)]
    exact RnCodedMinima.codeValue_valueIs hR (hc i)
  have hvj : valueIs rows 2 (c j) (canonicalValue 2 (c j)) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR (hc j)]
    exact RnCodedMinima.codeValue_valueIs hR (hc j)
  exact ⟨i, j, hij, hcov, value_le_of_codeCovers (hc i).1 hcov hvi hvj⟩

/-- Full unbounded-depth covering-WQO with simultaneous `canonicalValue 2` and Carlson
`κ`-index (`valueIndex`) monotonicity in every pure-`R₂` presentation. -/
theorem pattern2_wqo_valueIndex {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) :
    ∃ i j, i < j ∧ CodeCovers (c i) (c j) ∧
      canonicalValue 2 (c i) ≤ canonicalValue 2 (c j) ∧
      RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ ≤
        RnCanonicalValueLimit.valueIndex ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := by
  obtain ⟨i, j, hij, hcov, hval⟩ := pattern2_wqo_value hR c hc
  refine ⟨i, j, hij, hcov, hval, ?_⟩
  rcases eq_or_lt_of_le hval with heq | hlt
  · have hsub : (⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩ : canonicalRange 2) =
        ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩ := Subtype.ext heq
    rw [hsub]
  · exact le_of_lt ((RnEncoderCore.idx_lt ⟨canonicalValue 2 (c i), ⟨c i, hc i, rfl⟩⟩
      ⟨canonicalValue 2 (c j), ⟨c j, hc j, rfl⟩⟩).2 hlt)

end FullOrder2WQO

/-! ### 3. Generic Pattern Code Encoder and Carlson's Common Carrier `X_n` -/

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

section CarlsonCarrier

/-- The `(2n + 8)`-element carrier `X_n` of Carlson (2016) Theorems 4.3 & 5.1:
`{r_0, …, r_{n+2}} ∪ {r_0 0, …, r_{n+2} 0} ∪ {r_0 00, r_{n+2} 00}` inside `{0, 1}*`. -/
inductive XNode (n : ℕ) where
  | r (k : Fin (n + 3))
  | r0 (k : Fin (n + 3))
  | r00Bot
  | r00Top
  deriving DecidableEq

/-- Lexicographic index of `u ∈ X_n` in `{0, …, 2n + 7}`:
`r_0 ↦ 0, r_0 0 ↦ 1, r_0 00 ↦ 2, r_k ↦ 2k + 1 (k ≥ 1), r_k 0 ↦ 2k + 2 (k ≥ 1), r_{n+2} 00 ↦ 2n + 7`. -/
def XNode.toIdx {n : ℕ} : XNode n → ℕ
  | .r k => if k.val = 0 then 0 else 2 * k.val + 1
  | .r0 k => if k.val = 0 then 1 else 2 * k.val + 2
  | .r00Bot => 2
  | .r00Top => 2 * n + 7

theorem XNode.toIdx_lt {n : ℕ} (u : XNode n) : u.toIdx < 2 * n + 8 := by
  cases u with
  | r k => simp only [XNode.toIdx]; split_ifs <;> omega
  | r0 k => simp only [XNode.toIdx]; split_ifs <;> omega
  | r00Bot => simp only [XNode.toIdx]; omega
  | r00Top => simp only [XNode.toIdx]; omega

/-- Inverse map from `{0, …, 2n + 7}` to `XNode n`. -/
def XNode.ofIdx (n x : ℕ) (hx : x < 2 * n + 8) : XNode n :=
  if h0 : x = 0 then .r ⟨0, by omega⟩
  else if h1 : x = 1 then .r0 ⟨0, by omega⟩
  else if h2 : x = 2 then .r00Bot
  else if htop : x = 2 * n + 7 then .r00Top
  else if hodd : x % 2 = 1 then .r ⟨(x - 1) / 2, by omega⟩
  else .r0 ⟨(x - 2) / 2, by omega⟩

theorem XNode.toIdx_ofIdx (n x : ℕ) (hx : x < 2 * n + 8) :
    (XNode.ofIdx n x hx).toIdx = x := by
  unfold XNode.ofIdx
  split_ifs with h0 h1 h2 htop hodd
  · simp [XNode.toIdx, h0]
  · simp [XNode.toIdx, h1]
  · simp [XNode.toIdx, h2]
  · simp [XNode.toIdx, htop]
  · simp only [XNode.toIdx]
    have hpos : (x - 1) / 2 ≠ 0 := by omega
    rw [if_neg hpos]; omega
  · simp only [XNode.toIdx]
    have hpos : (x - 2) / 2 ≠ 0 := by omega
    rw [if_neg hpos]; omega

theorem XNode.ofIdx_toIdx {n : ℕ} (u : XNode n) :
    XNode.ofIdx n u.toIdx u.toIdx_lt = u := by
  cases u with
  | r k =>
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk0]; simp [XNode.toIdx, XNode.ofIdx]
    · unfold XNode.ofIdx
      have hi : (XNode.r k).toIdx = 2 * k.val + 1 := by simp [XNode.toIdx, hk]
      have h0 : (XNode.r k).toIdx ≠ 0 := by omega
      have h1 : (XNode.r k).toIdx ≠ 1 := by omega
      have h2 : (XNode.r k).toIdx ≠ 2 := by omega
      have htop : (XNode.r k).toIdx ≠ 2 * n + 7 := by omega
      have hodd : (XNode.r k).toIdx % 2 = 1 := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg htop, dif_pos hodd]
      congr 1; apply Fin.ext; dsimp; omega
  | r0 k =>
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk0]; simp [XNode.toIdx, XNode.ofIdx]
    · unfold XNode.ofIdx
      have hi : (XNode.r0 k).toIdx = 2 * k.val + 2 := by simp [XNode.toIdx, hk]
      have h0 : (XNode.r0 k).toIdx ≠ 0 := by omega
      have h1 : (XNode.r0 k).toIdx ≠ 1 := by omega
      have h2 : (XNode.r0 k).toIdx ≠ 2 := by omega
      have htop : (XNode.r0 k).toIdx ≠ 2 * n + 7 := by omega
      have hodd : ¬ (XNode.r0 k).toIdx % 2 = 1 := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg htop, dif_neg hodd]
      congr 1; apply Fin.ext; dsimp; omega
  | r00Bot => simp [XNode.toIdx, XNode.ofIdx]
  | r00Top =>
    unfold XNode.ofIdx
    have hi : (XNode.r00Top (n := n)).toIdx = 2 * n + 7 := rfl
    have h0 : (XNode.r00Top (n := n)).toIdx ≠ 0 := by omega
    have h1 : (XNode.r00Top (n := n)).toIdx ≠ 1 := by omega
    have h2 : (XNode.r00Top (n := n)).toIdx ≠ 2 := by omega
    rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos hi]

theorem XNode.toIdx_injective {n : ℕ} : Function.Injective (@XNode.toIdx n) := by
  intro u v h
  have hu := XNode.ofIdx_toIdx u
  have hv := XNode.ofIdx_toIdx v
  rw [← hu, ← hv]
  congr 1

/-- Prefix partial order `≤₁` on `X_n ⊆ {0, 1}*`. -/
def xLe1 {n : ℕ} : XNode n → XNode n → Bool
  | .r a, .r b => decide (a.val ≤ b.val)
  | .r a, .r0 b => decide (a.val ≤ b.val)
  | .r a, .r00Bot => decide (a.val = 0)
  | .r _, .r00Top => true
  | .r0 a, .r0 b => decide (a.val = b.val)
  | .r0 a, .r00Bot => decide (a.val = 0)
  | .r0 a, .r00Top => decide (a.val = n + 2)
  | .r00Bot, .r00Bot => true
  | .r00Top, .r00Top => true
  | _, _ => false

theorem xLe1_refl {n : ℕ} (u : XNode n) : xLe1 u u = true := by
  cases u <;> simp [xLe1]

theorem xLe1_toIdx_le {n : ℕ} {u v : XNode n} (h : xLe1 u v = true) :
    u.toIdx ≤ v.toIdx := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ | _ | _ <;>
    rcases v with ⟨b, hb⟩ | ⟨b, hb⟩ | _ | _ <;>
    simp [xLe1, XNode.toIdx] at h ⊢ <;> split_ifs <;> omega

theorem xLe1_antisymm {n : ℕ} {u v : XNode n} (h1 : xLe1 u v = true) (h2 : xLe1 v u = true) :
    u = v :=
  XNode.toIdx_injective (le_antisymm (xLe1_toIdx_le h1) (xLe1_toIdx_le h2))

theorem xLe1_trans {n : ℕ} {u v w : XNode n}
    (h1 : xLe1 u v = true) (h2 : xLe1 v w = true) : xLe1 u w = true := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ | _ | _ <;>
    rcases v with ⟨b, hb⟩ | ⟨b, hb⟩ | _ | _ <;>
    rcases w with ⟨c, hc⟩ | ⟨c, hc⟩ | _ | _ <;>
    simp [xLe1] at h1 h2 ⊢ <;> omega

theorem xLe1_respects_lex {n : ℕ} {u v w : XNode n}
    (huv : u.toIdx ≤ v.toIdx) (hvw : v.toIdx ≤ w.toIdx) (huw : xLe1 u w = true) :
    xLe1 u v = true := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ | _ | _ <;>
    rcases v with ⟨b, hb⟩ | ⟨b, hb⟩ | _ | _ <;>
    rcases w with ⟨c, hc⟩ | ⟨c, hc⟩ | _ | _ <;>
    simp [xLe1, XNode.toIdx] at huv hvw huw ⊢ <;>
    split_ifs at huv hvw <;> omega

end CarlsonCarrier

/-! ### 4. Carlson (2016) Theorem 4.3 / Corollary 4.4: Order-2 Patterns Are NOT WQO Under Embeddings -/

section Order2NotWQOEmb

/-- Carlson's `≤₂` on `X_n` for Theorem 4.3:
`s = t`, or `(r_a, r_b)` with `a ≤ b`, or `(r_a, r_b 0)` with `a + 2 ≤ b`. -/
def xLe2Emb {n : ℕ} : XNode n → XNode n → Bool
  | .r a, .r b => decide (a.val ≤ b.val)
  | .r a, .r0 b => decide (a.val + 2 ≤ b.val)
  | .r0 a, .r0 b => decide (a.val = b.val)
  | .r00Bot, .r00Bot => true
  | .r00Top, .r00Top => true
  | _, _ => false

theorem xLe2Emb_refl {n : ℕ} (u : XNode n) : xLe2Emb u u = true := by
  cases u <;> simp [xLe2Emb]

theorem xLe2Emb_sub_le1 {n : ℕ} {u v : XNode n} (h : xLe2Emb u v = true) :
    xLe1 u v = true := by
  cases u <;> cases v <;> simp [xLe2Emb, xLe1] at h ⊢ <;> omega

theorem xLe2Emb_trans {n : ℕ} {u v w : XNode n}
    (h1 : xLe2Emb u v = true) (h2 : xLe2Emb v w = true) : xLe2Emb u w = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe2Emb] at h1 h2 ⊢ <;> omega

theorem xLe2Emb_respects_le1 {n : ℕ} {u v w : XNode n}
    (h1 : xLe1 u v = true) (h2 : xLe1 v w = true) (h3 : xLe2Emb u w = true) :
    xLe2Emb u v = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe1, xLe2Emb] at h1 h2 h3 ⊢ <;> omega

/-- Relation table for Carlson's Theorem 4.3 counterexample `P_n` on `Fin (2 * n + 8)`. -/
def embBadRel (n k i j : ℕ) : Bool :=
  if hi : i < 2 * n + 8 then
    if hj : j < 2 * n + 8 then
      let u := XNode.ofIdx n i hi
      let v := XNode.ofIdx n j hj
      if k = 1 then xLe1 u v
      else if k = 2 then xLe2Emb u v
      else false
    else false
  else false

/-- Original `ℕ` code for Carlson's `P_n` (`size = 2n + 8`). -/
def embBadCode (n : ℕ) : ℕ := encodePattern 2 (2 * n + 8) (embBadRel n)

theorem embBadCode_size (n : ℕ) : size (embBadCode n) = 2 * n + 8 :=
  encodePattern_size 2 (2 * n + 8) (embBadRel n)

theorem embBadCode_rel1 {n : ℕ} (u v : XNode n) :
    rel (embBadCode n) 1 u.toIdx v.toIdx ↔ xLe1 u v = true := by
  rw [embBadCode, encodePattern_rel (by omega) (by omega) u.toIdx_lt v.toIdx_lt]
  simp [embBadRel, u.toIdx_lt, v.toIdx_lt, XNode.ofIdx_toIdx]

theorem embBadCode_rel2 {n : ℕ} (u v : XNode n) :
    rel (embBadCode n) 2 u.toIdx v.toIdx ↔ xLe2Emb u v = true := by
  rw [embBadCode, encodePattern_rel (by omega) (by omega) u.toIdx_lt v.toIdx_lt]
  simp [embBadRel, u.toIdx_lt, v.toIdx_lt, XNode.ofIdx_toIdx]

/-- Every `embBadCode n` is a valid order-2 pattern (`pattern 2`). -/
theorem embBadCode_pattern (n : ℕ) : pattern 2 (embBadCode n) := by
  refine ⟨by rw [embBadCode_size]; omega, fun k hk x hx y hy z hz => ?_⟩
  rw [embBadCode_size] at hx hy hz
  let u := XNode.ofIdx n x hx
  let v := XNode.ofIdx n y hy
  let w := XNode.ofIdx n z hz
  have hu : u.toIdx = x := XNode.toIdx_ofIdx n x hx
  have hv : v.toIdx = y := XNode.toIdx_ofIdx n y hy
  have hw : w.toIdx = z := XNode.toIdx_ofIdx n z hz
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · rw [← hu, ← hv, ← hw]
    simp only [Nat.zero_add, embBadCode_rel1]
    simp only [rel, ↓reduceIte]
    exact ⟨xLe1_refl u, xLe1_toIdx_le, xLe1_trans, xLe1_respects_lex⟩
  · rw [← hu, ← hv, ← hw]
    simp only [Nat.reduceAdd, embBadCode_rel1, embBadCode_rel2]
    exact ⟨xLe2Emb_refl u, xLe2Emb_sub_le1, xLe2Emb_trans, xLe2Emb_respects_le1⟩

/-- Helper: strict `<₁` in `X_n`. -/
private def xLt1 {n : ℕ} (u v : XNode n) : Prop := xLe1 u v = true ∧ u ≠ v

/-- Helper: `t ∈ Z_n(s)` iff `s ≤₁ t` and `¬(s ≤₂ t)`. -/
private def inZ {n : ℕ} (s t : XNode n) : Prop := xLe1 s t = true ∧ xLe2Emb s t = false

private theorem inZ_r0_iff {n : ℕ} (t : XNode n) :
    inZ (.r ⟨0, by omega⟩) t ↔
      t = .r0 ⟨0, by omega⟩ ∨ t = .r00Bot ∨ t = .r0 ⟨1, by omega⟩ ∨ t = .r00Top := by
  cases t with
  | r k => simp [inZ, xLe1, xLe2Emb]
  | r0 k =>
    simp only [inZ, xLe1, xLe2Emb, Nat.zero_le, decide_true, true_and, decide_eq_false_iff_not,
      Nat.zero_add, not_le, reduceCtorEq, false_or, or_false, XNode.r0.injEq, Fin.ext_iff]
    omega
  | r00Bot => simp [inZ, xLe1, xLe2Emb]
  | r00Top => simp [inZ, xLe1, xLe2Emb]

private theorem inZ_rk_iff {n : ℕ} {k : Fin (n + 3)} (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ n + 1)
    (t : XNode n) :
    inZ (.r k) t ↔
      t = .r0 k ∨ t = .r0 ⟨k.val + 1, by omega⟩ ∨ t = .r00Top := by
  cases t with
  | r m =>
    simp only [inZ, xLe1, xLe2Emb, decide_eq_true_eq, decide_eq_false_iff_not, reduceCtorEq,
      or_self, iff_false]
    omega
  | r0 m =>
    simp only [inZ, xLe1, xLe2Emb, decide_eq_true_eq, decide_eq_false_iff_not, not_le,
      reduceCtorEq, or_false, XNode.r0.injEq, Fin.ext_iff]
    omega
  | r00Bot =>
    simp only [inZ, xLe1, xLe2Emb, decide_eq_true_eq, reduceCtorEq, or_self, iff_false]
    omega
  | r00Top => simp [inZ, xLe1, xLe2Emb]

/-- **Carlson (2016) Theorem 4.3**: For all `i < j`, `embBadCode i` does not admit an
exact embedding (even forgetting `≤₀`) into `embBadCode j`. -/
theorem embBadCode_not_emb_unordered {i j : ℕ} (hij : i < j) :
    ¬ CodeEmbUnordered 2 (embBadCode i) (embBadCode j) := by
  rintro ⟨g, hg_inj, hg_rel⟩
  -- Lift `g` to `h : XNode i → XNode j`.
  let h : XNode i → XNode j := fun u =>
    XNode.ofIdx j (g ⟨u.toIdx, by rw [embBadCode_size]; exact u.toIdx_lt⟩).val
      (lt_of_lt_of_eq (g ⟨u.toIdx, by rw [embBadCode_size]; exact u.toIdx_lt⟩).isLt
        (embBadCode_size j))
  have hh_idx : ∀ u : XNode i,
      (h u).toIdx = (g ⟨u.toIdx, by rw [embBadCode_size]; exact u.toIdx_lt⟩).val := fun u =>
    XNode.toIdx_ofIdx j _ _
  have hh_inj : Function.Injective h := by
    intro u v huv
    have hidx : (g ⟨u.toIdx, by rw [embBadCode_size]; exact u.toIdx_lt⟩).val =
        (g ⟨v.toIdx, by rw [embBadCode_size]; exact v.toIdx_lt⟩).val := by
      rw [← hh_idx u, ← hh_idx v, huv]
    have hfin := hg_inj (Fin.ext hidx)
    exact XNode.toIdx_injective (congrArg Fin.val hfin)
  have hh_le1 : ∀ u v : XNode i, xLe1 u v = true ↔ xLe1 (h u) (h v) = true := by
    intro u v
    rw [← embBadCode_rel1 u v, ← embBadCode_rel1 (h u) (h v), hh_idx u, hh_idx v]
    exact hg_rel 1 (by omega) (by omega) ⟨u.toIdx, _⟩ ⟨v.toIdx, _⟩
  have hh_le2 : ∀ u v : XNode i, xLe2Emb u v = true ↔ xLe2Emb (h u) (h v) = true := by
    intro u v
    rw [← embBadCode_rel2 u v, ← embBadCode_rel2 (h u) (h v), hh_idx u, hh_idx v]
    exact hg_rel 2 (by omega) (by omega) ⟨u.toIdx, _⟩ ⟨v.toIdx, _⟩
  have hh_lt1 : ∀ {u v : XNode i}, xLt1 u v → xLt1 (h u) (h v) := fun ⟨h1, hne⟩ =>
    ⟨(hh_le1 _ _).mp h1, fun heq => hne (hh_inj heq)⟩
  have hh_inZ : ∀ {s t : XNode i}, inZ s t → inZ (h s) (h t) := by
    intro s t ⟨h1, h2⟩
    refine ⟨(hh_le1 s t).mp h1, ?_⟩
    cases h2' : xLe2Emb (h s) (h t) with
    | false => rfl
    | true =>
      have := (hh_le2 s t).mpr h2'
      rw [h2] at this; cases this
  -- Non-`<₁`-maximal nodes in `X_j`: `u` has some `w` with `xLt1 u w`.
  have nonmax_j : ∀ {u w : XNode j}, xLt1 u w →
      (∃ k, u = .r k) ∨ u = .r0 ⟨0, by omega⟩ ∨ u = .r0 ⟨j + 2, by omega⟩ := by
    intro u w ⟨h1, hne⟩
    cases u with
    | r k => exact Or.inl ⟨k, rfl⟩
    | r0 k =>
      cases w with
      | r m => simp [xLe1] at h1
      | r0 m =>
        simp only [xLe1, decide_eq_true_eq] at h1
        exact absurd (congrArg XNode.r0 (Fin.ext h1)) hne
      | r00Bot =>
        simp only [xLe1, decide_eq_true_eq] at h1
        exact Or.inr (Or.inl (congrArg XNode.r0 (Fin.ext h1)))
      | r00Top =>
        simp only [xLe1, decide_eq_true_eq] at h1
        exact Or.inr (Or.inr (congrArg XNode.r0 (Fin.ext h1)))
    | r00Bot =>
      cases w <;> simp [xLe1] at h1
      exact absurd rfl hne
    | r00Top =>
      cases w <;> simp [xLe1] at h1
      exact absurd rfl hne
  -- Step 1: `h(r_0) = r_0`.
  -- `r_0` lies strictly below both `r_0 0` and `r_1`, which are incomparable and non-maximal.
  have h_r0_lt_r00 : xLt1 (.r ⟨0, by omega⟩ : XNode i) (.r0 ⟨0, by omega⟩) :=
    ⟨by simp [xLe1], by simp⟩
  have h_r0_lt_r1 : xLt1 (.r ⟨0, by omega⟩ : XNode i) (.r ⟨1, by omega⟩) :=
    ⟨by simp [xLe1], by simp⟩
  have h_r00_lt_bot : xLt1 (.r0 ⟨0, by omega⟩ : XNode i) .r00Bot :=
    ⟨by simp [xLe1], by simp⟩
  have h_r1_lt_r2 : xLt1 (.r ⟨1, by omega⟩ : XNode i) (.r ⟨2, by omega⟩) :=
    ⟨by simp [xLe1], by simp [Fin.ext_iff]⟩
  have h_r00_r1_incomp :
      xLe1 (h (.r0 ⟨0, by omega⟩)) (h (.r ⟨1, by omega⟩)) = false ∧
      xLe1 (h (.r ⟨1, by omega⟩)) (h (.r0 ⟨0, by omega⟩)) = false := by
    constructor
    · cases hc : xLe1 (h (.r0 ⟨0, by omega⟩)) (h (.r ⟨1, by omega⟩)) with
      | false => rfl
      | true => have := (hh_le1 _ _).mpr hc; simp [xLe1] at this
    · cases hc : xLe1 (h (.r ⟨1, by omega⟩)) (h (.r0 ⟨0, by omega⟩)) with
      | false => rfl
      | true => have := (hh_le1 _ _).mpr hc; simp [xLe1] at this
  have hr0_nm := nonmax_j (hh_lt1 h_r0_lt_r00)
  have hr00_nm := nonmax_j (hh_lt1 h_r00_lt_bot)
  have hr1_nm := nonmax_j (hh_lt1 h_r1_lt_r2)
  have h_r0_eq : h (.r ⟨0, by omega⟩) = .r ⟨0, by omega⟩ := by
    have hltA := hh_lt1 h_r0_lt_r00
    have hltB := hh_lt1 h_r0_lt_r1
    -- Both `h(r_0 0)` and `h(r_1)` are non-maximal in `X_j` and incomparable.
    -- Any two non-maximal elements strictly above `u ≠ r_0` are comparable.
    rcases hr0_nm with ⟨k, hk⟩ | hk | hk
    · by_cases hk0 : k.val = 0
      · rw [hk]; congr 1; exact Fin.ext hk0
      · -- `k ≥ 1`: every non-maximal `y >₁ r_k` is `r_m (m > k)` or `r0 (j+2)`.
        exfalso
        rw [hk] at hltA hltB
        rcases hr00_nm with ⟨m1, hm1⟩ | hm1 | hm1 <;>
          rcases hr1_nm with ⟨m2, hm2⟩ | hm2 | hm2 <;>
          rw [hm1] at hltA h_r00_r1_incomp <;>
          rw [hm2] at hltB h_r00_r1_incomp <;>
          simp only [xLt1, xLe1, decide_eq_true_eq, decide_eq_false_iff_not, not_le,
            reduceCtorEq, not_false_eq_true, and_true] at hltA hltB h_r00_r1_incomp <;>
          try contradiction
        all_goals (dsimp at hltA hltB h_r00_r1_incomp; omega)
    · exfalso
      rw [hk] at hltA
      rcases hr00_nm with ⟨m1, hm1⟩ | hm1 | hm1 <;>
        rw [hm1] at hltA <;> simp [xLt1, xLe1] at hltA
    · exfalso
      rw [hk] at hltA
      rcases hr00_nm with ⟨m1, hm1⟩ | hm1 | hm1 <;>
        rw [hm1] at hltA <;> simp [xLt1, xLe1] at hltA
  -- Step 2: `h(r_0 0) = r_0 0` and `h(r_0 00) = r_0 00`.
  have h_r00_eq : h (.r0 ⟨0, by omega⟩) = .r0 ⟨0, by omega⟩ := by
    have hltA := hh_lt1 h_r0_lt_r00
    have hltB := hh_lt1 h_r0_lt_r1
    have hltC := hh_lt1 h_r1_lt_r2
    have h_r2_nm := nonmax_j (hh_lt1 (show xLt1 (.r ⟨2, by omega⟩ : XNode i) (.r0 ⟨2, by omega⟩) from
      ⟨by simp [xLe1], by simp⟩))
    -- `h(r_1) ≠ r_0 0` because `h(r_1) <₁ h(r_2)` and `h(r_2)` is non-maximal.
    have hr1_ne_r00 : h (.r ⟨1, by omega⟩) ≠ .r0 ⟨0, by omega⟩ := by
      intro heq
      rw [heq] at hltC
      rcases h_r2_nm with ⟨m, hm⟩ | hm | hm <;>
        rw [hm] at hltC <;> simp [xLt1, xLe1] at hltC
    rcases hr00_nm with ⟨m1, hm1⟩ | hm1 | hm1
    · exfalso
      rcases hr1_nm with ⟨m2, hm2⟩ | hm2 | hm2
      · rw [hm1, hm2] at h_r00_r1_incomp; simp [xLe1] at h_r00_r1_incomp; omega
      · exact hr1_ne_r00 hm2
      · rw [hm1, hm2] at h_r00_r1_incomp; simp [xLe1] at h_r00_r1_incomp; omega
    · exact hm1
    · exfalso
      rcases hr1_nm with ⟨m2, hm2⟩ | hm2 | hm2
      · rw [hm1, hm2] at h_r00_r1_incomp; simp [xLe1] at h_r00_r1_incomp; omega
      · exact hr1_ne_r00 hm2
      · rw [hm1, hm2] at h_r00_r1_incomp; simp [xLe1] at h_r00_r1_incomp
  have h_bot_eq : h .r00Bot = .r00Bot := by
    have hlt := hh_lt1 h_r00_lt_bot
    rw [h_r00_eq] at hlt
    cases hbot : h .r00Bot with
    | r m => rw [hbot] at hlt; simp [xLt1, xLe1] at hlt
    | r0 m =>
      rw [hbot] at hlt; simp only [xLt1, xLe1, decide_eq_true_eq] at hlt
      exact absurd (congrArg XNode.r0 (Fin.ext hlt.1)) hlt.2
    | r00Bot => rfl
    | r00Top => rw [hbot] at hlt; simp [xLt1, xLe1] at hlt
  -- Step 3: `h(r_1) = r_1`, `h(r_1 0) = r_1 0`, `h(r_{i+2} 00) = r_{j+2} 00`.
  have h_r10_inZ : inZ (.r ⟨0, by omega⟩) (h (.r0 ⟨1, by omega⟩)) := by
    rw [← h_r0_eq]
    exact hh_inZ ((inZ_r0_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have h_top_inZ : inZ (.r ⟨0, by omega⟩) (h .r00Top) := by
    rw [← h_r0_eq]
    exact hh_inZ ((inZ_r0_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))))
  have h_top_cases : h .r00Top = .r0 ⟨1, by omega⟩ ∨ h .r00Top = .r00Top := by
    rcases (inZ_r0_iff _).mp h_top_inZ with h1 | h1 | h1 | h1
    · exact absurd (hh_inj (h1.trans h_r00_eq.symm)) (by simp)
    · exact absurd (hh_inj (h1.trans h_bot_eq.symm)) (by simp)
    · exact Or.inl h1
    · exact Or.inr h1
  have h_r10_cases : h (.r0 ⟨1, by omega⟩) = .r0 ⟨1, by omega⟩ ∨ h (.r0 ⟨1, by omega⟩) = .r00Top := by
    rcases (inZ_r0_iff _).mp h_r10_inZ with h1 | h1 | h1 | h1
    · exact absurd (hh_inj (h1.trans h_r00_eq.symm)) (by simp)
    · exact absurd (hh_inj (h1.trans h_bot_eq.symm)) (by simp)
    · exact Or.inl h1
    · exact Or.inr h1
  -- `r_0 <₁ r_1 <₁ r_1 0` and `r_1 <₁ r_{i+2} 00` forces `h(r_1) <₁ r_1 0` and `h(r_1) <₁ r_{j+2} 00`.
  have h_r1_lt_r10 : xLt1 (.r ⟨1, by omega⟩ : XNode i) (.r0 ⟨1, by omega⟩) :=
    ⟨by simp [xLe1], by simp⟩
  have h_r1_lt_top : xLt1 (.r ⟨1, by omega⟩ : XNode i) .r00Top :=
    ⟨by simp [xLe1], by simp⟩
  have h_r1_eq : h (.r ⟨1, by omega⟩) = .r ⟨1, by omega⟩ := by
    have hlt0 := hh_lt1 h_r0_lt_r1
    rw [h_r0_eq] at hlt0
    have hlt1 := hh_lt1 h_r1_lt_r10
    have hlt2 := hh_lt1 h_r1_lt_top
    have hne : h (.r0 ⟨1, by omega⟩) ≠ h .r00Top := fun heq => absurd (hh_inj heq) (by simp)
    have hlt_r10 : xLt1 (h (.r ⟨1, by omega⟩)) (.r0 ⟨1, by omega⟩) := by
      rcases h_r10_cases with h1 | h1 <;> rcases h_top_cases with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rwa [h1] at hlt1
      · rwa [h2] at hlt2
      · exact absurd (h1.trans h2.symm) hne
    cases hr1 : h (.r ⟨1, by omega⟩) with
    | r m =>
      rw [hr1] at hlt0 hlt_r10
      simp only [xLt1, xLe1, decide_eq_true_eq, ne_eq, XNode.r.injEq, Fin.ext_iff] at hlt0 hlt_r10
      congr 1; apply Fin.ext
      have hmod : 1 % (j + 3) = 1 := Nat.mod_eq_of_lt (by omega)
      dsimp at hlt0 hlt_r10 ⊢; omega
    | r0 m =>
      rw [hr1] at hlt_r10; simp only [xLt1, xLe1, decide_eq_true_eq] at hlt_r10
      exact absurd (congrArg XNode.r0 (Fin.ext hlt_r10.1)) hlt_r10.2
    | r00Bot => rw [hr1] at hlt_r10; simp [xLt1, xLe1] at hlt_r10
    | r00Top => rw [hr1] at hlt_r10; simp [xLt1, xLe1] at hlt_r10
  -- Since `r_1 <₁ r_2 <₁ r_{i+2} 00`, `h(r_{i+2} 00) ≠ r_1 0`.
  have h_top_eq : h .r00Top = .r00Top := by
    rcases h_top_cases with h1 | h1
    · exfalso
      have hltA := hh_lt1 h_r1_lt_r2
      have hltB := hh_lt1 (show xLt1 (.r ⟨2, by omega⟩ : XNode i) .r00Top from ⟨by simp [xLe1], by simp⟩)
      rw [h_r1_eq] at hltA
      rw [h1] at hltB
      cases hr2 : h (.r ⟨2, by omega⟩) with
      | r m => rw [hr2] at hltA hltB; simp [xLt1, xLe1, Fin.ext_iff] at hltA hltB; omega
      | r0 m =>
        rw [hr2] at hltB; simp only [xLt1, xLe1, decide_eq_true_eq] at hltB
        exact absurd (congrArg XNode.r0 (Fin.ext hltB.1)) hltB.2
      | r00Bot => rw [hr2] at hltB; simp [xLt1, xLe1] at hltB
      | r00Top => rw [hr2] at hltB; simp [xLt1, xLe1] at hltB
    · exact h1
  have h_r10_eq : h (.r0 ⟨1, by omega⟩) = .r0 ⟨1, by omega⟩ := by
    rcases h_r10_cases with h1 | h1
    · exact h1
    · exact absurd (hh_inj (h1.trans h_top_eq.symm)) (by simp)
  -- Step 4: Induction on `k` (`1 ≤ k ≤ i + 1`): `h(r_k) = r_k ∧ h(r_k 0) = r_k 0`.
  have h_ind : ∀ k, (hk1 : 1 ≤ k) → (hk2 : k ≤ i + 1) →
      h (.r ⟨k, by omega⟩) = .r ⟨k, by omega⟩ ∧
      h (.r0 ⟨k, by omega⟩) = .r0 ⟨k, by omega⟩ := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨h_r1_eq, h_r10_eq⟩
      · have ⟨ih_r, ih_r0⟩ := ih (by omega) (by omega)
        -- `r_{m+1} 0 ∈ Z_i(r_m)` gives `h(r_{m+1} 0) ∈ Z_j(r_m)`.
        have h_next0_inZ : inZ (.r ⟨m, by omega⟩) (h (.r0 ⟨m + 1, by omega⟩)) := by
          rw [← ih_r]
          exact hh_inZ ((inZ_rk_iff (k := ⟨m, by omega⟩) (by dsimp; omega) (by dsimp; omega) _).mpr
            (Or.inr (Or.inl rfl)))
        have h_next0_eq : h (.r0 ⟨m + 1, by omega⟩) = .r0 ⟨m + 1, by omega⟩ := by
          rcases (inZ_rk_iff (k := ⟨m, by omega⟩) (by dsimp; omega) (by dsimp; omega) _).mp
            h_next0_inZ with h1 | h1 | h1
          · exact absurd (hh_inj (h1.trans ih_r0.symm)) (by simp [Fin.ext_iff])
          · exact h1
          · exact absurd (hh_inj (h1.trans h_top_eq.symm)) (by simp)
        -- `r_m <₁ h(r_{m+1}) <₁ r_{m+1} 0` forces `h(r_{m+1}) = r_{m+1}`.
        have h_next_eq : h (.r ⟨m + 1, by omega⟩) = .r ⟨m + 1, by omega⟩ := by
          have hltA := hh_lt1 (show xLt1 (.r ⟨m, by omega⟩ : XNode i) (.r ⟨m + 1, by omega⟩) from
            ⟨by simp [xLe1], by simp [Fin.ext_iff]⟩)
          have hltB := hh_lt1 (show xLt1 (.r ⟨m + 1, by omega⟩ : XNode i) (.r0 ⟨m + 1, by omega⟩) from
            ⟨by simp [xLe1], by simp⟩)
          rw [ih_r] at hltA
          rw [h_next0_eq] at hltB
          cases hrm : h (.r ⟨m + 1, by omega⟩) with
          | r a =>
            rw [hrm] at hltA hltB
            simp [xLt1, xLe1, Fin.ext_iff] at hltA hltB
            congr 1; exact Fin.ext (by dsimp at hltA hltB ⊢; omega)
          | r0 a =>
            rw [hrm] at hltB; simp only [xLt1, xLe1, decide_eq_true_eq] at hltB
            exact absurd (congrArg XNode.r0 (Fin.ext hltB.1)) hltB.2
          | r00Bot => rw [hrm] at hltB; simp [xLt1, xLe1] at hltB
          | r00Top => rw [hrm] at hltB; simp [xLt1, xLe1] at hltB
        exact ⟨h_next_eq, h_next0_eq⟩
  -- Step 5: Final contradiction at `k = i + 1`.
  have ⟨h_ri1, h_ri10⟩ := h_ind (i + 1) (by omega) le_rfl
  have h_ri20_inZ : inZ (.r ⟨i + 1, by omega⟩) (h (.r0 ⟨i + 2, by omega⟩)) := by
    rw [← h_ri1]
    exact hh_inZ ((inZ_rk_iff (k := ⟨i + 1, by omega⟩) (by dsimp; omega) le_rfl _).mpr
      (Or.inr (Or.inl rfl)))
  have h_ri20_eq : h (.r0 ⟨i + 2, by omega⟩) = .r0 ⟨i + 2, by omega⟩ := by
    rcases (inZ_rk_iff (k := ⟨i + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) _).mp
      h_ri20_inZ with h1 | h1 | h1
    · exact absurd (hh_inj (h1.trans h_ri10.symm)) (by simp [Fin.ext_iff])
    · exact h1
    · exact absurd (hh_inj (h1.trans h_top_eq.symm)) (by simp)
  -- In `P_i`, `r_{i+2} 0 ≤₁ r_{i+2} 00`, so in `P_j`, `r_{i+2} 0 ≤₁ r_{j+2} 00`, impossible for `i < j`.
  have h1_bad : xLe1 (h (.r0 ⟨i + 2, by omega⟩)) (h .r00Top) = true :=
    (hh_le1 _ _).mp (by simp [xLe1])
  rw [h_ri20_eq, h_top_eq] at h1_bad
  simp [xLe1] at h1_bad
  omega

/-- **Carlson (2016) Corollary 4.4**: Valid order-2 patterns are NOT WQO under exact
embeddings `CodeEmbN 2` (nor under unordered exact embeddings `CodeEmbUnordered 2`). -/
theorem pattern2_not_wqo_emb :
    ∃ c : ℕ → ℕ, (∀ n, pattern 2 (c n)) ∧ ∀ i j, i < j → ¬ CodeEmbN 2 (c i) (c j) :=
  ⟨embBadCode, embBadCode_pattern, fun _ _ hij h =>
    embBadCode_not_emb_unordered hij (codeEmbN_imp_unordered h)⟩

/-- Refutation of `OriginalProblems.Patterns.ii4` for order-2 patterns under `CodeEmbN 2`. -/
theorem not_ii4_pattern2_emb :
    ¬ OriginalProblems.Patterns.ii4 2 (fun _ => True) (CodeEmbN 2) := by
  intro hii4
  obtain ⟨i, j, hij, hemb⟩ := hii4 embBadCode (fun n => ⟨embBadCode_pattern n, trivial⟩)
  exact embBadCode_not_emb_unordered hij (codeEmbN_imp_unordered hemb)

end Order2NotWQOEmb

/-! ### 5. Carlson (2016) Theorem 5.1 / Corollary 5.2: Order-3 Height-1 Patterns Are NOT WQO Under Coverings -/

section Order3NotWQOCovers

/-- Carlson's `≤₂` on `X_n` for Theorem 5.1:
`s = t`, or `(r_a, r_b)` with `a ≤ b`, or `(r_a, r_b 0)` with `a < b`. -/
def xLe2Cov3 {n : ℕ} : XNode n → XNode n → Bool
  | .r a, .r b => decide (a.val ≤ b.val)
  | .r a, .r0 b => decide (a.val < b.val)
  | .r0 a, .r0 b => decide (a.val = b.val)
  | .r00Bot, .r00Bot => true
  | .r00Top, .r00Top => true
  | _, _ => false

/-- Carlson's `≤₃` on `X_n` for Theorem 5.1 (of `<₃`-height 1):
`s = t`, or `(r_a, r_{a+1} 0)`. -/
def xLe3Cov3 {n : ℕ} : XNode n → XNode n → Bool
  | .r a, .r b => decide (a.val = b.val)
  | .r a, .r0 b => decide (a.val + 1 = b.val)
  | .r0 a, .r0 b => decide (a.val = b.val)
  | .r00Bot, .r00Bot => true
  | .r00Top, .r00Top => true
  | _, _ => false

theorem xLe2Cov3_refl {n : ℕ} (u : XNode n) : xLe2Cov3 u u = true := by
  cases u <;> simp [xLe2Cov3]

theorem xLe2Cov3_sub_le1 {n : ℕ} {u v : XNode n} (h : xLe2Cov3 u v = true) :
    xLe1 u v = true := by
  cases u <;> cases v <;> simp [xLe2Cov3, xLe1] at h ⊢ <;> omega

theorem xLe2Cov3_trans {n : ℕ} {u v w : XNode n}
    (h1 : xLe2Cov3 u v = true) (h2 : xLe2Cov3 v w = true) : xLe2Cov3 u w = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe2Cov3] at h1 h2 ⊢ <;> omega

theorem xLe2Cov3_respects_le1 {n : ℕ} {u v w : XNode n}
    (h1 : xLe1 u v = true) (h2 : xLe1 v w = true) (h3 : xLe2Cov3 u w = true) :
    xLe2Cov3 u v = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe1, xLe2Cov3] at h1 h2 h3 ⊢ <;> omega

theorem xLe3Cov3_refl {n : ℕ} (u : XNode n) : xLe3Cov3 u u = true := by
  cases u <;> simp [xLe3Cov3]

theorem xLe3Cov3_sub_le2 {n : ℕ} {u v : XNode n} (h : xLe3Cov3 u v = true) :
    xLe2Cov3 u v = true := by
  cases u <;> cases v <;> simp [xLe3Cov3, xLe2Cov3] at h ⊢ <;> omega

theorem xLe3Cov3_trans {n : ℕ} {u v w : XNode n}
    (h1 : xLe3Cov3 u v = true) (h2 : xLe3Cov3 v w = true) : xLe3Cov3 u w = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe3Cov3] at h1 h2 ⊢ <;> omega

theorem xLe3Cov3_respects_le2 {n : ℕ} {u v w : XNode n}
    (h1 : xLe2Cov3 u v = true) (h2 : xLe2Cov3 v w = true) (h3 : xLe3Cov3 u w = true) :
    xLe3Cov3 u v = true := by
  cases u <;> cases v <;> cases w <;> simp [xLe2Cov3, xLe3Cov3] at h1 h2 h3 ⊢ <;> omega

/-- Relation table for Carlson's Theorem 5.1 counterexample `Q_n` on `Fin (2 * n + 8)`. -/
def cov3BadRel (n k i j : ℕ) : Bool :=
  if hi : i < 2 * n + 8 then
    if hj : j < 2 * n + 8 then
      let u := XNode.ofIdx n i hi
      let v := XNode.ofIdx n j hj
      if k = 1 then xLe1 u v
      else if k = 2 then xLe2Cov3 u v
      else if k = 3 then xLe3Cov3 u v
      else false
    else false
  else false

/-- Original `ℕ` code for Carlson's `Q_n` (`size = 2n + 8`, `<₃`-height 1). -/
def cov3BadCode (n : ℕ) : ℕ := encodePattern 3 (2 * n + 8) (cov3BadRel n)

theorem cov3BadCode_size (n : ℕ) : size (cov3BadCode n) = 2 * n + 8 :=
  encodePattern_size 3 (2 * n + 8) (cov3BadRel n)

theorem cov3BadCode_rel1 {n : ℕ} (u v : XNode n) :
    rel (cov3BadCode n) 1 u.toIdx v.toIdx ↔ xLe1 u v = true := by
  rw [cov3BadCode, encodePattern_rel (by omega) (by omega) u.toIdx_lt v.toIdx_lt]
  simp [cov3BadRel, u.toIdx_lt, v.toIdx_lt, XNode.ofIdx_toIdx]

theorem cov3BadCode_rel2 {n : ℕ} (u v : XNode n) :
    rel (cov3BadCode n) 2 u.toIdx v.toIdx ↔ xLe2Cov3 u v = true := by
  rw [cov3BadCode, encodePattern_rel (by omega) (by omega) u.toIdx_lt v.toIdx_lt]
  simp [cov3BadRel, u.toIdx_lt, v.toIdx_lt, XNode.ofIdx_toIdx]

theorem cov3BadCode_rel3 {n : ℕ} (u v : XNode n) :
    rel (cov3BadCode n) 3 u.toIdx v.toIdx ↔ xLe3Cov3 u v = true := by
  rw [cov3BadCode, encodePattern_rel (by omega) (by omega) u.toIdx_lt v.toIdx_lt]
  simp [cov3BadRel, u.toIdx_lt, v.toIdx_lt, XNode.ofIdx_toIdx]

/-- Every `cov3BadCode n` is a valid order-3 pattern (`pattern 3`). -/
theorem cov3BadCode_pattern (n : ℕ) : pattern 3 (cov3BadCode n) := by
  refine ⟨by rw [cov3BadCode_size]; omega, fun k hk x hx y hy z hz => ?_⟩
  rw [cov3BadCode_size] at hx hy hz
  let u := XNode.ofIdx n x hx
  let v := XNode.ofIdx n y hy
  let w := XNode.ofIdx n z hz
  have hu : u.toIdx = x := XNode.toIdx_ofIdx n x hx
  have hv : v.toIdx = y := XNode.toIdx_ofIdx n y hy
  have hw : w.toIdx = z := XNode.toIdx_ofIdx n z hz
  have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk012 with rfl | rfl | rfl
  · rw [← hu, ← hv, ← hw]
    simp only [Nat.zero_add, cov3BadCode_rel1]
    simp only [rel, ↓reduceIte]
    exact ⟨xLe1_refl u, xLe1_toIdx_le, xLe1_trans, xLe1_respects_lex⟩
  · rw [← hu, ← hv, ← hw]
    simp only [Nat.reduceAdd, cov3BadCode_rel1, cov3BadCode_rel2]
    exact ⟨xLe2Cov3_refl u, xLe2Cov3_sub_le1, xLe2Cov3_trans, xLe2Cov3_respects_le1⟩
  · rw [← hu, ← hv, ← hw]
    simp only [Nat.reduceAdd, cov3BadCode_rel2, cov3BadCode_rel3]
    exact ⟨xLe3Cov3_refl u, xLe3Cov3_sub_le2, xLe3Cov3_trans, xLe3Cov3_respects_le2⟩

/-- Every `cov3BadCode n` has `<₃`-height at most 1: every node has at most one strict
`<₃`-predecessor (`depth3 (cov3BadCode n) x ≤ 1`). -/
theorem cov3BadCode_depth3_le_one (n x : ℕ) (hx : x < size (cov3BadCode n)) :
    depth3 (cov3BadCode n) x ≤ 1 := by
  classical
  rw [cov3BadCode_size] at hx
  rw [depth3, Finset.card_le_one]
  intro a ha b hb
  simp only [pred3, Finset.mem_filter, Finset.mem_range] at ha hb
  have ha_lt : a < 2 * n + 8 := ha.1.trans hx
  have hb_lt : b < 2 * n + 8 := hb.1.trans hx
  set ua := XNode.ofIdx n a ha_lt
  set ub := XNode.ofIdx n b hb_lt
  set ux := XNode.ofIdx n x hx
  have hua : ua.toIdx = a := XNode.toIdx_ofIdx n a ha_lt
  have hub : ub.toIdx = b := XNode.toIdx_ofIdx n b hb_lt
  have hux : ux.toIdx = x := XNode.toIdx_ofIdx n x hx
  have h3a : xLe3Cov3 ua ux = true := by
    rw [← cov3BadCode_rel3, hua, hux]; exact ha.2
  have h3b : xLe3Cov3 ub ux = true := by
    rw [← cov3BadCode_rel3, hub, hux]; exact hb.2
  have hne_a : ua ≠ ux := fun h => by have := congrArg XNode.toIdx h; omega
  have hne_b : ub ≠ ux := fun h => by have := congrArg XNode.toIdx h; omega
  have heq : ua = ub := by
    clear_value ua ub ux
    cases ua <;> cases ub <;> cases ux <;>
      simp only [xLe3Cov3, decide_eq_true_eq, Bool.false_eq_true] at h3a h3b <;>
      try contradiction
    all_goals
      first
      | exact rfl
      | exact absurd rfl hne_a
      | exact absurd (congrArg XNode.r (Fin.ext h3a)) hne_a
      | exact absurd (congrArg XNode.r0 (Fin.ext h3a)) hne_a
      | exact absurd (congrArg XNode.r0 (Fin.ext h3b)) hne_b
      | (congr 1; exact Fin.ext (by omega))
  rw [← hua, ← hub, heq]

/-- Helper: strict `<₃` in `Q_n`. -/
private def xLt3 {n : ℕ} (u v : XNode n) : Prop := xLe3Cov3 u v = true ∧ u ≠ v

private theorem xLt3_iff {n : ℕ} {u v : XNode n} :
    xLt3 u v ↔ ∃ k : ℕ, ∃ hk : k + 1 < n + 3,
      u = .r ⟨k, by omega⟩ ∧ v = .r0 ⟨k + 1, hk⟩ := by
  constructor
  · rintro ⟨h3, hne⟩
    cases u with
    | r a =>
      cases v with
      | r b => simp [xLe3Cov3] at h3; exact absurd (congrArg XNode.r (Fin.ext h3)) hne
      | r0 b =>
        simp [xLe3Cov3] at h3
        refine ⟨a.val, by omega, rfl, ?_⟩
        congr 1; exact Fin.ext h3.symm
      | r00Bot => simp [xLe3Cov3] at h3
      | r00Top => simp [xLe3Cov3] at h3
    | r0 a =>
      cases v with
      | r b => simp [xLe3Cov3] at h3
      | r0 b => simp [xLe3Cov3] at h3; exact absurd (congrArg XNode.r0 (Fin.ext h3)) hne
      | r00Bot => simp [xLe3Cov3] at h3
      | r00Top => simp [xLe3Cov3] at h3
    | r00Bot =>
      cases v <;> simp [xLe3Cov3] at h3
      exact absurd rfl hne
    | r00Top =>
      cases v <;> simp [xLe3Cov3] at h3
      exact absurd rfl hne
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨by simp [xLe3Cov3], by simp⟩

/-- **Carlson (2016) Theorem 5.1**: For all `i < j`, `cov3BadCode i` does not admit an
order-3 covering (even forgetting `≤₀`) into `cov3BadCode j`. -/
theorem cov3BadCode_not_covers_unordered {i j : ℕ} (hij : i < j) :
    ¬ CodeCoversUnordered 3 (cov3BadCode i) (cov3BadCode j) := by
  classical
  rintro ⟨g, hg_inj, hg_rel⟩
  let h : XNode i → XNode j := fun u =>
    XNode.ofIdx j (g ⟨u.toIdx, by rw [cov3BadCode_size]; exact u.toIdx_lt⟩).val
      (lt_of_lt_of_eq (g ⟨u.toIdx, by rw [cov3BadCode_size]; exact u.toIdx_lt⟩).isLt
        (cov3BadCode_size j))
  have hh_idx : ∀ u : XNode i,
      (h u).toIdx = (g ⟨u.toIdx, by rw [cov3BadCode_size]; exact u.toIdx_lt⟩).val := fun u =>
    XNode.toIdx_ofIdx j _ _
  have hh_inj : Function.Injective h := by
    intro u v huv
    have hidx : (g ⟨u.toIdx, by rw [cov3BadCode_size]; exact u.toIdx_lt⟩).val =
        (g ⟨v.toIdx, by rw [cov3BadCode_size]; exact v.toIdx_lt⟩).val := by
      rw [← hh_idx u, ← hh_idx v, huv]
    have hfin := hg_inj (Fin.ext hidx)
    exact XNode.toIdx_injective (congrArg Fin.val hfin)
  have hh_le1 : ∀ {u v : XNode i}, xLe1 u v = true → xLe1 (h u) (h v) = true := by
    intro u v huv
    rw [← cov3BadCode_rel1 (h u) (h v), hh_idx u, hh_idx v]
    exact hg_rel 1 (by omega) (by omega) ⟨u.toIdx, _⟩ ⟨v.toIdx, _⟩
      ((cov3BadCode_rel1 u v).mpr huv)
  have hh_le3 : ∀ {u v : XNode i}, xLe3Cov3 u v = true → xLe3Cov3 (h u) (h v) = true := by
    intro u v huv
    rw [← cov3BadCode_rel3 (h u) (h v), hh_idx u, hh_idx v]
    exact hg_rel 3 (by omega) (by omega) ⟨u.toIdx, _⟩ ⟨v.toIdx, _⟩
      ((cov3BadCode_rel3 u v).mpr huv)
  have hh_lt1 : ∀ {u v : XNode i}, xLt1 u v → xLt1 (h u) (h v) := fun ⟨h1, hne⟩ =>
    ⟨hh_le1 h1, fun heq => hne (hh_inj heq)⟩
  have hh_lt3 : ∀ {u v : XNode i}, xLt3 u v → xLt3 (h u) (h v) := fun ⟨h3, hne⟩ =>
    ⟨hh_le3 h3, fun heq => hne (hh_inj heq)⟩
  -- Step 1: `h(r_{i+1}) = r_{j+1}`.
  have h_top3 : xLt3 (h (.r ⟨i + 1, by omega⟩)) (h (.r0 ⟨i + 2, by omega⟩)) :=
    hh_lt3 ⟨by simp [xLe3Cov3], by simp⟩
  obtain ⟨k, hk, h_ri1, h_ri20⟩ := xLt3_iff.mp h_top3
  have h_ri20_lt_top : xLt1 (h (.r0 ⟨i + 2, by omega⟩)) (h .r00Top) :=
    hh_lt1 ⟨by simp [xLe1], by simp⟩
  rw [h_ri20] at h_ri20_lt_top
  have hk_eq : k = j + 1 := by
    cases htop : h .r00Top with
    | r m => rw [htop] at h_ri20_lt_top; simp [xLt1, xLe1] at h_ri20_lt_top
    | r0 m =>
      rw [htop] at h_ri20_lt_top; simp only [xLt1, xLe1, decide_eq_true_eq] at h_ri20_lt_top
      exact absurd (congrArg XNode.r0 (Fin.ext h_ri20_lt_top.1)) h_ri20_lt_top.2
    | r00Bot => rw [htop] at h_ri20_lt_top; simp [xLt1, xLe1] at h_ri20_lt_top
    | r00Top => rw [htop] at h_ri20_lt_top; simp [xLt1, xLe1] at h_ri20_lt_top; omega
  have h_base : h (.r ⟨i + 1, by omega⟩) = .r ⟨j + 1, by omega⟩ := by
    rw [h_ri1]; congr 1; exact Fin.ext hk_eq
  -- Step 2: Downward induction on `d ≤ i + 1`: `h(r_{i+1-d}) = r_{j+1-d}`.
  have h_down : ∀ d, (hd : d ≤ i + 1) →
      h (.r ⟨i + 1 - d, by omega⟩) = .r ⟨j + 1 - d, by omega⟩ := by
    intro d hd
    induction d with
    | zero => simpa using h_base
    | succ d ih =>
      have hprev := ih (by omega)
      have ha_eq : i + 1 - (d + 1) + 1 = i + 1 - d := by omega
      have h3 : xLt3 (h (.r ⟨i + 1 - (d + 1), by omega⟩)) (h (.r0 ⟨i + 1 - d, by omega⟩)) :=
        hh_lt3 ⟨by simp [xLe3Cov3]; omega, by simp⟩
      obtain ⟨m, hm, h_rm, h_rm10⟩ := xLt3_iff.mp h3
      have hltA := hh_lt1 (show xLt1 (.r ⟨i + 1 - (d + 1), by omega⟩ : XNode i)
          (.r ⟨i + 1 - d, by omega⟩) from ⟨by simp [xLe1]; omega, by simp [Fin.ext_iff]; omega⟩)
      have hltB := hh_lt1 (show xLt1 (.r ⟨i + 1 - d, by omega⟩ : XNode i)
          (.r0 ⟨i + 1 - d, by omega⟩) from ⟨by simp [xLe1], by simp⟩)
      rw [h_rm, hprev] at hltA
      rw [hprev, h_rm10] at hltB
      simp [xLt1, xLe1, Fin.ext_iff] at hltA hltB
      have hm_eq : m = j + 1 - (d + 1) := by omega
      rw [h_rm]; congr 1; exact Fin.ext hm_eq
  have h_r0_eq : h (.r ⟨0, by omega⟩) = .r ⟨j - i, by omega⟩ := by
    have h0 := h_down (i + 1) le_rfl
    have hi0 : i + 1 - (i + 1) = 0 := by omega
    have hj0 : j + 1 - (i + 1) = j - i := by omega
    simpa [hi0, hj0] using h0
  -- Step 3: Counting contradiction on `{x ∈ X_i | r_0 <₁ x}` (size `2i + 7`)
  -- mapped injectively into `{y ∈ X_j | r_{j-i} <₁ y}` (size `2i + 6`).
  let A : Finset ℕ := (Finset.range (2 * i + 8)).filter (fun x => x ≠ 0)
  let B : Finset ℕ := (Finset.range (2 * j + 8)).filter (fun y =>
    ∃ hy : y < 2 * j + 8, xLt1 (.r ⟨j - i, by omega⟩) (XNode.ofIdx j y hy))
  have hA_card : A.card = 2 * i + 7 := by
    have hA_eq : A = (Finset.range (2 * i + 8)).erase 0 := by
      ext x; simp [A, Finset.mem_erase, and_comm]
    rw [hA_eq, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  -- Every element `y ∈ B` satisfies `y ≥ 2 * (j - i) + 2` (since `j - i ≥ 1` and `r_{j-i} <₁ y`).
  have hB_sub : B ⊆ Finset.Ico (2 * (j - i) + 2) (2 * j + 8) := by
    intro y hy
    simp only [B, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hy_lt, _, h1, hne⟩ := hy
    rw [Finset.mem_Ico]
    refine ⟨?_, hy_lt⟩
    have hidx : (XNode.ofIdx j y hy_lt).toIdx = y := XNode.toIdx_ofIdx j y hy_lt
    cases hu : XNode.ofIdx j y hy_lt with
    | r a =>
      rw [hu] at h1 hne hidx
      simp only [xLe1, decide_eq_true_eq, ne_eq, XNode.r.injEq, Fin.ext_iff] at h1 hne
      rw [← hidx]; simp only [XNode.toIdx]; split_ifs <;> omega
    | r0 a =>
      rw [hu] at h1 hidx
      simp only [xLe1, decide_eq_true_eq] at h1
      rw [← hidx]; simp only [XNode.toIdx]; split_ifs <;> omega
    | r00Bot =>
      rw [hu] at h1; simp only [xLe1, decide_eq_true_eq] at h1; omega
    | r00Top =>
      rw [hu] at hidx; rw [← hidx]; simp [XNode.toIdx]; omega
  have hB_card : B.card ≤ 2 * i + 6 := by
    calc B.card ≤ (Finset.Ico (2 * (j - i) + 2) (2 * j + 8)).card := Finset.card_le_card hB_sub
      _ = (2 * j + 8) - (2 * (j - i) + 2) := Nat.card_Ico _ _
      _ = 2 * i + 6 := by omega
  -- Define the injective map `f : ℕ → ℕ` sending `A` into `B`.
  let f : ℕ → ℕ := fun x =>
    if hx : x < 2 * i + 8 then (h (XNode.ofIdx i x hx)).toIdx else 0
  have hf_maps : Set.MapsTo f A B := by
    intro x hx
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx_lt, hx_ne0⟩ := hx
    simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hfx : f x = (h (XNode.ofIdx i x hx_lt)).toIdx := by simp [f, hx_lt]
    rw [hfx]
    refine ⟨(h (XNode.ofIdx i x hx_lt)).toIdx_lt, (h (XNode.ofIdx i x hx_lt)).toIdx_lt, ?_⟩
    rw [XNode.ofIdx_toIdx, ← h_r0_eq]
    apply hh_lt1
    refine ⟨?_, ?_⟩
    · cases XNode.ofIdx i x hx_lt <;> simp [xLe1]
    · intro heq
      have := congrArg XNode.toIdx heq
      rw [XNode.toIdx_ofIdx] at this
      simp [XNode.toIdx] at this
      exact hx_ne0 this.symm
  have hf_inj : Set.InjOn f A := by
    intro x hx y hy hxy
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [f, dif_pos hx.1, dif_pos hy.1] at hxy
    have hnode : XNode.ofIdx i x hx.1 = XNode.ofIdx i y hy.1 :=
      hh_inj (XNode.toIdx_injective hxy)
    have := congrArg XNode.toIdx hnode
    rwa [XNode.toIdx_ofIdx, XNode.toIdx_ofIdx] at this
  have hle_card : A.card ≤ B.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
  omega

/-- **Carlson (2016) Theorem 5.1 / Corollary 5.2 (Height-1 Form)**: Valid order-3 patterns
of `<₃`-height at most 1 are NOT WQO under coverings `CodeCoversN 3`. -/
theorem pattern3_height1_not_wqo_covers :
    ∃ c : ℕ → ℕ, (∀ n, pattern 3 (c n) ∧ ∀ x < size (c n), depth3 (c n) x ≤ 1) ∧
      ∀ i j, i < j → ¬ CodeCoversN 3 (c i) (c j) :=
  ⟨cov3BadCode, fun n => ⟨cov3BadCode_pattern n, cov3BadCode_depth3_le_one n⟩,
    fun _ _ hij h => cov3BadCode_not_covers_unordered hij (codeCoversN_imp_unordered h)⟩

/-- **Carlson (2016) Corollary 5.2**: Valid order-3 patterns are NOT WQO under coverings. -/
theorem pattern3_not_wqo_covers :
    ∃ c : ℕ → ℕ, (∀ n, pattern 3 (c n)) ∧ ∀ i j, i < j → ¬ CodeCoversN 3 (c i) (c j) :=
  ⟨cov3BadCode, cov3BadCode_pattern, fun _ _ hij h =>
    cov3BadCode_not_covers_unordered hij (codeCoversN_imp_unordered h)⟩

/-- Refutation of `OriginalProblems.Patterns.ii4` for order-3 height-1 patterns under `CodeCoversN 3`. -/
theorem not_ii4_pattern3_height1_covers :
    ¬ OriginalProblems.Patterns.ii4 3 (fun c => ∀ x < size c, depth3 c x ≤ 1) (CodeCoversN 3) := by
  intro hii4
  obtain ⟨i, j, hij, hcov⟩ := hii4 cov3BadCode
    (fun n => ⟨cov3BadCode_pattern n, cov3BadCode_depth3_le_one n⟩)
  exact cov3BadCode_not_covers_unordered hij (codeCoversN_imp_unordered hcov)

/-- Refutation of `OriginalProblems.Patterns.ii4` for all order-3 patterns under `CodeCoversN 3`. -/
theorem not_ii4_pattern3_covers :
    ¬ OriginalProblems.Patterns.ii4 3 (fun _ => True) (CodeCoversN 3) := by
  intro hii4
  obtain ⟨i, j, hij, hcov⟩ := hii4 cov3BadCode (fun n => ⟨cov3BadCode_pattern n, trivial⟩)
  exact cov3BadCode_not_covers_unordered hij (codeCoversN_imp_unordered hcov)

end Order3NotWQOCovers

/-! ### 6. Concrete `< ε₀` Corroboration via `R1Calculator` (`by decide`) -/

section R1CalculatorChecks

/-- Pure-`R₁` endpoint check for `ω^ω` (endpoint `ω^ω + ω + 1`) and
`ω^(ω+1)` (endpoint `ω^(ω+1) + ω + 2`), corroborating `<₁`-reach below `ε₀`. -/
theorem r1calc_omega_pow_omega_succ_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let n2 : ONote := ONote.oadd .zero 2 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nwp1 : ONote := ONote.oadd n1 1 n1
    let nwp2 : ONote := ONote.oadd n1 1 n2
    let nww : ONote := ONote.oadd nw 1 .zero
    let nwwp1 : ONote := ONote.oadd nwp1 1 .zero
    let end1 : ONote := ONote.oadd nw 1 nwp1
    let end2 : ONote := ONote.oadd nwp1 1 nwp2
    R1Calculator.endpoint nww = end1 ∧
      R1Calculator.endpoint nwwp1 = end2 ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨end1, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nwwp1, by decide⟩ ⟨end2, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnPatternWQODichotomy

#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern2_wqo
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.ii4_pattern2_covers
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern2_wqo_value
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern2_wqo_valueIndex
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.embBadCode_pattern
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.embBadCode_not_emb_unordered
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern2_not_wqo_emb
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.not_ii4_pattern2_emb
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.cov3BadCode_pattern
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.cov3BadCode_depth3_le_one
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.cov3BadCode_not_covers_unordered
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern3_height1_not_wqo_covers
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.pattern3_not_wqo_covers
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.not_ii4_pattern3_height1_covers
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.not_ii4_pattern3_covers
#print axioms LogicUnity.CrossRepo.RnPatternWQODichotomy.r1calc_omega_pow_omega_succ_check
