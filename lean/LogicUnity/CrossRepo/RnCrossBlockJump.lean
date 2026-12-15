import LogicUnity.CrossRepo.RnCrossBlockComparison
import LogicUnity.CrossRepo.RnCompositionalMinima

/-!
# A crossing first row jumps beyond the whole serial-unit family

A first-row source that reaches beyond an entire unit block reflects copies
of that block above every smaller anchor and below the source. Finite serial
stacks therefore fit below the source, together with every finite free tail.
In a chain with at least two units, the first unit lies strictly below the
active top; its first coordinate reaches that top. Consequently every old
serial-unit value lies below that first coordinate in every positive cover.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockJump

open OriginalProblems.Patterns Ordinal Order
open Proofs.N61
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnCompositionalMinima
open LogicUnity.CrossRepo.RnCrossBlockCode
open LogicUnity.CrossRepo.RnCrossBlockComparison

/-- The first unit index. -/
def rootIndex (k n : ℕ) (hk : 0 < k) : Fin (3 * k + n) := ⟨0, by omega⟩

/-- The active prefix top, before the free tail. -/
def roofIndex (k n : ℕ) (hk : 0 < k) : Fin (3 * k + n) :=
  ⟨3 * k - 1, by omega⟩

def unitIndex {k n : ℕ} (hk : 0 < k) (i : Fin 3) : Fin (3 * k + n) :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- The first three coordinates form an actual saturated unit block. -/
theorem unit_prefix_cov {rows : Rows} {k n : ℕ} (hk : 0 < k)
    {f : Fin (3 * k + n) → Ord} (hf : Realizes rows k n f) :
    Cov rows unitBlock (f ∘ unitIndex hk) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  have hi : i.val < 3 := i.isLt
  have hj : j.val < 3 := j.isLt
  rcases hr with rfl | rfl
  · change i.val ≤ j.val at hij
    apply hf.2.1
    change first k i.val j.val
    exact ⟨hij, Or.inr (by omega)⟩
  · change i = j ∨ i.val = 1 ∧ j.val = 2 at hij
    apply hf.2.2
    change RnCompositionalCode.second k i.val j.val
    simp only [Fin.ext_iff] at hij
    unfold RnCompositionalCode.second
    omega

/-- Reflection supplies units cofinally below the crossing source. The whole
witness block is required to lie strictly below the crossing target. -/
theorem unit_cofinal_of_crossing {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : rows 1 a b)
    {g : Fin unitBlock.n → Ord} (hg : Cov rows unitBlock g)
    (hga : ∀ i, a ≤ g i) (hgb : ∀ i, g i < b) :
    ∀ c < a, ∃ f, CovAbove rows unitBlock c f ∧ ∀ i, f i < a := by
  intro c hca
  exact coverAbove_reflect_below hR (by decide) (by decide) Nat.one_pos
    (by decide) hab hca ⟨hg, fun i => hca.trans_le (hga i)⟩ hgb

/-- A cofinal unit supplier realizes every nonempty finite serial stack. -/
theorem unitStack_below_of_cofinal {rows : Rows} {a : Ord} (ha : 0 < a)
    (hs : ∀ c < a, ∃ f, CovAbove rows unitBlock c f ∧ ∀ i, f i < a)
    (m : ℕ) :
    ∃ f, Cov rows (unitStack m) f ∧ ∀ i, f i < a := by
  induction m with
  | zero =>
    obtain ⟨f, hf, hfa⟩ := hs 0 ha
    exact ⟨f, hf.1, hfa⟩
  | succ m ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    obtain ⟨d, hd⟩ := (unitStack_serial m).greatest
    obtain ⟨g, hg, hga⟩ := hs (f d) (hfa d)
    refine ⟨joinMap f g, cov_joinMap hf hg.1
      (fun i j => (hf.1.monotone (hd i)).trans_lt (hg.2 j)), ?_⟩
    intro i
    by_cases hi : i.val < (unitStack m).n
    · simp only [joinMap, dif_pos hi]
      exact hfa _
    · simp only [joinMap, dif_neg hi]
      exact hga _

/-- Every old serial value, with arbitrary unit count and tail, lies below a
limit carrying cofinally many units. -/
theorem old_value_lt_of_cofinal {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a : Ord} (ha : IsSuccLimit a)
    (hs : ∀ c < a, ∃ f, CovAbove rows unitBlock c f ∧ ∀ i, f i < a)
    (l m : ℕ) (hl : 0 < l) : RnCompositionalCode.value l m < a := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  obtain ⟨f, hf, hfa⟩ := unitStack_below_of_cofinal ha.bot_lt hs q
  have hflat := (unitStack_flat q).cov_iff rows f
  have hg : RnCompositionalComparison.Realizes rows (q + 1) 0
      (f ∘ (unitStack_flat q).fromFlat) := hflat.1 hf
  exact (RnCompositionalComparison.value_le_tail hR (by omega) hg m).trans_lt
    (ha.add_natCast_lt (hfa _) m)

/-- The genuine cross-block requirement bounds every previous serial value
strictly below the root of every interacting cover. -/
theorem old_value_lt_root {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hk : 2 ≤ k) {f : Fin (3 * k + n) → Ord}
    (hf : Realizes rows k n f) (l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m < f (rootIndex k n (by omega)) := by
  have hpos : 0 < k := by omega
  let r := rootIndex k n hpos
  let t := roofIndex k n hpos
  have hrt : r < t := by
    change 0 < 3 * k - 1
    omega
  have hreach : rows 1 (f r) (f t) := by
    apply hf.2.1
    change first k 0 (3 * k - 1)
    exact ⟨Nat.zero_le _, Or.inr (by omega)⟩
  have hlim := strict_row_source_isLimit hR Nat.one_pos (by decide : 1 ≤ 2)
    (hf.1 hrt) hreach
  have hunit := unit_prefix_cov hpos hf
  have hbase : ∀ i : Fin unitBlock.n, f r ≤ (f ∘ unitIndex hpos) i := by
    intro i
    apply hf.1.monotone
    exact Nat.zero_le i.val
  have hinside : ∀ i : Fin unitBlock.n, (f ∘ unitIndex hpos) i < f t := by
    intro i
    apply hf.1
    change i.val < 3 * k - 1
    have hi : i.val < 3 := i.isLt
    omega
  exact old_value_lt_of_cofinal hR hlim
    (unit_cofinal_of_crossing hR hreach hunit hbase hinside) l m hl

/-- Every interacting value with at least two units is strictly above the
complete old serial-unit value image, not merely above its matching code. -/
theorem old_value_lt_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 2 ≤ k) (n l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m < value k n := by
  obtain ⟨f, hf, hfv⟩ := value_attained hR (show 0 < 3 * k + n by omega)
  exact (old_value_lt_root hR hk hf l m hl).trans_le
    ((hf.1.monotone (top_greatest k n (by omega) _)).trans_eq hfv)

end LogicUnity.CrossRepo.RnCrossBlockJump
