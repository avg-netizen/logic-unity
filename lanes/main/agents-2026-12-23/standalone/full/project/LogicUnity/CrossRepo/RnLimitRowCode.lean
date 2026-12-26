-- Origin: logic-unity, module LogicUnity.CrossRepo.RnLimitRowCode; 200 of 500 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnLimitRowMinima
import Proofs.N61.FiniteCodeExtensions

/-! # RnLimitRowCode

35 of the 64 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnLimitRowCode:
`first`, `second`, `siblingCode`, `siblingCode_pattern`, `diagram`, `pivot`, `unitSource`, `top`,
`diagram_isLeast`, `minimum_top_eq`, `value`, `value_eq_pivot_add`, `value_strictMono`,
`value_add_nat_lt_later_source`.
-/

namespace LogicUnity.CrossRepo.RnLimitRowCode

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

open LogicUnity.CrossRepo.RnExtentGap

open LogicUnity.CrossRepo.RnUnitWrapping

open LogicUnity.CrossRepo.RnWrappingMinima

open LogicUnity.CrossRepo.RnTopTargetMinima

open LogicUnity.CrossRepo.RnCodedMinima

open LogicUnity.CrossRepo.RnLimitRowMinima

open Proofs.N61

/-! ## Original finite codes -/

def first (i j : ℕ) : Prop := i ≤ j ∧ (i = j ∨ i ≤ 1)

def second (i j : ℕ) : Prop := i = j ∨ i = 1 ∧ j = 2

instance (i j : ℕ) : Decidable (first i j) :=
  inferInstanceAs (Decidable (i ≤ j ∧ (i = j ∨ i ≤ 1)))

instance (i j : ℕ) : Decidable (second i j) :=
  inferInstanceAs (Decidable (i = j ∨ i = 1 ∧ j = 2))

def siblingCode (k : ℕ) : ℕ :=
  encodeMatrix 2 (3+k) (fun r i j =>
    if r = 1 then decide (first i j) else decide (second i j))

theorem siblingCode_size (k : ℕ) : size (siblingCode k) = 3+k :=
  size_encodeMatrix _ _ _

theorem siblingCode_first {k i j : ℕ} (hi : i < 3+k) (hj : j < 3+k) :
    rel (siblingCode k) 1 i j ↔ first i j := by
  rw [siblingCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem siblingCode_second {k i j : ℕ} (hi : i < 3+k) (hj : j < 3+k) :
    rel (siblingCode k) 2 i j ↔ second i j := by
  rw [siblingCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem siblingCode_pattern (k : ℕ) : pattern 2 (siblingCode k) := by
  refine ⟨by rw [siblingCode_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [siblingCode_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  have hz0 (a b : ℕ) : rel (siblingCode k) 0 a b ↔ a ≤ b := by simp [rel]
  rcases hr' with rfl | rfl
  · simp only [zero_add, siblingCode_first hx hx, siblingCode_first hx hy,
      siblingCode_first hy hz, siblingCode_first hx hz, hz0]
    unfold first
    omega
  · simp only [show 1+1=2 from rfl, siblingCode_second hx hx,
      siblingCode_second hx hy, siblingCode_second hy hz, siblingCode_second hx hz,
      siblingCode_first hx hy, siblingCode_first hy hz]
    unfold first second
    omega

def diagram (k : ℕ) : Pat2 where
  n := 3+k
  rel r i j := if r = 1 then first i.val j.val else second i.val j.val

def pivot (k : ℕ) : Fin (diagram k).n := ⟨2,by change 2 < 3+k; omega⟩

def unitSource (k : ℕ) : Fin (diagram k).n := ⟨1,by change 1 < 3+k; omega⟩

def top (k : ℕ) : Fin (diagram k).n := ⟨2+k,by change 2+k < 3+k; omega⟩

theorem top_greatest (k : ℕ) (i : Fin (diagram k).n) : i ≤ top k := by
  have hi := i.isLt
  change i.val < 3+k at hi
  change i.val ≤ 2+k
  omega

def toCodeIndex (k : ℕ) (i : Fin (diagram k).n) : Fin (size (siblingCode k)) :=
  ⟨i.val,by rw [siblingCode_size]; exact i.isLt⟩

def fromCodeIndex (k : ℕ) (i : Fin (size (siblingCode k))) : Fin (diagram k).n :=
  ⟨i.val,by change i.val < 3+k; rw [← siblingCode_size]; exact i.isLt⟩

theorem cov_of_covers {rows : Rows} {k : ℕ}
    {f : Fin (size (siblingCode k)) → Ord} (hf : covers rows 2 (siblingCode k) f) :
    Cov rows (diagram k) (f ∘ toCodeIndex k) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  rcases hr with rfl | rfl
  · exact hf.2 1 (by decide) _ _ ((siblingCode_first i.isLt j.isLt).2 hij)
  · exact hf.2 2 le_rfl _ _ ((siblingCode_second i.isLt j.isLt).2 hij)

theorem covers_of_cov {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) {k : ℕ}
    {f : Fin (diagram k).n → Ord} (hf : Cov rows (diagram k) f) :
    covers rows 2 (siblingCode k) (f ∘ fromCodeIndex k) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  have hi : i.val < 3+k := (fromCodeIndex k i).isLt
  have hj : j.val < 3+k := (fromCodeIndex k j).isLt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hle : fromCodeIndex k i ≤ fromCodeIndex k j := by
      simpa [rel,fromCodeIndex] using hij
    exact (hzero _ _).2 (hf.1.monotone hle)
  · exact hf.2 1 (Or.inl rfl) _ _ ((siblingCode_first hi hj).1 hij)
  · exact hf.2 2 (Or.inr rfl) _ _ ((siblingCode_second hi hj).1 hij)

theorem diagram_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ∃ f, Cov rows (diagram k) f := by
  obtain ⟨f,hf⟩ := code_coverable_of_pattern hR (siblingCode_pattern k)
  exact ⟨f ∘ toCodeIndex k,cov_of_covers hf⟩

theorem diagram_crossingTail (k : ℕ) : CrossingTailTop (diagram k) (pivot k) := by
  constructor
  · intro i j hlt hij
    change second i.val j.val at hij
    rcases hij with heq | ⟨_,hj⟩
    · exact False.elim ((ne_of_lt hlt) (Fin.ext heq))
    · exact Fin.ext hj
  · intro i j hlt hdj hij
    change first i.val j.val at hij
    rcases hij.2 with heq | hi
    · exact False.elim ((ne_of_lt hlt) (Fin.ext heq))
    · change i.val ≤ 2
      omega

theorem diagram_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    IsLeast {f | Cov rows (diagram k) f} (minimumMap rows (diagram k)) :=
  isLeast_of_crossingTailTop hR (by decide) (by decide)
    (diagram_coverable hR k) (diagram_crossingTail k)

theorem minimum_tail_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) (i : Fin (diagram k).n) (hi : pivot k ≤ i) :
    minimumMap rows (diagram k) i =
      minimumMap rows (diagram k) (pivot k) + ((i.val-2 : ℕ) : Ord) :=
  minimumMap_tail_eq hR (by decide) (by decide)
    (diagram_coverable hR k) (diagram_crossingTail k) i hi

theorem minimum_top_eq {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    minimumMap rows (diagram k) (top k) =
      minimumMap rows (diagram k) (pivot k) + (k : Ord) := by
  simpa [top] using minimum_tail_eq hR k (top k) (by
    change 2 ≤ 2+k
    omega)

/-- The original unmarked maximum value of the encoded pattern. -/
noncomputable def value (k : ℕ) : Ord := canonicalValue 2 (siblingCode k)

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    valueIs rows 2 (siblingCode k) (value k) := by
  rw [value, ← codeValue_eq_canonical hR (siblingCode_pattern k)]
  exact codeValue_valueIs hR (siblingCode_pattern k)

theorem value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ∃ f, Cov rows (diagram k) f ∧ f (top k) = value k := by
  obtain ⟨g,hg,hmax⟩ := (value_spec hR k).1
  let f := g ∘ toCodeIndex k
  have hf : Cov rows (diagram k) f := cov_of_covers hg
  refine ⟨f,hf,le_antisymm (hmax.2 ⟨_,rfl⟩) ?_⟩
  obtain ⟨i,hi⟩ := hmax.1
  have hle := hf.1.monotone (top_greatest k (fromCodeIndex k i))
  change g i ≤ f (top k) at hle
  exact hi ▸ hle

theorem value_le {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    {f : Fin (diagram k).n → Ord} (hf : Cov rows (diagram k) f) :
    value k ≤ f (top k) := by
  apply (value_spec hR k).2
  refine ⟨f ∘ fromCodeIndex k,covers_of_cov hR.1 hf,?_,?_⟩
  · exact ⟨toCodeIndex k (top k),rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact hf.1.monotone (top_greatest k _)

theorem value_eq_minimum_top {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    value k = minimumMap rows (diagram k) (top k) := by
  apply le_antisymm (value_le hR (diagram_isLeast hR k).1)
  obtain ⟨f,hf,hft⟩ := value_attained hR k
  exact (minimumMap_le hf (top k)).trans_eq hft

theorem value_eq_pivot_add {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    value k = minimumMap rows (diagram k) (pivot k) + (k : Ord) := by
  rw [value_eq_minimum_top hR k,minimum_top_eq hR k]

def prefixIndex {k l : ℕ} (hkl : k ≤ l) (i : Fin (diagram k).n) :
    Fin (diagram l).n :=
  ⟨i.val,by
    have hi := i.isLt
    change i.val < 3+k at hi
    change i.val < 3+l
    omega⟩

theorem cov_prefix {rows : Rows} {k l : ℕ} (hkl : k ≤ l)
    {f : Fin (diagram l).n → Ord} (hf : Cov rows (diagram l) f) :
    Cov rows (diagram k) (f ∘ prefixIndex hkl) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  exact hf.2 r hr _ _ hij

/-- Adding a limit-row sibling strictly raises the original value. -/
theorem value_strictMono {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    StrictMono value := by
  intro k l hkl
  obtain ⟨f,hf,hft⟩ := value_attained hR l
  have hk := value_le hR (cov_prefix hkl.le hf)
  have ht : prefixIndex hkl.le (top k) < top l := by
    change 2+k < 2+l
    omega
  exact hk.trans_lt ((hf.1 ht).trans_eq hft)

theorem cov_unit_pair {rows : Rows} {k : ℕ} {f : Fin (diagram k).n → Ord}
    (hf : Cov rows (diagram k) f) :
    f (unitSource k) < f (pivot k) ∧ rows 2 (f (unitSource k)) (f (pivot k)) :=
  ⟨hf.1 (by change 1 < 2; decide),
    hf.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl,rfl⟩)⟩

theorem cov_source_top {rows : Rows} {k : ℕ} {f : Fin (diagram k).n → Ord}
    (hf : Cov rows (diagram k) f) :
    rows 1 (f (unitSource k)) (f (top k)) := by
  apply hf.2 1 (Or.inl rfl)
  change first 1 (2+k)
  exact ⟨by omega,Or.inr le_rfl⟩

/-- Every later limit-row unit source lies beyond every finite free tail
of every earlier family value. Row-one transitivity and the intrinsic
minimum-coordinate cap force this separation. -/
theorem value_add_nat_lt_later_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k l : ℕ} (hkl : k < l) (n : ℕ) :
    value k + (n : Ord) < minimumMap rows (diagram l) (unitSource l) := by
  have hk := (diagram_isLeast hR k).1
  have hl := (diagram_isLeast hR l).1
  have hle : minimumMap rows (diagram k) (unitSource k) ≤
      minimumMap rows (diagram l) (unitSource l) :=
    minimumMap_le (cov_prefix hkl.le hl) (unitSource k)
  have hsep : value k < minimumMap rows (diagram l) (unitSource l) := by
    by_contra hnot
    have hupper : minimumMap rows (diagram l) (unitSource l) ≤
        minimumMap rows (diagram k) (top k) := by
      rw [← value_eq_minimum_top hR k]
      exact le_of_not_gt hnot
    have hreach := rowOne_transitive hR (by decide)
      (rowOne_between hR (by decide) hle hupper (cov_source_top hk))
      (cov_source_top hl)
    have hcap := minimumMap_first_cap hR (by decide) (by decide)
      (diagram_coverable hR k) (top k) (top_greatest k) (unitSource k) hreach
    have hval := value_strictMono hR hkl
    rw [value_eq_minimum_top hR k,value_eq_minimum_top hR l] at hval
    exact hval.not_ge hcap
  have hp := cov_unit_pair hl
  exact (strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
    hp.1 hp.2).add_natCast_lt hsep n

end LogicUnity.CrossRepo.RnLimitRowCode
