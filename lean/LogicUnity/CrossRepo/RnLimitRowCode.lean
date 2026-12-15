import LogicUnity.CrossRepo.RnLimitRowMinima
import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.TrackA.UnitForest
import Proofs.N61.FiniteCodeExtensions

/-!
# Source placement of finite limit-row siblings

The source family retains pEp's two ordinary wrappers and replaces its
one-leaf unit limit row by k+1 leaves. The target has k extra leaves after
a unit pair, all attached by row one to the unit source. These are valid
original pattern-2 codes. Their coordinate minima form an actual cover;
the last coordinate is the pivot minimum plus k. Prefix restriction makes
their original unmarked values strictly increasing, giving exact rank
comparison on this UnitForest family without a numerical calibration.

The source E-law is recorded literally: at the next row size, E repeats
the preceding unit 2^m times. No target identity for that iteration is
assumed or claimed.
-/

namespace LogicUnity.CrossRepo.RnLimitRowCode

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnLimitRowMinima
open Proofs.N61

/-! ## Actual UnitForest constructors -/

def leaves (n : ℕ) : U := U.rep n .nil .nil

def source (k : ℕ) : U :=
  .child .nil (.child .nil (.unit .nil (leaves (k+1))))

theorem leaves_value (n : ℕ) : U.t (leaves n) = (n : Ord) := by
  simp [leaves, U.t_rep, U.t]

theorem source_value (k : ℕ) :
    U.t (source k) = (ω : Ord) ^ ((ω : Ord) ^ J ((k+1 : ℕ) : Ord) 0) := by
  simp [source, U.t, leaves_value]

theorem source_rank (k : ℕ) :
    HasRankU (source k) ((ω : Ord) ^ ((ω : Ord) ^ J ((k+1 : ℕ) : Ord) 0)) := by
  rw [← source_value]
  exact theorem_J _

theorem source_zero : source 0 = pEp := rfl

theorem source_rank_strictMono : StrictMono (fun k => U.t (source k)) := by
  intro k l h
  change U.t (source k) < U.t (source l)
  rw [source_value, source_value]
  apply (Ordinal.isNormal_opow one_lt_omega0).strictMono
  apply (Ordinal.isNormal_opow one_lt_omega0).strictMono
  exact J_strict 0 (by exact_mod_cast Nat.succ_lt_succ h)

theorem leaves_noEmptyUnit (n : ℕ) : NoEmptyUnit (leaves n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,trivial⟩

theorem source_noEmptyUnit (k : ℕ) : NoEmptyUnit (source k) := by
  have hne : leaves (k+1) ≠ .nil := by simp [leaves, U.rep]
  exact ⟨trivial, trivial, hne, trivial, leaves_noEmptyUnit (k+1)⟩

/-- The actual next limit row expands by repeated lower-row units. -/
theorem source_E_succ (m k : ℕ) :
    U.E m (source (k+1)) =
      .child .nil (.child .nil (U.repUnit (2^m) .nil (leaves (k+1)))) := by
  rfl

theorem source_E_succ_value (m k : ℕ) :
    U.t (U.E m (source (k+1))) =
      (ω : Ord) ^ ((ω : Ord) ^ ((J ((k+1 : ℕ) : Ord))^[2^m] 0)) := by
  rw [source_E_succ]
  simp only [U.t, zero_add, U.t_repUnit, leaves_value]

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

/-! ## Joint minima and constructor law -/

theorem diagram_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    IsLeast {f | Cov rows (diagram k) f} (minimumMap rows (diagram k)) :=
  isLeast_of_crossingTailTop hR (by decide) (by decide)
    (diagram_coverable hR k) (diagram_crossingTail k)

theorem original_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    IsLeast {f | covers rows 2 (siblingCode k) f}
      (minimumMap rows (diagram k) ∘ fromCodeIndex k) := by
  refine ⟨covers_of_cov hR.1 (diagram_isLeast hR k).1, ?_⟩
  intro f hf i
  exact minimumMap_le (cov_of_covers hf) (fromCodeIndex k i)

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

/-- Complete comparison for this actual UnitForest source family and its codes. -/
theorem rank_lt_iff_value_lt {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) < U.t (source l) ↔ value k < value l := by
  rw [source_rank_strictMono.lt_iff_lt,(value_strictMono hR).lt_iff_lt]

theorem rank_le_iff_value_le {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) ≤ U.t (source l) ↔ value k ≤ value l := by
  rw [source_rank_strictMono.le_iff_le,(value_strictMono hR).le_iff_le]

theorem rank_eq_iff_value_eq {rows : Rows} (hR : presents (· ≤ 2) false rows) (k l : ℕ) :
    U.t (source k) = U.t (source l) ↔ value k = value l := by
  rw [source_rank_strictMono.injective.eq_iff,(value_strictMono hR).injective.eq_iff]


/-! ## Compatibility with the established first unit and source growth -/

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

theorem zero_cov_iff_wrapped
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {f : Fin (diagram 0).n → Ord} :
    Cov rows (diagram 0) f ↔ Cov rows (pairWithRoots 1) f := by
  constructor
  · intro hf
    refine ⟨hf.1,?_⟩
    intro r hr i j hij
    rcases hij with ⟨rfl,hi,hj⟩ | ⟨rfl,hi,hj⟩
    · apply hf.2 1 (Or.inl rfl)
      change first i.val j.val
      unfold first
      omega
    · exact hf.2 2 (Or.inr rfl) i j (Or.inr ⟨hi,hj⟩)
  · intro hf
    refine ⟨hf.1,?_⟩
    intro r hr i j hij
    rcases hr with rfl | rfl
    · exact (pairWithRoots_first_exact hR h1 h2 hf i j).2 hij.1
    · change second i.val j.val at hij
      rcases hij with heq | ⟨hi,hj⟩
      · have heq' : i = j := Fin.ext heq
        subst j
        exact second_refl_of_presents hR h2 _
      · exact hf.2 2 (Or.inr rfl) i j (Or.inr ⟨rfl,hi,hj⟩)

/-- The family begins at the established symbolic first pair target. -/
theorem value_zero_eq_firstTarget {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    value 0 = firstTarget rows := by
  obtain ⟨g,hg,hgt⟩ := value_attained hR 0
  have hp := cov_unit_pair hg
  have hne : HasStrictSecond rows := ⟨_,_,hp⟩
  have hfirst := firstPair_minima hR (by decide) (by decide) hne
  apply le_antisymm
  · obtain ⟨f,hf,_,hft⟩ := wrapped_cover_at_firstPair hR (by decide) (by decide) hfirst 1
    exact (value_le hR ((zero_cov_iff_wrapped hR (by decide) (by decide)).2 hf)).trans_eq hft
  · have hle := firstTarget_le hp.1 hp.2
    exact hle.trans_eq hgt

/-- Increasing the number of limit-row children necessarily moves the unit's
source coordinate; fixing the old pair and only appending points cannot work. -/
theorem minimum_source_strictMono {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    StrictMono (fun k => minimumMap rows (diagram k) (unitSource k)) := by
  intro k l hkl
  have hl := (diagram_isLeast hR l).1
  have hprefix := cov_prefix hkl.le hl
  have hle : minimumMap rows (diagram k) (unitSource k) ≤
      minimumMap rows (diagram l) (unitSource l) :=
    minimumMap_le hprefix (unitSource k)
  apply lt_of_le_of_ne hle
  intro heq
  have hreach := cov_source_top hl
  rw [← heq] at hreach
  have hcap := minimumMap_first_cap hR (by decide) (by decide)
    (diagram_coverable hR k) (top k) (top_greatest k) (unitSource k) hreach
  have hval := value_strictMono hR hkl
  rw [value_eq_minimum_top hR k,value_eq_minimum_top hR l] at hval
  exact hval.not_ge hcap

/-- Every positive number of limit-row siblings forces the new source beyond
every finite free tail of the first target. -/
theorem firstTarget_add_nat_lt_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    firstTarget rows + (n : Ord) <
      minimumMap rows (diagram k) (unitSource k) := by
  have hm := (diagram_isLeast hR k).1
  have hp := cov_unit_pair hm
  have hbt : minimumMap rows (diagram k) (pivot k) <
      minimumMap rows (diagram k) (top k) := by
    apply hm.1
    change 2 < 2+k
    omega
  have hc : firstTarget rows < minimumMap rows (diagram k) (unitSource k) :=
    root_above_pair hR (by decide) (by decide)
      (fun _ _ hpq h => firstTarget_le hpq h) (cov_source_top hm) hp.1 hbt hp.2
  have hlim := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hp.1 hp.2
  exact hlim.add_natCast_lt hc n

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

/-! ## The literal expansion frontier -/

theorem source_isLimit (k : ℕ) : U.Lim (source k) := by
  simp [source,U.Lim,leaves,U.rep,U.steps]

theorem source_E_facts (k : ℕ) :
    (∀ m, U.t (U.E m (source k)) < U.t (source k)) ∧
      (⨆ m : ℕ, U.t (U.E (m+1) (source k))) = U.t (source k) :=
  U.E_facts (source k) (source_isLimit k)

/-- The first doubling expansion lies strictly between adjacent family ranks.
Its absence cannot be repaired merely by replacing syntax with an equal-rank
member of the sibling family. -/
theorem source_E_rank_between (k : ℕ) :
    U.t (source k) < U.t (U.E 1 (source (k+1))) ∧
      U.t (U.E 1 (source (k+1))) < U.t (source (k+1)) := by
  refine ⟨?_,(source_E_facts (k+1)).1 1⟩
  rw [source_value,source_E_succ_value]
  apply (Ordinal.isNormal_opow one_lt_omega0).strictMono
  apply (Ordinal.isNormal_opow one_lt_omega0).strictMono
  change J ((k+1 : ℕ) : Ord) 0 <
    J ((k+1 : ℕ) : Ord) (J ((k+1 : ℕ) : Ord) 0)
  exact lt_J _ _

theorem source_E_rank_not_in_family (k l : ℕ) :
    U.t (U.E 1 (source (k+1))) ≠ U.t (source l) := by
  intro heq
  have hb := source_E_rank_between k
  by_cases hl : l ≤ k
  · exact hb.1.not_ge (heq.trans_le (source_rank_strictMono.monotone hl))
  · have hkl : k+1 ≤ l := by omega
    exact hb.2.not_ge ((source_rank_strictMono.monotone hkl).trans_eq heq.symm)

/-- Count actual unit constructors, including those in limit rows. -/
def unitCount : U → ℕ
  | .nil => 0
  | .child i c => unitCount i + unitCount c
  | .unit i l => unitCount i + unitCount l + 1

theorem leaves_unitCount (n : ℕ) : unitCount (leaves n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [leaves,U.rep,unitCount,Nat.add_zero] using ih

theorem source_unitCount (k : ℕ) : unitCount (source k) = 1 := by
  simp [source,unitCount,leaves_unitCount]

theorem repUnit_unitCount (n : ℕ) (i l : U) :
    unitCount (U.repUnit n i l) = unitCount i + n * (unitCount l + 1) := by
  induction n with
  | zero => simp [U.repUnit]
  | succ n ih =>
    simp only [U.repUnit,unitCount,ih,Nat.succ_mul]
    omega

theorem source_E_unitCount (m k : ℕ) :
    unitCount (U.E m (source (k+1))) = 2^m := by
  rw [source_E_succ]
  simp [unitCount,repUnit_unitCount,leaves_unitCount]

/-- Even the first doubling step exits the one-unit sibling family.
A full E-compatible encoder must represent these interacting repeated units. -/
theorem source_E_not_in_family (k l : ℕ) :
    U.E 1 (source (k+1)) ≠ source l := by
  intro heq
  have hcount := congrArg unitCount heq
  rw [source_E_unitCount,source_unitCount] at hcount
  norm_num at hcount

end LogicUnity.CrossRepo.RnLimitRowCode

#print axioms LogicUnity.CrossRepo.RnLimitRowCode.siblingCode_pattern
#print axioms LogicUnity.CrossRepo.RnLimitRowCode.original_isLeast
#print axioms LogicUnity.CrossRepo.RnLimitRowCode.value_eq_pivot_add
#print axioms LogicUnity.CrossRepo.RnLimitRowCode.rank_lt_iff_value_lt
#print axioms LogicUnity.CrossRepo.RnLimitRowCode.source_E_succ_value
