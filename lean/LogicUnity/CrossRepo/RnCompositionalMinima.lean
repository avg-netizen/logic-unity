import LogicUnity.CrossRepo.RnSerialMinima
import LogicUnity.CrossRepo.RnCompositionalComparison

/-!
# Joint minima for original serial-unit codes

The flat bit-matrix encoder is the original-code presentation of an actual
serial sum of saturated three-point common-top blocks and singleton free-tail
blocks. The carrier casts retain each numerical index. Positive covers are
preserved in both directions, so the general serial minimum theorem supplies
one simultaneous minimum vector for every nonempty serial-unit code.
-/

namespace LogicUnity.CrossRepo.RnCompositionalMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnCompositionalCode
open LogicUnity.CrossRepo.RnCompositionalComparison

/-- A saturated three-point unit with one proper row-two edge. -/
def unitBlock : Pat2 where
  n := 3
  rel r i j := if r = 1 then i ≤ j else i = j ∨ i.val = 1 ∧ j.val = 2

/-- A free singleton retains only diagonal requirements. -/
def singletonBlock : Pat2 where
  n := 1
  rel _ i j := i = j

/-- Nonempty serial unit stacks: index m represents m+1 units. -/
def unitStack : ℕ → Pat2
  | 0 => unitBlock
  | m + 1 => sumPat (unitStack m) unitBlock

/-- Append singleton free points by the same serial constructor. -/
def tailStack (P : Pat2) : ℕ → Pat2
  | 0 => P
  | n + 1 => sumPat (tailStack P n) singletonBlock

def diagram (m n : ℕ) : Pat2 := tailStack (unitStack m) n

theorem unitBlock_serial : Serial unitBlock := by
  refine .block (Fin.last 2) (Fin.le_last) ?_
  intro i j hij hrel
  change i = j ∨ i.val = 1 ∧ j.val = 2 at hrel
  rcases hrel with rfl | ⟨_, hj⟩
  · exact False.elim (lt_irrefl _ hij)
  · exact Fin.ext hj

theorem singletonBlock_serial : Serial singletonBlock := by
  refine .block (Fin.last 0) (Fin.le_last) ?_
  intro i j hij hrel
  change i = j at hrel
  exact False.elim (hij.ne hrel)

theorem unitStack_serial (m : ℕ) : Serial (unitStack m) := by
  induction m with
  | zero => exact unitBlock_serial
  | succ m ih => exact .sum ih unitBlock_serial

theorem tailStack_serial {P : Pat2} (hP : Serial P) (n : ℕ) : Serial (tailStack P n) := by
  induction n with
  | zero => exact hP
  | succ n ih => exact .sum ih singletonBlock_serial

theorem diagram_serial (m n : ℕ) : Serial (diagram m n) :=
  tailStack_serial (unitStack_serial m) n

/-- Carrier size and the two positive relation formulas of a flat serial code. -/
structure FlatShape (P : Pat2) (k n : ℕ) : Prop where
  size : P.n = 3 * k + n
  one : ∀ i j, P.rel 1 i j ↔ first k i.val j.val
  two : ∀ i j, P.rel 2 i j ↔ second k i.val j.val

theorem unitBlock_flat : FlatShape unitBlock 1 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    change (i.val ≤ j.val) ↔ first 1 i.val j.val
    unfold first
    omega
  · intro i j
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    change (i = j ∨ i.val = 1 ∧ j.val = 2) ↔ second 1 i.val j.val
    simp only [Fin.ext_iff]
    unfold second
    omega

/-- Appending one saturated unit produces precisely the next flat block. -/
theorem FlatShape.sum_unit {P : Pat2} {k : ℕ} (hP : FlatShape P k 0) :
    FlatShape (sumPat P unitBlock) (k + 1) 0 := by
  have hsize : P.n = 3 * k := by simpa using hP.size
  refine ⟨by change P.n + 3 = _; omega, ?_, ?_⟩
  · intro i j
    constructor
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
      · have h := (hP.one a b).1 hab
        change first (k + 1) a.val b.val
        unfold first at *
        omega
      · have ha : a.val < 3 := a.isLt
        have hb : b.val < 3 := b.isLt
        change a.val ≤ b.val at hab
        change first (k + 1) (P.n + a.val) (P.n + b.val)
        unfold first
        omega
    · intro hij
      have hiB : i.val < P.n + 3 := i.isLt
      have hjB : j.val < P.n + 3 := j.isLt
      by_cases hj : j.val < P.n
      · have hi : i.val < P.n := by have h := hij.1; omega
        refine Or.inl ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, Fin.ext rfl, Fin.ext rfl, ?_⟩
        apply (hP.one _ _).2
        change first k i.val j.val
        unfold first at *
        omega
      · have hi : P.n ≤ i.val := by unfold first at hij; omega
        let a : Fin 3 := ⟨i.val - P.n, by omega⟩
        let b : Fin 3 := ⟨j.val - P.n, by omega⟩
        refine Or.inr ⟨a, b, ?_, ?_, ?_⟩
        · apply Fin.ext
          change i.val = P.n + (i.val - P.n)
          omega
        · apply Fin.ext
          change j.val = P.n + (j.val - P.n)
          omega
        · change a.val ≤ b.val
          dsimp [a, b]
          have h := hij.1
          omega
  · intro i j
    constructor
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
      · have h := (hP.two a b).1 hab
        change second (k + 1) a.val b.val
        unfold second at *
        omega
      · have ha : a.val < 3 := a.isLt
        have hb : b.val < 3 := b.isLt
        change a = b ∨ a.val = 1 ∧ b.val = 2 at hab
        simp only [Fin.ext_iff] at hab
        change second (k + 1) (P.n + a.val) (P.n + b.val)
        unfold second
        omega
    · intro hij
      have hiB : i.val < P.n + 3 := i.isLt
      have hjB : j.val < P.n + 3 := j.isLt
      by_cases hj : j.val < P.n
      · have hi : i.val < P.n := by unfold second at hij; omega
        refine Or.inl ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, Fin.ext rfl, Fin.ext rfl, ?_⟩
        apply (hP.two _ _).2
        change second k i.val j.val
        unfold second at *
        omega
      · have hi : P.n ≤ i.val := by unfold second at hij; omega
        let a : Fin 3 := ⟨i.val - P.n, by omega⟩
        let b : Fin 3 := ⟨j.val - P.n, by omega⟩
        refine Or.inr ⟨a, b, ?_, ?_, ?_⟩
        · apply Fin.ext
          change i.val = P.n + (i.val - P.n)
          omega
        · apply Fin.ext
          change j.val = P.n + (j.val - P.n)
          omega
        · change a = b ∨ a.val = 1 ∧ b.val = 2
          simp only [Fin.ext_iff]
          dsimp [a, b]
          unfold second at hij
          omega

/-- Appending a diagonal singleton adds exactly one free tail point. -/
theorem FlatShape.sum_singleton {P : Pat2} {k n : ℕ} (hP : FlatShape P k n) :
    FlatShape (sumPat P singletonBlock) k (n + 1) := by
  have hsize := hP.size
  refine ⟨by change P.n + 1 = _; omega, ?_, ?_⟩
  · intro i j
    constructor
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
      · exact (hP.one a b).1 hab
      · change a = b at hab
        subst b
        exact ⟨le_rfl, Or.inl rfl⟩
    · intro hij
      have hiB : i.val < P.n + 1 := i.isLt
      have hjB : j.val < P.n + 1 := j.isLt
      by_cases hj : j.val < P.n
      · have hi : i.val < P.n := by have h := hij.1; omega
        exact Or.inl ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, Fin.ext rfl, Fin.ext rfl,
          (hP.one _ _).2 hij⟩
      · have he : i.val = P.n ∧ j.val = P.n := by unfold first at hij; omega
        refine Or.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Fin.ext ?_, Fin.ext ?_, rfl⟩
        · exact he.1
        · exact he.2
  · intro i j
    constructor
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
      · exact (hP.two a b).1 hab
      · change a = b at hab
        subst b
        exact Or.inl rfl
    · intro hij
      have hiB : i.val < P.n + 1 := i.isLt
      have hjB : j.val < P.n + 1 := j.isLt
      by_cases hj : j.val < P.n
      · have hi : i.val < P.n := by unfold second at hij; omega
        exact Or.inl ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, Fin.ext rfl, Fin.ext rfl,
          (hP.two _ _).2 hij⟩
      · have he : i.val = P.n ∧ j.val = P.n := by unfold second at hij; omega
        refine Or.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Fin.ext ?_, Fin.ext ?_, rfl⟩
        · exact he.1
        · exact he.2

theorem unitStack_flat (m : ℕ) : FlatShape (unitStack m) (m + 1) 0 := by
  induction m with
  | zero => exact unitBlock_flat
  | succ m ih => exact ih.sum_unit

theorem tailStack_flat {P : Pat2} {k : ℕ} (hP : FlatShape P k 0) (n : ℕ) :
    FlatShape (tailStack P n) k n := by
  induction n with
  | zero => exact hP
  | succ n ih => exact ih.sum_singleton

theorem diagram_flat (m n : ℕ) : FlatShape (diagram m n) (m + 1) n :=
  tailStack_flat (unitStack_flat m) n

/-- The flattening map changes only the proof of the carrier bound. -/
def FlatShape.fromFlat {P : Pat2} {k n : ℕ} (hP : FlatShape P k n)
    (i : Fin (3 * k + n)) : Fin P.n :=
  ⟨i.val, by rw [hP.size]; exact i.isLt⟩

def FlatShape.toFlat {P : Pat2} {k n : ℕ} (hP : FlatShape P k n)
    (i : Fin P.n) : Fin (3 * k + n) :=
  ⟨i.val, by rw [← hP.size]; exact i.isLt⟩

@[simp] theorem FlatShape.toFlat_fromFlat {P : Pat2} {k n : ℕ}
    (hP : FlatShape P k n) (i : Fin (3 * k + n)) :
    hP.toFlat (hP.fromFlat i) = i := Fin.ext rfl

@[simp] theorem FlatShape.fromFlat_toFlat {P : Pat2} {k n : ℕ}
    (hP : FlatShape P k n) (i : Fin P.n) :
    hP.fromFlat (hP.toFlat i) = i := Fin.ext rfl

/-- Exact equivalence of positive covers with the flat semantic interface. -/
theorem FlatShape.cov_iff {P : Pat2} {k n : ℕ} (hP : FlatShape P k n)
    (rows : Rows) (f : Fin P.n → Ord) :
    Cov rows P f ↔ Realizes rows k n (f ∘ hP.fromFlat) := by
  constructor
  · intro hf
    refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
    · intro i j hij
      exact hf.2 1 (Or.inl rfl) _ _ ((hP.one _ _).2 hij)
    · intro i j hij
      exact hf.2 2 (Or.inr rfl) _ _ ((hP.two _ _).2 hij)
  · intro hf
    refine ⟨fun i j hij => hf.1 (show hP.toFlat i < hP.toFlat j from hij), ?_⟩
    intro r hr i j hij
    rcases hr with rfl | rfl
    · exact hf.2.1 (hP.toFlat i) (hP.toFlat j) ((hP.one i j).1 hij)
    · exact hf.2.2 (hP.toFlat i) (hP.toFlat j) ((hP.two i j).1 hij)

/-- Original-code indices and serial-tree indices denote the same positions. -/
def codeToDiagram (m n : ℕ) (i : Fin (size (serialCode (m + 1) n))) :
    Fin (diagram m n).n :=
  (diagram_flat m n).fromFlat (fromCodeIndex (m + 1) n i)

def diagramToCode (m n : ℕ) (i : Fin (diagram m n).n) :
    Fin (size (serialCode (m + 1) n)) :=
  toCodeIndex (m + 1) n ((diagram_flat m n).toFlat i)

@[simp] theorem diagramToCode_codeToDiagram (m n : ℕ)
    (i : Fin (size (serialCode (m + 1) n))) :
    diagramToCode m n (codeToDiagram m n i) = i := Fin.ext rfl

@[simp] theorem codeToDiagram_diagramToCode (m n : ℕ)
    (i : Fin (diagram m n).n) :
    codeToDiagram m n (diagramToCode m n i) = i := Fin.ext rfl

/-- The bit-matrix code and the genuine serial sum have identical positive
covers, including the original row-zero convention. -/
theorem original_covers_iff_serial_cov {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) (m n : ℕ)
    (f : Fin (size (serialCode (m + 1) n)) → Ord) :
    covers rows 2 (serialCode (m + 1) n) f ↔
      Cov rows (diagram m n) (f ∘ diagramToCode m n) := by
  rw [(diagram_flat m n).cov_iff]
  constructor
  · intro hf
    exact realizes_of_covers hf
  · intro hf
    exact covers_of_realizes hzero hf

/-- Inverse form of the original covering equivalence. -/
theorem serial_cov_iff_original_covers {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) (m n : ℕ)
    (f : Fin (diagram m n).n → Ord) :
    Cov rows (diagram m n) f ↔
      covers rows 2 (serialCode (m + 1) n) (f ∘ codeToDiagram m n) := by
  rw [original_covers_iff_serial_cov hzero]
  simp only [Function.comp_def, codeToDiagram_diagramToCode]

/-- Original pattern validity supplies coverability of the whole serial tree. -/
theorem diagram_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m n : ℕ) : ∃ f, Cov rows (diagram m n) f := by
  obtain ⟨f, hf⟩ := serialCode_coverable hR (show 0 < 3 * (m + 1) + n by omega)
  exact ⟨_, (original_covers_iff_serial_cov hR.1 m n f).1 hf⟩

theorem diagram_minimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m n : ℕ) :
    IsLeast {f | Cov rows (diagram m n) f} (minimumMap rows (diagram m n)) :=
  serial_minimumMap_isLeast hR (by decide) (by decide)
    (diagram_serial m n) (diagram_coverable hR m n)

/-- Transport of the simultaneous serial minimum to the actual original code. -/
theorem original_minimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m n : ℕ) :
    IsLeast {f | covers rows 2 (serialCode (m + 1) n) f}
      (minimumMap rows (diagram m n) ∘ codeToDiagram m n) := by
  have hL := diagram_minimum_isLeast hR m n
  refine ⟨(serial_cov_iff_original_covers hR.1 m n _).1 hL.1, ?_⟩
  intro g hg i
  have h := hL.2 ((original_covers_iff_serial_cov hR.1 m n g).1 hg)
    (codeToDiagram m n i)
  simpa only [Function.comp_def, diagramToCode_codeToDiagram] using h

/-- Any proved pointwise least cover must be the independent coordinate
minimum vector already defined on original codes. -/
theorem codeMinimum_eq_of_isLeast {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) {c : ℕ}
    {f : Fin (size c) → Ord} (hf : IsLeast {g | covers rows 2 c g} f) :
    codeMinimum rows c = f := by
  have hcov := (cov_codePat_iff hzero c f).2 hf.1
  apply le_antisymm (minimumMap_le hcov)
  intro i
  obtain ⟨g, hg, hgi⟩ := leastVal_attained i (show ∃ g, Cov rows (codePat c) g from ⟨f, hcov⟩)
  exact (hf.2 ((cov_codePat_iff hzero c g).1 hg) i).trans_eq hgi

/-- Every original coordinate minimum is the corresponding serial minimum. -/
theorem serialCode_minimum_transport {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (m n : ℕ) :
    codeMinimum rows (serialCode (m + 1) n) =
      minimumMap rows (diagram m n) ∘ codeToDiagram m n :=
  codeMinimum_eq_of_isLeast hR.1 (original_minimum_isLeast hR m n)

/-- All coordinate minima of every positive-count serial-unit code are
simultaneously attained, with no independent coverability supplier. -/
theorem serialCode_minimum_isLeast {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (serialCode k n) f}
      (codeMinimum rows (serialCode k n)) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [serialCode_minimum_transport hR m n]
    exact original_minimum_isLeast hR m n

/-- Pointwise equality, not only equality of maxima, determines the least cover. -/
theorem serialCode_minimum_unique {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 0 < k)
    {f : Fin (size (serialCode k n)) → Ord}
    (hf : IsLeast {g | covers rows 2 (serialCode k n) g} f) :
    f = codeMinimum rows (serialCode k n) :=
  hf.unique (serialCode_minimum_isLeast hR hk n)

/-- The simultaneous minimum vector attains the original unmarked value. -/
theorem serialCode_minimum_attains_value {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    covers rows 2 (serialCode k n) (codeMinimum rows (serialCode k n)) ∧
      IsGreatest (Set.range (codeMinimum rows (serialCode k n))) (value k n) := by
  have hL := serialCode_minimum_isLeast hR hk n
  have hp := serialCode_pattern (show 0 < 3 * k + n by omega)
  refine ⟨hL.1, ?_⟩
  rw [value, ← codeValue_eq_canonical hR hp]
  simp only [codeValue, dif_pos hp.1]
  refine ⟨⟨codeTop _ hp.1, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hL.1.1.monotone (codeTop_greatest _ hp.1 i)

/-- Every coordinate of the minimum is a constructor expression. Appending a
unit minimizes its whole block above the preceding minimum top. -/
theorem unitStack_minimum_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (m : ℕ)
    (d : Fin (unitStack m).n) (hd : ∀ i, i ≤ d) :
    minimumMap rows (unitStack (m + 1)) =
      joinMap (minimumMap rows (unitStack m))
        (minimumAbove rows unitBlock (minimumMap rows (unitStack m) d)) :=
  serial_minimumMap_sum hR (by decide) (by decide)
    (unitStack_serial m) unitBlock_serial d hd (diagram_coverable hR (m + 1) 0)

/-- A free-tail constructor is the same vector law with a singleton block. -/
theorem diagram_minimum_tail_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (m n : ℕ)
    (d : Fin (diagram m n).n) (hd : ∀ i, i ≤ d) :
    minimumMap rows (diagram m (n + 1)) =
      joinMap (minimumMap rows (diagram m n))
        (minimumAbove rows singletonBlock (minimumMap rows (diagram m n) d)) :=
  serial_minimumMap_sum hR (by decide) (by decide)
    (diagram_serial m n) singletonBlock_serial d hd (diagram_coverable hR m (n + 1))

end LogicUnity.CrossRepo.RnCompositionalMinima

#print axioms LogicUnity.CrossRepo.RnCompositionalMinima.original_covers_iff_serial_cov
#print axioms LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_transport
#print axioms LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_isLeast
#print axioms LogicUnity.CrossRepo.RnCompositionalMinima.serialCode_minimum_attains_value
#print axioms LogicUnity.CrossRepo.RnCompositionalMinima.unitStack_minimum_succ
