import LogicUnity.CrossRepo.RnWrappingMinima
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import Proofs.N61.FiniteReflection

/-!
# Pointwise minima when proper second-row targets are greatest

Coordinate minima preserve every first-row constraint in any coverable positive
finite diagram. For a proper second-row edge to the greatest point, a source
minimum cannot reach beyond the least top: otherwise it would reflect a whole
smaller-top cover below itself. Thus every required second-row edge also survives
coordinate minimization when all its proper targets are greatest.

The result concerns positive covers. An absent constraint is not a negative
assertion, and arbitrary extra admitted relation symbols remain unrestricted.
-/

namespace LogicUnity.CrossRepo.RnTopTargetMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnFiniteDiagramCap
open Proofs.N61

/-- A positive finite cover wholly below a reflection target can be moved
wholly below its source. The finite signed atomic description of the given
tuple supplies the formula; only its order and row-one/two facts are needed. -/
theorem cover_reflect_below
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {a b : Ord} (hab : rows k a b) {P : Pat2} {g : Fin P.n → Ord}
    (hg : Cov rows P g) (hgb : ∀ i, g i < b) :
    ∃ f, Cov rows P f ∧ ∀ i, f i < a := by
  classical
  by_cases hn : 0 < P.n
  · let v : ℕ → Ord := fun _ => 0
    let w : ℕ → Ord := assign g v
    let D : Matrix := andMatrix ((atomList 2 P.n).map
      (signedLit rows allowed additive w))
    have hD : D.inScope (P.n + 0) := by
      simp only [Nat.add_zero]
      apply andMatrix_scope hn
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact signedLit_scope rows allowed additive w (atomList_scope hq)
    have hself : D.eval rows allowed additive (assign g v) := by
      dsimp [D]
      rw [andMatrix_eval]
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact (signedLit_eval rows allowed additive w w q).2 Iff.rfl
    obtain ⟨f, hfa, hDf⟩ :=
      (finite_diagram_iff hR hk hK hab P.n 0 D hD v
        (fun i hi => False.elim (Nat.not_lt_zero i hi))).2 ⟨g, hgb, hself⟩
    have hagree (p : Matrix) (hp : p ∈ atomList 2 P.n) :
        p.eval rows allowed additive (assign g v) ↔
          p.eval rows allowed additive (assign f v) := by
      have hmem : signedLit rows allowed additive w p ∈
          (atomList 2 P.n).map (signedLit rows allowed additive w) :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (signedLit_eval rows allowed additive w (assign f v) p).1
        ((andMatrix_eval rows allowed additive (assign f v) _).1 hDf _ hmem)
    refine ⟨f, ⟨?_, ?_⟩, hfa⟩
    · intro i j hij
      have hh := (hagree (.le j.val i.val) (mem_atomList_le j.isLt i.isLt)).not
      have hgnot : ¬ (Matrix.le j.val i.val).eval rows allowed additive (assign g v) := by
        simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt]
          using (hg.1 hij).not_ge
      have hfnot := hh.1 hgnot
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, not_le] using hfnot
    · intro r hr i j hij
      have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> decide
      have hrA : allowed r := by rcases hr with rfl | rfl <;> assumption
      have hgrel : (.row r i.val j.val : OriginalProblems.Patterns.Matrix).eval rows allowed additive (assign g v) := by
        simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt] using
          And.intro hrA (hg.2 r hr i j hij)
      have hfrel := (hagree (.row r i.val j.val)
        (mem_atomList_row hr2 i.isLt j.isLt)).1 hgrel
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, hrA, true_and]
        using hfrel
  · exact ⟨g, hg, fun i => False.elim (hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩

/-- Any required first-row edge in a coverable diagram is forward. -/
theorem first_index_le {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 1 i j) :
    i ≤ j := by
  obtain ⟨f, hf⟩ := hne
  have hle := ((hR.2 1 Nat.one_pos h1 _ _).1 (hf.2 1 (Or.inl rfl) i j hij)).1
  exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hle)

/-- Any required second-row edge in a coverable diagram is forward. -/
theorem second_index_le {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 2 i j) :
    i ≤ j := by
  obtain ⟨f, hf⟩ := hne
  have hle := ((hR.2 2 (by decide) h2 _ _).1 (hf.2 2 (Or.inr rfl) i j hij)).1
  exact le_of_not_gt (fun hji => (hf.1 hji).not_ge hle)

/-- Coordinate minima preserve arbitrary positive first-row constraints.
This requires neither a greatest point nor any restriction on row two. -/
theorem minimumMap_preserves_first
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 1 i j) :
    rows 1 (minimumMap rows P i) (minimumMap rows P j) := by
  obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
  have hreach : rows 1 (minimumMap rows P i) (f j) := by
    change rows 1 (leastVal rows P i) (f j)
    rw [← hfi]
    exact hf.2 1 (Or.inl rfl) i j hij
  exact rowOne_between hR h1
    ((minimumMap_strictMono hne).monotone (first_index_le hR h1 hne hij))
    (minimumMap_le hf j) hreach

/-- A diagram's own coordinate minimum cannot reach above its least maximum
by any positive admitted row. Otherwise a minimum-top cover would reflect
wholly below the coordinate minimum, contradicting its defining lower bound. -/
theorem minimumMap_row_cap
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n)
    {b : Ord} (hreach : rows k (minimumMap rows P i) b) :
    b ≤ minimumMap rows P d := by
  by_contra hnot
  have htop : minimumMap rows P d < b := lt_of_not_ge hnot
  obtain ⟨g, hg, hgd⟩ := leastVal_attained d hne
  have hgb : ∀ j, g j < b := fun j =>
    ((hg.1.monotone (hd j)).trans_eq hgd).trans_lt htop
  obtain ⟨f, hf, hfa⟩ := cover_reflect_below hR h1 h2 hk hK hreach hg hgb
  exact (hfa i).not_ge (minimumMap_le hf i)

/-- The first-row instance of the intrinsic coordinate cap. -/
theorem minimumMap_first_cap
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n)
    {b : Ord} (hreach : rows 1 (minimumMap rows P i) b) :
    b ≤ minimumMap rows P d :=
  minimumMap_row_cap hR h1 h2 Nat.one_pos h1 hne d hd i hreach

/-- A source-minimizing cover whose source reaches its own top by row one
must also minimize that top. -/
theorem minimizing_source_attains_top
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (d : Fin P.n) (hd : ∀ j, j ≤ d)
    {f : Fin P.n → Ord} (hf : Cov rows P f) {i : Fin P.n}
    (hfi : f i = minimumMap rows P i) (hreach : rows 1 (f i) (f d)) :
    f d = minimumMap rows P d := by
  apply le_antisymm ?_ (minimumMap_le hf d)
  exact minimumMap_first_cap hR h1 h2 ⟨f, hf⟩ d hd i (hfi ▸ hreach)

/-- Syntactic fragment: every required proper forward row-two edge ends at d.
Coverability separately excludes backward constraints. -/
def SecondTargetsTop (P : Pat2) (d : Fin P.n) : Prop :=
  ∀ i j, i < j → P.rel 2 i j → j = d

/-- Every coverable positive diagram in the common-top row-two fragment has
simultaneously attained coordinate minima. Its row-one constraints are arbitrary. -/
theorem minimumMap_cov_of_secondTargetsTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d) :
    Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · rcases eq_or_lt_of_le (second_index_le hR h2 hne hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht i j hlt hij
      subst j
      obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
      have hpair := hf.2 2 (Or.inr rfl) i d hij
      have hfd := minimizing_source_attains_top hR h1 h2 d hd hf hfi
        (first_of_second hR h1 h2 hpair)
      simpa only [hfi, hfd, minimumMap] using hpair

/-- Pointwise leastness for the common-top row-two fragment, in the ordinary
function order. No negative row assertion is included. -/
theorem isLeast_of_secondTargetsTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_secondTargetsTop hR h1 h2 hne d hd ht)

/-- The pointwise least cover in this fragment is unique. -/
theorem unique_of_secondTargetsTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) :
    g = minimumMap rows P :=
  hg.unique (isLeast_of_secondTargetsTop hR h1 h2 hne d hd ht)

/-- All-row-one positive diagrams have simultaneously attained minima;
diagonal row-two requirements are harmless. This includes the empty diagram. -/
theorem minimumMap_cov_of_diagonalSecond
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hdiag : DiagonalSecond P) :
    Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · have heq := hdiag i j hij
    subst j
    exact second_refl_of_presents hR h2 _

/-- Pointwise leastness for arbitrary coverable first-row positive diagrams. -/
theorem isLeast_of_diagonalSecond
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hdiag : DiagonalSecond P) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_diagonalSecond hR h1 h2 hne hdiag)

/-- A diagram genuinely using only row one, with no row-two requirements. -/
def FirstOnly (P : Pat2) : Prop := ∀ i j, ¬ P.rel 2 i j

/-- The first-only fragment needs row one alone to be admitted. In particular
this theorem applies directly to a pure-R₁ presentation. -/
theorem minimumMap_cov_of_firstOnly
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hfirst : FirstOnly P) :
    Cov rows P (minimumMap rows P) := by
  refine ⟨minimumMap_strictMono hne, ?_⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumMap_preserves_first hR h1 hne hij
  · exact False.elim (hfirst i j hij)

/-- The canonical pointwise least cover for the first-only fragment. -/
theorem isLeast_of_firstOnly
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hfirst : FirstOnly P) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  minimumMap_isLeast_of_cov (minimumMap_cov_of_firstOnly hR h1 hne hfirst)

/-- The existing finite-wrapper family belongs to the larger fragment. -/
theorem pairWithRoots_secondTargetsTop (n : ℕ) :
    SecondTargetsTop (pairWithRoots n) (pairTop n) := by
  intro i j _ hij
  rcases hij with ⟨hbad, _, _⟩ | ⟨_, _, hj⟩
  · cases hbad
  · exact Fin.ext hj

end LogicUnity.CrossRepo.RnTopTargetMinima

#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.cover_reflect_below
#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_preserves_first
#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_row_cap
#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_secondTargetsTop
#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_diagonalSecond
#print axioms LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_firstOnly
