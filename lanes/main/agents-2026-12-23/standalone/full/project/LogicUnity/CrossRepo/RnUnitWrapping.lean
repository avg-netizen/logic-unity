-- Origin: logic-unity, module LogicUnity.CrossRepo.RnUnitWrapping; 63 of 308 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnExtentSuccessor

/-! # RnUnitWrapping

13 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnUnitWrapping:
`pairWithRoots`, `pairSource`, `pairTop`, `AncestorSupply`, `pairLabel`, `pairLabel_source`, `pairLabel_top`,
`pairLabel_cov`, `PairSourcesAbove`, `first_of_second`.
-/

namespace LogicUnity.CrossRepo.RnUnitWrapping

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentSuccessor

/-- n ordinary ancestors, a row-2 source, and its target. Each ancestor is
required to reach the target by row 1; right convexity gives its intermediate
ancestry relations in any presentation. -/
def pairWithRoots (n : ℕ) : Pat2 :=
  ⟨n + 2, fun k i j =>
    (k = 1 ∧ i.val < n ∧ j.val = n + 1) ∨
    (k = 2 ∧ i.val = n ∧ j.val = n + 1)⟩

abbrev pairSource (n : ℕ) : Fin (pairWithRoots n).n := (Fin.last n).castSucc

abbrev pairTop (n : ℕ) : Fin (pairWithRoots n).n := Fin.last (n + 1)

abbrev ancestor (n : ℕ) (i : Fin n) : Fin (pairWithRoots n).n :=
  i.castSucc.castSucc

/-- Explicit semantic supplier: arbitrary finite increasing lists of row-1
ancestors below c whose reach includes b. -/
def AncestorSupply (rows : Rows) (c b : Ord) : Prop :=
  ∀ n : ℕ, ∃ f : Fin n → Ord,
    StrictMono f ∧ (∀ i, f i < c) ∧ ∀ i, rows 1 (f i) b

/-- Label the ancestors, then the source, then the target. -/
def pairLabel {n : ℕ} (f : Fin n → Ord) (c b : Ord) :
    Fin (pairWithRoots n).n → Ord :=
  appendMap (appendMap f c) b

@[simp] theorem pairLabel_ancestor {n : ℕ} (f : Fin n → Ord) (c b : Ord) (i : Fin n) :
    pairLabel f c b (ancestor n i) = f i := by
  simp [pairLabel, ancestor]

@[simp] theorem pairLabel_source {n : ℕ} (f : Fin n → Ord) (c b : Ord) :
    pairLabel f c b (pairSource n) = c := by
  simp [pairLabel, pairSource]

@[simp] theorem pairLabel_top {n : ℕ} (f : Fin n → Ord) (c b : Ord) :
    pairLabel f c b (pairTop n) = b := by
  simp [pairLabel, pairTop]

theorem pairLabel_strictMono {n : ℕ} {f : Fin n → Ord}
    (hf : StrictMono f) {c b : Ord} (hc : ∀ i, f i < c) (hcb : c < b) :
    StrictMono (pairLabel f c b) := by
  apply appendMap_strictMono (appendMap_strictMono hf hc)
  intro i
  by_cases hi : i.val < n
  · simpa only [appendMap, dif_pos hi] using (hc ⟨i.val, hi⟩).trans hcb
  · simpa only [appendMap, dif_neg hi] using hcb

theorem pairLabel_cov {rows : Rows} {n : ℕ} {f : Fin n → Ord}
    (hf : StrictMono f) {c b : Ord} (hc : ∀ i, f i < c) (hcb : c < b)
    (hpair : rows 2 c b) (hreach : ∀ i, rows 1 (f i) b) :
    Cov rows (pairWithRoots n) (pairLabel f c b) := by
  refine ⟨pairLabel_strictMono hf hc hcb, ?_⟩
  intro k hk i j hij
  rcases hij with ⟨rfl, hi, hj⟩ | ⟨rfl, hi, hj⟩
  · have hi' : i = ancestor n ⟨i.val, hi⟩ := Fin.ext rfl
    have hj' : j = pairTop n := Fin.ext hj
    rw [hi', hj', pairLabel_ancestor, pairLabel_top]
    exact hreach _
  · have hi' : i = pairSource n := Fin.ext hi
    have hj' : j = pairTop n := Fin.ext hj
    rw [hi', hj', pairLabel_source, pairLabel_top]
    exact hpair

/-- Source bound for every proper row-2 pair. This is the source half of
A-R1006's LeastPair hypothesis in the first-pair instance. -/
def PairSourcesAbove (rows : Rows) (c : Ord) : Prop :=
  ∀ p q, p < q → rows 2 p q → c ≤ p

theorem first_of_second {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {a b : Ord} (h : rows 2 a b) : rows 1 a b := by
  obtain ⟨hab, he⟩ := (hR.2 2 (by decide) h2 a b).1 h
  exact (hR.2 1 one_pos h1 a b).2
    ⟨hab, fun blocks hb n p hp v hv =>
      he blocks (hb.trans (by decide)) n p hp v hv⟩

end LogicUnity.CrossRepo.RnUnitWrapping
