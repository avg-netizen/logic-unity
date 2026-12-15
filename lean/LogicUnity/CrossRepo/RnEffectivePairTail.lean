import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnSuccessorMinima
import Proofs.N61.FiniteCodeExtensions

/-!
# Effective comparison of one-pair prefixes with free finite tails

The inputs are original finite pattern codes. Inside a prefix ending in an
adjacent proper row-two pair, row-one requirements may be arbitrary forward
edges. Row-two edges are diagonal except for that pair, and later points have
only diagonal requirements. Every admitted code has unmarked value T + n,
where T is the symbolic first row-two target and n is its free tail length.
No numerical identification of T is used.
-/

namespace LogicUnity.CrossRepo.RnEffectivePairTail

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnCodedMinima
open Proofs.N27 Proofs.N61
open Proofs.N56 (forallB forallB_spec existsB existsB_spec)

/-- A positive prefix with one adjacent proper second-row pair and a free tail.
Validity of the original code remains a separate condition. -/
structure PairTailShape (c s : ℕ) : Prop where
  target_lt : s + 1 < size c
  pair : rel c 2 s (s + 1)
  rowOne : ∀ i < size c, ∀ j < size c,
    rel c 1 i j → i ≤ j ∧ (j ≤ s + 1 ∨ i = j)
  rowTwo : ∀ i < size c, ∀ j < size c,
    rel c 2 i j → i = j ∨ i = s ∧ j = s + 1

def PairTailCode (c : ℕ) : Prop := ∃ s, PairTailShape c s

/-- The pair position, and consequently the tail length, is unique. -/
theorem pairTail_source_unique {c s t : ℕ}
    (hs : PairTailShape c s) (ht : PairTailShape c t) : s = t := by
  have htlt := ht.target_lt
  rcases hs.rowTwo t (by omega) (t + 1) ht.target_lt ht.pair with h | h
  · omega
  · exact h.1.symm

/-- A valid input supplies the proper pair through the original cover theorem. -/
theorem strictSecond_of_shape {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c s : ℕ}
    (hc : pattern 2 c) (hs : PairTailShape c s) : HasStrictSecond rows := by
  have hslt := hs.target_lt
  obtain ⟨f, hf⟩ := code_coverable_of_pattern hR hc
  exact ⟨f ⟨s, by omega⟩, f ⟨s + 1, hs.target_lt⟩,
    hf.1 (by show s < s + 1; omega),
    hf.2 2 le_rfl _ _ hs.pair⟩

/-- Extend a finite increasing prefix by consecutive ordinal successors. -/
def finiteTailMap {p N : ℕ} (f : Fin (p + 1) → Ord) (i : Fin N) : Ord :=
  if hi : i.val < p + 1 then f ⟨i.val, hi⟩
  else f (Fin.last p) + ((i.val - p : ℕ) : Ord)

theorem finiteTailMap_after {p N : ℕ} (f : Fin (p + 1) → Ord)
    (i : Fin N) (hi : p ≤ i.val) :
    finiteTailMap f i = f (Fin.last p) + ((i.val - p : ℕ) : Ord) := by
  by_cases h : i.val < p + 1
  · have he : i.val = p := by omega
    rw [finiteTailMap, dif_pos h]
    have he' : (⟨i.val, h⟩ : Fin (p + 1)) = Fin.last p := Fin.ext he
    rw [he', he, Nat.sub_self, Nat.cast_zero, add_zero]
  · simp [finiteTailMap, h]

theorem finiteTailMap_strictMono {p N : ℕ} {f : Fin (p + 1) → Ord}
    (hf : StrictMono f) : StrictMono (finiteTailMap (N := N) f) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < p + 1
  · by_cases hj : j.val < p + 1
    · simpa only [finiteTailMap, dif_pos hi, dif_pos hj] using
        hf (show (⟨i.val, hi⟩ : Fin (p + 1)) < ⟨j.val, hj⟩ from hij)
    · have hp : 0 < j.val - p := by omega
      have hp' : (0 : Ord) < ((j.val - p : ℕ) : Ord) := by exact_mod_cast hp
      have hlt : f (Fin.last p) < f (Fin.last p) + ((j.val - p : ℕ) : Ord) := by
        simpa only [add_zero] using (add_lt_add_iff_left (f (Fin.last p))).2 hp'
      simp only [finiteTailMap, dif_pos hi, dif_neg hj]
      exact (hf.monotone (Fin.le_last _)).trans_lt hlt
  · have hj : ¬ j.val < p + 1 := by omega
    have hgap : i.val - p < j.val - p := by omega
    have hgap' : ((i.val - p : ℕ) : Ord) < ((j.val - p : ℕ) : Ord) := by
      exact_mod_cast hgap
    simpa only [finiteTailMap, dif_neg hi, dif_neg hj] using
      (add_lt_add_iff_left (f (Fin.last p))).2 hgap'

/-- Strict increase pays at least one ordinal successor per carrier step. -/
theorem strictMono_add_offset_le {N : ℕ} {f : Fin N → Ord}
    (hf : StrictMono f) (s n : ℕ) (h : s + n < N) :
    f ⟨s, by omega⟩ + (n : Ord) ≤ f ⟨s + n, h⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : s + n < N := by omega
    have hstep := hf (show (⟨s + n, hprev⟩ : Fin N) < ⟨s + (n + 1), h⟩ by
      change s + n < s + (n + 1); omega)
    calc
      f ⟨s, by omega⟩ + ((n + 1 : ℕ) : Ord) =
          (f ⟨s, by omega⟩ + (n : Ord)) + 1 := by
            simp only [Nat.cast_succ, add_assoc]
      _ ≤ f ⟨s + n, hprev⟩ + 1 := add_le_add (ih hprev) le_rfl
      _ ≤ f ⟨s + (n + 1), h⟩ := Order.add_one_le_of_lt hstep

/-- The symbolic first pair plus consecutive successors covers every shape. -/
theorem pairTail_attains
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) {c s : ℕ} (hs : PairTailShape c s) :
    ∃ f, covers rows 2 c f ∧
      IsGreatest (Set.range f) (firstTarget rows + ((size c - (s + 2) : ℕ) : Ord)) := by
  have hslt := hs.target_lt
  have hfirst := firstPair_minima hR h1 h2 hne
  obtain ⟨g, hg, _, hgT⟩ := wrapped_cover_at_firstPair hR h1 h2 hfirst s
  let f : Fin (size c) → Ord := finiteTailMap (p := s + 1) g
  have hf : StrictMono f := finiteTailMap_strictMono hg.1
  have hold (i : Fin (size c)) (hi : i.val < s + 2) :
      f i = g ⟨i.val, hi⟩ := by
    dsimp only [f, finiteTailMap]
    rw [dif_pos hi]
    rfl
  have hrefl (k : ℕ) (hk : 0 < k) (ha : allowed k) (a : Ord) :
      rows k a a := (hR.2 k hk ha a a).2
        ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · intro k hk i j hij
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hf.monotone (by simpa [rel] using hij))
    · obtain ⟨hle, ht⟩ := hs.rowOne i.val i.isLt j.val j.isLt hij
      rcases ht with hj | he
      · have hi' : i.val < s + 2 := by omega
        have hj' : j.val < s + 2 := by omega
        rw [hold i hi', hold j hj']
        exact (pairWithRoots_first_exact hR h1 h2 hg _ _).2 hle
      · have he' : i = j := Fin.ext he
        subst j
        exact hrefl 1 one_pos h1 _
    · rcases hs.rowTwo i.val i.isLt j.val j.isLt hij with he | ⟨hi, hj⟩
      · have he' : i = j := Fin.ext he
        subst j
        exact hrefl 2 (by decide) h2 _
      · have hi' : i.val < s + 2 := by omega
        have hj' : j.val < s + 2 := by omega
        rw [hold i hi', hold j hj']
        exact hg.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, hi, hj⟩)
  · let top : Fin (size c) := ⟨size c - 1, by omega⟩
    have htop : f top = firstTarget rows + ((size c - (s + 2) : ℕ) : Ord) := by
      change finiteTailMap g top = _
      rw [finiteTailMap_after g top (by dsimp [top]; omega)]
      change g (pairTop s) + _ = _
      rw [hgT]
      congr 2
      dsimp [top]
      omega
    refine ⟨⟨top, htop⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hf.monotone (show i ≤ top by have hi := i.isLt; change i.val ≤ size c - 1; omega)).trans_eq htop

/-- Exact unmarked least maximum, without evaluating the first pair ordinal. -/
theorem pairTail_valueIs
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) {c s : ℕ} (hs : PairTailShape c s) :
    valueIs rows 2 c (firstTarget rows + ((size c - (s + 2) : ℕ) : Ord)) := by
  have hslt := hs.target_lt
  refine ⟨pairTail_attains hR h1 h2 hne hs, ?_⟩
  rintro β ⟨f, hf, hmax⟩
  let src : Fin (size c) := ⟨s, by omega⟩
  let tgt : Fin (size c) := ⟨s + 1, hs.target_lt⟩
  have hT : firstTarget rows ≤ f tgt :=
    firstTarget_le (hf.1 (show src < tgt by change s < s + 1; omega))
      (hf.2 2 le_rfl src tgt hs.pair)
  have hlast : s + 1 + (size c - (s + 2)) < size c := by omega
  have hgap := strictMono_add_offset_le hf.1 (s + 1) (size c - (s + 2)) hlast
  exact (add_le_add hT le_rfl).trans (hgap.trans (hmax.2 ⟨_, rfl⟩))

/-- In pure order two, validity discharges coverability and pair existence. -/
theorem pairTail_valueIs_pure {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c s : ℕ}
    (hc : pattern 2 c) (hs : PairTailShape c s) :
    valueIs rows 2 c (firstTarget rows + ((size c - (s + 2) : ℕ) : Ord)) :=
  pairTail_valueIs hR (by decide) (by decide) (strictSecond_of_shape hR hc hs) hs

/-- Agreement with the original canonical unmarked value. -/
theorem pairTail_canonical {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c s : ℕ}
    (hc : pattern 2 c) (hs : PairTailShape c s) :
    canonicalValue 2 c = firstTarget rows + ((size c - (s + 2) : ℕ) : Ord) :=
  (orderTwo_value_eq_any hR hc (pairTail_valueIs_pure hR hc hs)).symm

end LogicUnity.CrossRepo.RnEffectivePairTail
