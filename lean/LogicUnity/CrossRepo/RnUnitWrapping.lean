import LogicUnity.CrossRepo.RnExtentSuccessor
import LogicUnity.CrossRepo.RnExtentGap
import LogicUnity.CrossRepo.RnTopPoint
import LogicUnity.TrackA.UnitForest
import Proofs.N61.IV6Levels

/-!
# Finite ordinary wrapping of a unit

An ordinary unary wrapper preserves a unit-forest rank fixed by omega-power.
On the reflection side, any finite number of ordinary ancestors before one
strict row-2 pair preserves the least top, under an explicit supply of
row-1 ancestors below the pair source. The one-ancestor diagram is A-R1006's K.

The supplier is not inferred from the finite K witness. In the intended
pure-R2 instance it asks for arbitrarily long ancestor chains below
epsilon_0*omega reaching the first pair target.
-/

namespace LogicUnity.CrossRepo.RnUnitWrapping

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap

/-- Add ordinary unary roots above an existing unit forest. -/
def wrap : ℕ → U → U
  | 0, x => x
  | n + 1, x => .child .nil (wrap n x)

/-- Finite ordinary wrapping preserves every omega-power-fixed valuation. -/
theorem t_wrap_fixed (n : ℕ) {x : U} {α : Ord}
    (hx : U.t x = α) (hfix : (ω : Ord) ^ α = α) :
    U.t (wrap n x) = α := by
  induction n with
  | zero => exact hx
  | succ n ih => simpa only [wrap, U.t, zero_add, ih] using hfix

/-- Hereditarily exclude empty unit limits, the transient unit constructor.
This is a specific syntactic property, not a complete normal-form predicate. -/
def NoEmptyUnit : U → Prop
  | .nil => True
  | .child i k => NoEmptyUnit i ∧ NoEmptyUnit k
  | .unit i l => l ≠ .nil ∧ NoEmptyUnit i ∧ NoEmptyUnit l

theorem noEmptyUnit_wrap (n : ℕ) {x : U} (hx : NoEmptyUnit x) :
    NoEmptyUnit (wrap n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ⟨trivial, ih⟩

theorem noEmptyUnit_pEp : NoEmptyUnit pEp := by
  simp [pEp, NoEmptyUnit]

theorem wrap_pEp_rank (n : ℕ) : HasRankU (wrap n pEp) ε₀ := by
  have ht := t_wrap_fixed n t_pEp (omega0_opow_epsilon 0)
  rw [← ht]
  exact theorem_J _

/-- The transient identity explains why an unrestricted unit-edge dictionary
must first normalize empty limits. It is not used for the wrapping family. -/
theorem empty_unit_value (i : U) :
    U.t (.unit i .nil) = U.t (.child i i) := by
  simp only [U.t, J_zero]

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

theorem pairWithRoots_one : pairWithRoots 1 = RnTopPoint.K := by
  unfold pairWithRoots RnTopPoint.K
  congr 1
  funext k i j
  apply propext
  simp only [Nat.lt_one_iff]

/-- Explicit semantic supplier: arbitrary finite increasing lists of row-1
ancestors below c whose reach includes b. -/
def AncestorSupply (rows : Rows) (c b : Ord) : Prop :=
  ∀ n : ℕ, ∃ f : Fin n → Ord,
    StrictMono f ∧ (∀ i, f i < c) ∧ ∀ i, rows 1 (f i) b

/-- Transfer the ancestor supplier using only agreement at the fixed target.
No periodicity assertion is built into this lemma. -/
theorem ancestorSupply_transfer {R S : Rows} {c b : Ord}
    (htransfer : ∀ a, a < c → S 1 a b → R 1 a b)
    (hs : AncestorSupply S c b) : AncestorSupply R c b := by
  intro n
  obtain ⟨f, hf, hc, hreach⟩ := hs n
  exact ⟨f, hf, hc, fun i => htransfer (f i) (hc i) (hreach i)⟩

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

/-- Every finite ancestor stack has a cover attaining the same pair target. -/
theorem pairWithRoots_attains {rows : Rows} {c b : Ord}
    (hcb : c < b) (hpair : rows 2 c b) (hs : AncestorSupply rows c b) (n : ℕ) :
    ∃ f, Cov rows (pairWithRoots n) f ∧ f (pairTop n) = b := by
  obtain ⟨f, hf, hc, hreach⟩ := hs n
  exact ⟨pairLabel f c b, pairLabel_cov hf hc hcb hpair hreach, pairLabel_top f c b⟩

/-- **Finite wrapping invariance of the least top.** The pair target bound
supplies the lower estimate, and the ancestor supplier gives an exact witness. -/
theorem pairWithRoots_leastTop {rows : Rows} {c b : Ord}
    (hT : PairTargetsAbove rows b) (hcb : c < b) (hpair : rows 2 c b)
    (hs : AncestorSupply rows c b) (n : ℕ) :
    leastVal rows (pairWithRoots n) (pairTop n) = b := by
  obtain ⟨f, hf, htop⟩ := pairWithRoots_attains hcb hpair hs n
  apply le_antisymm
  · simpa only [htop] using leastVal_le (pairTop n) hf
  · exact pairTarget_le_leastVal hT ⟨f, hf⟩
      (show pairSource n < pairTop n from Nat.lt_succ_self n)
      (Or.inr ⟨rfl, rfl, rfl⟩) le_rfl

/-- A concrete sufficient supplier: all positive finite multiples of a reach b.
The increasing ancestors a, 2a, ..., na lie below a*omega. -/
theorem ancestorSupply_of_multiples {rows : Rows} {a b : Ord} (ha : 0 < a)
    (hreach : ∀ m : ℕ, 0 < m → rows 1 (a * (m : Ord)) b) :
    AncestorSupply rows (a * ω) b := by
  intro n
  refine ⟨fun i => a * ((i.val + 1 : ℕ) : Ord), ?_, ?_, ?_⟩
  · intro i j hij
    apply (mul_lt_mul_iff_right₀ ha).2
    have h : i.val + 1 < j.val + 1 := Nat.succ_lt_succ hij
    exact_mod_cast h
  · intro i
    exact (mul_lt_mul_iff_right₀ ha).2 (natCast_lt_omega0 _)
  · intro i
    exact hreach (i.val + 1) (Nat.succ_pos _)

/-- Source ranks and reflection tops are both invariant on the finite-wrapper
family. This verifies an equality constraint on the proposed order calibration. -/
theorem unit_wrapping_consistent {rows : Rows}
    (hL : RnTopPoint.LeastPair rows)
    (hpair : rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e))
    (hs : AncestorSupply rows RnTopPoint.w (RnTopPoint.w + RnTopPoint.e))
    (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (pairWithRoots (n + 1)) (pairTop (n + 1)) =
        RnTopPoint.w + RnTopPoint.e := by
  refine ⟨wrap_pEp_rank n, noEmptyUnit_wrap n noEmptyUnit_pEp, ?_⟩
  exact pairWithRoots_leastTop (fun p q hpq h => (hL p q hpq h).2)
    RnTopPoint.w_lt_we hpair hs (n + 1)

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

/-- Right convexity fills exactly the ordinary ancestry chain. -/
theorem pairWithRoots_first_exact {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {n : ℕ} {g : Fin (pairWithRoots n).n → Ord} (hg : Cov rows (pairWithRoots n) g)
    (i j : Fin (pairWithRoots n).n) : rows 1 (g i) (g j) ↔ i ≤ j := by
  constructor
  · intro h
    have hle := ((hR.2 1 one_pos h1 _ _).1 h).1
    exact le_of_not_gt (fun hji => (hg.1 hji).not_ge hle)
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact (hR.2 1 one_pos h1 _ _).2
        ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    · by_cases hi : i.val < n
      · have hit : rows 1 (g i) (g (pairTop n)) :=
          hg.2 1 (Or.inl rfl) i (pairTop n) (Or.inl ⟨rfl, hi, rfl⟩)
        exact Proofs.N61.rowOne_between hR h1 (hg.1.monotone hij)
          (hg.1.monotone (Fin.le_last j)) hit
      · have hvals : i.val = n ∧ j.val = n + 1 := by
          have hbound := j.isLt
          change j.val < n + 2 at hbound
          change i.val < j.val at hlt
          omega
        exact first_of_second hR h1 h2
          (hg.2 2 (Or.inr rfl) i j (Or.inr ⟨rfl, hvals.1, hvals.2⟩))

/-- No ancestor below the first possible row-2 source can introduce an
additional proper row-2 edge. -/
theorem pairWithRoots_second_exact {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h2 : allowed 2) {c : Ord}
    (hS : PairSourcesAbove rows c) {n : ℕ}
    {g : Fin (pairWithRoots n).n → Ord} (hg : Cov rows (pairWithRoots n) g)
    (hlow : ∀ i : Fin n, g (ancestor n i) < c)
    (i j : Fin (pairWithRoots n).n) :
    rows 2 (g i) (g j) ↔ i = j ∨ i = pairSource n ∧ j = pairTop n := by
  constructor
  · intro h
    have hle := ((hR.2 2 (by decide) h2 _ _).1 h).1
    have hij : i ≤ j := le_of_not_gt (fun hji => (hg.1 hji).not_ge hle)
    rcases eq_or_lt_of_le hij with heq | hlt
    · exact Or.inl heq
    · right
      have hi : ¬ i.val < n := by
        intro hi
        have heq : i = ancestor n ⟨i.val, hi⟩ := Fin.ext rfl
        have hbelow : g i < c := (congrArg g heq).trans_lt (hlow ⟨i.val, hi⟩)
        exact hbelow.not_ge (hS (g i) (g j) (hg.1 hlt) h)
      have hvals : i.val = n ∧ j.val = n + 1 := by
        have hbound := j.isLt
        change j.val < n + 2 at hbound
        change i.val < j.val at hlt
        omega
      exact ⟨Fin.ext hvals.1, Fin.ext hvals.2⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact second_refl_of_presents hR h2 _
    · exact hg.2 2 (Or.inr rfl) _ _ (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Exact finite signature: row 1 is the ancestry chain; row 2 consists of
diagonal pairs and the designated source-to-target edge. -/
def ExactWrapped (rows : Rows) (n : ℕ) (g : Fin (pairWithRoots n).n → Ord) : Prop :=
  StrictMono g ∧
  (∀ i j, rows 1 (g i) (g j) ↔ i ≤ j) ∧
  (∀ i j, rows 2 (g i) (g j) ↔ i = j ∨ i = pairSource n ∧ j = pairTop n)

/-- The supplied witness realizes the full finite signature, not only its
positive requirements. -/
theorem exists_exactWrapped {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hS : PairSourcesAbove rows c) (hcb : c < b)
    (hpair : rows 2 c b) (hs : AncestorSupply rows c b) (n : ℕ) :
    ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = b := by
  obtain ⟨f, hf, hc, hreach⟩ := hs n
  have hg := pairLabel_cov hf hc hcb hpair hreach
  refine ⟨pairLabel f c b,
    ⟨hg.1, pairWithRoots_first_exact hR h1 h2 hg, ?_⟩, pairLabel_top f c b⟩
  apply pairWithRoots_second_exact hR h2 hS hg
  intro i
  simpa only [pairLabel_ancestor] using hc i

/-- Exact finite realizations have the same least top as positive covers.
This remains a least-top assertion, not a pointwise isominimal-cover theorem. -/
theorem exactWrapped_isLeast_top {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord} (hS : PairSourcesAbove rows c) (hT : PairTargetsAbove rows b)
    (hcb : c < b) (hpair : rows 2 c b) (hs : AncestorSupply rows c b) (n : ℕ) :
    IsLeast {x | ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = x} b := by
  refine ⟨exists_exactWrapped hR h1 h2 hS hcb hpair hs n, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hT _ _ (hg.1 (show pairSource n < pairTop n from Nat.lt_succ_self n))
    ((hg.2.2 (pairSource n) (pairTop n)).2 (Or.inr ⟨rfl, rfl⟩))


end LogicUnity.CrossRepo.RnUnitWrapping

#print axioms LogicUnity.CrossRepo.RnUnitWrapping.t_wrap_fixed
#print axioms LogicUnity.CrossRepo.RnUnitWrapping.wrap_pEp_rank
#print axioms LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_leastTop
#print axioms LogicUnity.CrossRepo.RnUnitWrapping.ancestorSupply_of_multiples
#print axioms LogicUnity.CrossRepo.RnUnitWrapping.unit_wrapping_consistent

#print axioms LogicUnity.CrossRepo.RnUnitWrapping.exactWrapped_isLeast_top
