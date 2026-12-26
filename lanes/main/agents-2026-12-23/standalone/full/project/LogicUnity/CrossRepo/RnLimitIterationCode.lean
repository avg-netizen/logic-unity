-- Origin: logic-unity, module LogicUnity.CrossRepo.RnLimitIterationCode; 74 of 278 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnLimitRowCode

/-! # RnLimitIterationCode

9 of the 25 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnLimitIterationCode:
`encode`, `encode_pattern`, `spanLabels`, `spanLabels_source`, `cov_of_pair_reaching_limit`, `iterationSup`,
`value_lt_iterationSup`.
-/

namespace LogicUnity.CrossRepo.RnLimitIterationCode

open OriginalProblems.Patterns Ordinal Order

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentGap

open LogicUnity.CrossRepo.RnUnitWrapping

open LogicUnity.CrossRepo.RnWrappingMinima

open LogicUnity.CrossRepo.RnTopTargetMinima

open LogicUnity.CrossRepo.RnLimitRowCode

open Proofs.N61

/-- Literal unit iteration, normalized into the original sibling code. -/
def encode (n : ℕ) : ℕ := siblingCode n

theorem encode_pattern (n : ℕ) : pattern 2 (encode n) := siblingCode_pattern n

/-- r,c,b followed by consecutive successors of b. -/
def spanLabels (r c b : Ord) (n : ℕ) (i : Fin (diagram n).n) : Ord :=
  if i.val=0 then r else if i.val=1 then c else b+((i.val-2 : ℕ) : Ord)

theorem spanLabels_source (r c b : Ord) (n : ℕ) :
    spanLabels r c b n (unitSource n) = c := by simp [spanLabels,unitSource]

theorem spanLabels_strictMono {r c b : Ord} (hrc : r<c) (hcb : c<b) (n : ℕ) :
    StrictMono (spanLabels r c b n) := by
  intro i j hij
  have hij' : i.val<j.val := hij
  by_cases hi0 : i.val=0
  · have hj0 : j.val≠0 := by omega
    by_cases hj1 : j.val=1
    · simpa only [spanLabels,if_pos hi0,if_neg hj0,if_pos hj1] using hrc
    · simp only [spanLabels,if_pos hi0,if_neg hj0,if_neg hj1]
      exact (hrc.trans hcb).trans_le le_self_add
  · have hj0 : j.val≠0 := by omega
    by_cases hi1 : i.val=1
    · have hj1 : j.val≠1 := by omega
      simp only [spanLabels,if_neg hi0,if_pos hi1,if_neg hj0,if_neg hj1]
      exact hcb.trans_le le_self_add
    · have hj1 : j.val≠1 := by omega
      simp only [spanLabels,if_neg hi0,if_neg hi1,if_neg hj0,if_neg hj1]
      apply (add_lt_add_iff_left _).2
      exact_mod_cast (show i.val-2<j.val-2 by omega)

theorem spanLabels_below {r c b d : Ord} (hrc : r<c) (hcb : c<b)
    (hbd : b<d) (hd : IsSuccLimit d) (n : ℕ) :
    ∀ i, spanLabels r c b n i < d := by
  intro i
  by_cases hi0 : i.val=0
  · simpa only [spanLabels,if_pos hi0] using (hrc.trans hcb).trans hbd
  · by_cases hi1 : i.val=1
    · simpa only [spanLabels,if_neg hi0,if_pos hi1] using hcb.trans hbd
    · simpa only [spanLabels,if_neg hi0,if_neg hi1] using hd.add_natCast_lt hbd (i.val-2)

/-- A pair whose ancestor and source reach a later limit point realizes
every finite sibling diagram with its original source coordinate fixed. -/
theorem cov_of_pair_reaching_limit
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {r c b d : Ord} (hrc : r<c) (hcb : c<b) (hbd : b<d)
    (hd : IsSuccLimit d) (hrd : rows 1 r d) (hcd : rows 1 c d)
    (hpair : rows 2 c b) (n : ℕ) :
    Cov rows (diagram n) (spanLabels r c b n) := by
  have hmono := spanLabels_strictMono hrc hcb n
  have hbelow := spanLabels_below hrc hcb hbd hd n
  refine ⟨hmono,?_⟩
  intro q hq i j hij
  rcases hq with rfl | rfl
  · change first i.val j.val at hij
    rcases hij.2 with heq | hi
    · have he : i=j := Fin.ext heq
      subst j
      exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
    · have hle := hmono.monotone (show i≤j from hij.1)
      rcases (show i.val=0 ∨ i.val=1 by omega) with hi | hi
      · simp only [spanLabels,if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle (hbelow j).le hrd
      · have hi0 : i.val≠0 := by omega
        simp only [spanLabels,if_neg hi0,if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle (hbelow j).le hcd
  · change second i.val j.val at hij
    rcases hij with heq | ⟨hi,hj⟩
    · have he : i=j := Fin.ext heq
      subst j
      exact second_refl_of_presents hR h2 _
    · simpa [spanLabels,hi,hj] using hpair

/-- The new target limit required by the finite unit-iteration family. -/
noncomputable def iterationSup : Ord := ⨆ n : ℕ, value n

theorem value_lt_iterationSup {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (n : ℕ) : value n < iterationSup :=
  (value_strictMono hR (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun i : ℕ => value i) (n+1))

end LogicUnity.CrossRepo.RnLimitIterationCode
