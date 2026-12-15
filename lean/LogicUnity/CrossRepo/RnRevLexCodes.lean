import LogicUnity.CrossRepo.RnRevLexInstances
import LogicUnity.CrossRepo.RnCodedMinima
import Proofs.N61.FiniteCodeExtensions

/-!
# Unconditional coverability for the revlex splice instances

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md` §1.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-HARDWALL-draft.md`.

`blockPat k` and `forkPat` (`RnRevLexInstances`) are contained in valid original
order-two codes `blockCode k` and `forkCode`, which add only reflexivity, `R₂ ⊆ R₁`,
the row-one pair edges, and (for `forkPat`) the convexity edge `0 <₁ 3`.
`RnCodedMinima.code_coverable_of_pattern` makes them coverable in every pure presentation
of rows `≤ 2`, so `blockPat_isLeast`, `A2_isLeast` and `forkPat_isLeast` hold there with no
coverability premise.
-/

namespace LogicUnity.CrossRepo.RnRevLexCodes

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnRevLex
open Proofs.N61

/-- A positive cover of a code that contains a `Pat2` (with the same carrier) covers it. -/
theorem cov_of_covers {rows : Rows} {P : Pat2} {c : ℕ} (hn : size c = P.n)
    (hsub : ∀ k, (k = 1 ∨ k = 2) → ∀ i j : Fin P.n, P.rel k i j → rel c k i j)
    {f : Fin (size c) → Ord} (hf : covers rows 2 c f) :
    Cov rows P (f ∘ Fin.cast hn.symm) := by
  refine ⟨hf.1.comp (fun a b h => h), ?_⟩
  intro k hk i j hij
  exact hf.2 k (by rcases hk with rfl | rfl <;> decide) _ _ (hsub k hk i j hij)

/-- Coverability of a `Pat2` from any valid pure order-two code containing it. -/
theorem coverable_of_code {rows : Rows} (hR : presents (· ≤ 2) false rows) {P : Pat2} {c : ℕ}
    (hc : pattern 2 c) (hn : size c = P.n)
    (hsub : ∀ k, (k = 1 ∨ k = 2) → ∀ i j : Fin P.n, P.rel k i j → rel c k i j) :
    ∃ f, Cov rows P f := by
  obtain ⟨f, hf⟩ := RnCodedMinima.code_coverable_of_pattern hR hc
  exact ⟨_, cov_of_covers hn hsub hf⟩

/-! ### `blockCode k` -/

def blockFirst (i j : ℕ) : Prop := i = j ∨ (i = 0 ∧ 0 < j) ∨ (i % 2 = 1 ∧ j = i + 1)
def blockSecond (i j : ℕ) : Prop := i = j ∨ (i % 2 = 1 ∧ j = i + 1)

instance (i j : ℕ) : Decidable (blockFirst i j) := by unfold blockFirst; infer_instance
instance (i j : ℕ) : Decidable (blockSecond i j) := by unfold blockSecond; infer_instance

def blockCode (k : ℕ) : ℕ :=
  encodeMatrix 2 (2 * k + 1) (fun r i j =>
    if r = 1 then decide (blockFirst i j) else decide (blockSecond i j))

theorem blockCode_size (k : ℕ) : size (blockCode k) = 2 * k + 1 :=
  size_encodeMatrix _ _ _

theorem blockCode_first {k i j : ℕ} (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) :
    rel (blockCode k) 1 i j ↔ blockFirst i j := by
  rw [blockCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem blockCode_second {k i j : ℕ} (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) :
    rel (blockCode k) 2 i j ↔ blockSecond i j := by
  rw [blockCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem blockCode_pattern (k : ℕ) : pattern 2 (blockCode k) := by
  refine ⟨by rw [blockCode_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [blockCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (blockCode k) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, blockCode_first hx hx, blockCode_first hx hy,
      blockCode_first hy hz, blockCode_first hx hz, hz0]
    unfold blockFirst
    omega
  · simp only [show 1 + 1 = 2 from rfl, blockCode_second hx hx,
      blockCode_second hx hy, blockCode_second hy hz, blockCode_second hx hz,
      blockCode_first hx hy, blockCode_first hy hz]
    unfold blockFirst blockSecond
    omega

theorem blockPat_sub_blockCode (k : ℕ) :
    ∀ e, (e = 1 ∨ e = 2) → ∀ i j : Fin (blockPat k).n, (blockPat k).rel e i j →
      rel (blockCode k) e i j := by
  intro e he i j h
  have hi : i.val < 2 * k + 1 := i.isLt
  have hj : j.val < 2 * k + 1 := j.isLt
  rcases h with ⟨rfl, h0, hpos⟩ | ⟨rfl, hodd, hsucc⟩
  · exact (blockCode_first hi hj).2 (Or.inr (Or.inl ⟨h0, hpos⟩))
  · exact (blockCode_second hi hj).2 (Or.inr ⟨hodd, hsucc⟩)

theorem blockPat_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ∃ f, Cov rows (blockPat k) f :=
  coverable_of_code hR (blockCode_pattern k) (blockCode_size k) (blockPat_sub_blockCode k)

/-- **Unconditional `A_k`.** In every pure presentation of rows `≤ 2`, `revLexMin` is the
pointwise least positive cover of `blockPat k`. -/
theorem blockPat_isLeast_pure {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    IsLeast {f | Cov rows (blockPat k) f} (revLexMin rows (blockPat k)) :=
  blockPat_isLeast hR (by decide) (by decide) k (blockPat_coverable hR k)

/-- **Unconditional `A2`.** -/
theorem A2_isLeast_pure {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsLeast {f | Cov rows A2 f} (revLexMin rows A2) :=
  A2_isLeast hR (by decide) (by decide) (blockPat_coverable hR 2)

/-! ### `forkCode` -/

def forkFirst (i j : ℕ) : Prop :=
  i = j ∨ (i = 0 ∧ 0 < j) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4)
def forkSecond (i j : ℕ) : Prop := i = j ∨ (i = 1 ∧ j = 2)

instance (i j : ℕ) : Decidable (forkFirst i j) := by unfold forkFirst; infer_instance
instance (i j : ℕ) : Decidable (forkSecond i j) := by unfold forkSecond; infer_instance

def forkCode : ℕ :=
  encodeMatrix 2 5 (fun r i j =>
    if r = 1 then decide (forkFirst i j) else decide (forkSecond i j))

theorem forkCode_size : size forkCode = 5 := size_encodeMatrix _ _ _

theorem forkCode_first {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel forkCode 1 i j ↔ forkFirst i j := by
  rw [forkCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem forkCode_second {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel forkCode 2 i j ↔ forkSecond i j := by
  rw [forkCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem forkCode_pattern : pattern 2 forkCode := by
  refine ⟨by rw [forkCode_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [forkCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel forkCode 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, forkCode_first hx hx, forkCode_first hx hy,
      forkCode_first hy hz, forkCode_first hx hz, hz0]
    unfold forkFirst
    omega
  · simp only [show 1 + 1 = 2 from rfl, forkCode_second hx hx,
      forkCode_second hx hy, forkCode_second hy hz, forkCode_second hx hz,
      forkCode_first hx hy, forkCode_first hy hz]
    unfold forkFirst forkSecond
    omega

theorem forkPat_sub_forkCode :
    ∀ e, (e = 1 ∨ e = 2) → ∀ i j : Fin forkPat.n, forkPat.rel e i j → rel forkCode e i j := by
  intro e he i j h
  have hi : i.val < 5 := i.isLt
  have hj : j.val < 5 := j.isLt
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩
  · refine (forkCode_first hi hj).2 ?_
    unfold forkFirst
    omega
  · exact (forkCode_second hi hj).2 (Or.inr ⟨h1, h2⟩)

theorem forkPat_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f, Cov rows forkPat f :=
  coverable_of_code hR forkCode_pattern forkCode_size forkPat_sub_forkCode

/-- **Unconditional `forkPat`.** -/
theorem forkPat_isLeast_pure {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsLeast {f | Cov rows forkPat f} (revLexMin rows forkPat) :=
  forkPat_isLeast hR (by decide) (by decide) (forkPat_coverable hR)

end LogicUnity.CrossRepo.RnRevLexCodes
