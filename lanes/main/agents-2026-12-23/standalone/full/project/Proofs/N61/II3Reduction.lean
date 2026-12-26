-- Origin: logic-lineages, module Proofs.N61.II3Reduction; 52 of 74 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N27.Schematic
import Proofs.N61.Minima

/-! # II3Reduction

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`canonicalRange`, `canonicalRange_small`, `rangeShrink`, `shrunkRel`, `shrunkRel_wellOrder`,
`canonicalAnswer`, `canonicalAnswer_iso`, `effectiveMinimaCompare`, `iio_iso_unique`, `ii3_exact_remaining`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns Proofs.N27

def canonicalRange (n : ℕ) : Set Ord := canonicalValue n '' {c | pattern n c}

theorem canonicalRange_small (n : ℕ) : Small.{0} (canonicalRange n) := by
  apply Ordinal.bddAbove_iff_small.mp
  refine ⟨⨆ c, canonicalValue n c, ?_⟩
  rintro y ⟨c,_,rfl⟩
  exact Ordinal.le_iSup (canonicalValue n) c

attribute [local instance] canonicalRange_small

noncomputable def rangeShrink (n : ℕ) :=
  letI := canonicalRange_small n
  equivShrink (canonicalRange n)

def shrunkRel (n : ℕ) : Shrink.{0} (canonicalRange n) → Shrink.{0} (canonicalRange n) → Prop :=
  fun x y => (rangeShrink n).symm x < (rangeShrink n).symm y

instance shrunkRel_wellOrder (n : ℕ) : IsWellOrder _ (shrunkRel n) :=
  RelIso.IsWellOrder.preimage ((· < ·) : canonicalRange n → canonicalRange n → Prop) (rangeShrink n).symm

noncomputable def canonicalAnswer (n : ℕ) : Ord := Ordinal.type (shrunkRel n)

noncomputable def canonicalAnswer_iso (n : ℕ) : canonicalRange n ≃o Set.Iio (canonicalAnswer n) := by
  let e : ((· < ·) : canonicalRange n → canonicalRange n → Prop) ≃r shrunkRel n :=
    ⟨rangeShrink n, by
      intro a b
      change (rangeShrink n).symm (rangeShrink n a) < (rangeShrink n).symm (rangeShrink n b) ↔ a < b
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩
  exact OrderIso.ofRelIsoLT (e.trans (Ordinal.enum (shrunkRel n)).symm)

def effectiveMinimaCompare (n : ℕ) : Prop :=
  ∃ test : ℕ × ℕ → Bool, Computable test ∧ ∀ a b, pattern n a → pattern n b →
    (test (a,b) = true ↔ canonicalValue n a ≤ canonicalValue n b)

theorem ii3_canonical_iff (n : ℕ) (hn : n = 2 ∨ n = 3) :
    ii3 n hn (canonicalAnswer n) ↔ effectiveMinimaCompare n := by
  rw [ii3_iff]
  constructor
  · rintro ⟨value,hv,⟨test,hTest,h⟩,_⟩
    refine ⟨test,hTest,fun a b ha hb => ?_⟩
    simpa only [canonicalValue_eq ha (hv a ha),canonicalValue_eq hb (hv b hb)] using h a b ha hb
  · intro h
    exact ⟨canonicalValue n,fun _ hc => canonicalValue_spec hc,h,⟨canonicalAnswer_iso n⟩⟩

theorem iio_iso_unique {a b : Ord} (e : Set.Iio a ≃o Set.Iio b) : a = b := by
  have eq := e.toRelIsoLT.ordinal_lift_type_eq
  simpa [Ordinal.type_lt_Iio] using eq

theorem ii3_answer_forced {n : ℕ} {hn : n = 2 ∨ n = 3} {answer : Ord} (h : ii3 n hn answer) :
    answer = canonicalAnswer n := by
  obtain ⟨v,hv,_,⟨e⟩⟩ := (ii3_iff n hn answer).mp h
  have he : v '' {c | pattern n c} = canonicalRange n := by
    exact Set.image_congr (fun c hc => canonicalValue_eq hc (hv c hc))
  let f : v '' {c | pattern n c} ≃o canonicalRange n := OrderIso.setCongr _ _ he
  exact iio_iso_unique (e.symm.trans (f.trans (canonicalAnswer_iso n)))

/-- An equivalence in the frozen language, not a proof of the remaining effective comparison. -/
theorem ii3_exact_remaining (n : ℕ) (hn : n = 2 ∨ n = 3) (answer : Ord) :
    ii3 n hn answer ↔ answer = canonicalAnswer n ∧ effectiveMinimaCompare n := by
  constructor
  · intro h
    have he := ii3_answer_forced h
    exact ⟨he,(ii3_canonical_iff n hn).mp (he ▸ h)⟩
  · rintro ⟨rfl,h⟩
    exact (ii3_canonical_iff n hn).mpr h

end Proofs.N61
