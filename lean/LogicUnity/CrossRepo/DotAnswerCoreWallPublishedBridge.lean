import LogicUnity.CrossRepo.DotAnswerCoreWallEnvelope

/-! Lean side of the paper proof from Wilken 2018, Definition 2.5 and
Corollaries 4.10–4.11. The input named here is the exact part of the published
enumeration that is not yet linked to native rows in Lean. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open RnKappaIndex (IsKappaIndex Min1)
open RnKappaRecursion

theorem strictMono_Iio_ge {a b : O} (f : Set.Iio a → Set.Iio b) (M : StrictMono f) :
    ∀ x, x.val ≤ (f x).val := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra h
    have l := lt_of_not_ge h
    let y : Set.Iio a := ⟨(f x).val,l.trans x.2⟩
    have yx : y<x := l
    exact (M yx).not_ge (ih y yx)

theorem answer_eq_of_min1_embedding {rows : Rows} (hR : presents (·≤2) false rows)
    (f : Set.Iio coreBound → {x : O // Min1 (rows 1) x ∧ x<coreBound})
    (M : StrictMono f) : A=coreBound := by
  obtain ⟨_,⟨e⟩⟩ := isKappaIndex_coreBound hR
  have lo : coreBound ≤ A := by
    by_contra h
    let x : Set.Iio coreBound := ⟨A,lt_of_not_ge h⟩
    have h' := strictMono_Iio_ge (e ∘ f) (e.strictMono.comp M) x
    exact (e (f x)).2.not_ge h'
  exact RnAnswerCoreReduction.answer_le_coreBound.antisymm lo

/-- Only the power-indexed points cited by Wilken's Corollary 4.11 are
needed. No claim that all computed tracking chains agree is an argument. -/
theorem answer_eq_of_principal_min1_map {rows : Rows} (hR : presents (·≤2) false rows)
    (f : O → O)
    (hgood : ∀ β<coreBound, Min1 (rows 1) (f ((ω:O)^β)) ∧ f ((ω:O)^β)<coreBound)
    (hmono : ∀ a b, a<b → b<coreBound → f ((ω:O)^a)<f ((ω:O)^b)) :
    A=coreBound :=
  answer_eq_of_min1_embedding hR
    (fun b => ⟨f ((ω:O)^b.val),hgood b.val b.2⟩)
    (fun a b h => hmono a.val b.val h b.2)

#print axioms answer_eq_of_min1_embedding
#print axioms answer_eq_of_principal_min1_map
end LogicUnity.CrossRepo.DotAnswerCoreWall
