import LogicUnity.CrossRepo.RnRootedMinima
import LogicUnity.CrossRepo.RnTargetReachCodes

/-!
# Original-code adapter for recursively rooted positive minima

The decomposition certificate belongs to the original finite relation
matrix. Coverability is explicit for a general signature and follows from
validity alone in the pure-R2 presentation.
-/

namespace LogicUnity.CrossRepo.RnRootedCodes

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnRootedMinima
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnSerialMinima

theorem coded_isLeast_of_coverable
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} (hP : Rooted (codePat c))
    (hne : ∃ f, covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) := by
  have hcov : ∃ f, Cov rows (codePat c) f := by
    obtain ⟨f,hf⟩ := hne
    exact ⟨f,(cov_codePat_iff hR.1 c f).2 hf⟩
  have hL := rooted_minimumMap_isLeast hR h1 h2 hP hcov
  exact ⟨(cov_codePat_iff hR.1 c _).1 hL.1,
    fun f hf => hL.2 ((cov_codePat_iff hR.1 c f).2 hf)⟩

theorem coded_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hP : Rooted (codePat c)) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast_of_coverable hR (by decide) (by decide) hP
    (code_coverable_of_pattern hR hc)

theorem coded_minimum_attains_canonical {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    (hP : Rooted (codePat c)) :
    covers rows 2 c (codeMinimum rows c) ∧
      IsGreatest (Set.range (codeMinimum rows c)) (canonicalValue 2 c) := by
  have hL := coded_isLeast hR hc hP
  refine ⟨hL.1,?_⟩
  rw [← codeValue_eq_canonical hR hc]
  simp only [codeValue,dif_pos hc.1]
  refine ⟨⟨codeTop c hc.1,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hL.1.1.monotone (codeTop_greatest c hc.1 i)

theorem coded_unique {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hP : Rooted (codePat c))
    {g : Fin (size c) → Ord} (hg : IsLeast {f | covers rows 2 c f} g) :
    g = codeMinimum rows c :=
  hg.unique (coded_isLeast hR hc hP)

theorem rooted_minimumMap_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows (rootPat P) f) :
    minimumMap rows (rootPat P) =
      rootMap (minimumMap rows (rootPat P) 0)
        (minimumAbove rows P (minimumMap rows (rootPat P) 0)) :=
  minimumMap_root hR h1 (fun _ ha => rooted_minimumAbove_isLeast hR h1 h2 hP ha) hne

theorem rooted_minimumAbove_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) {a : Ord} (hne : ∃ f, CovAbove rows (rootPat P) a f) :
    minimumAbove rows (rootPat P) a =
      rootMap (minimumAbove rows (rootPat P) a 0)
        (minimumAbove rows P (minimumAbove rows (rootPat P) a 0)) :=
  minimumAbove_root hR h1
    (fun _ ha => rooted_minimumAbove_isLeast hR h1 h2 hP ha) hne

/-- Transfer a rooted decomposition through positive-cover equivalence.
This accommodates the reflexive diagonal entries of original matrices,
which are deliberately omitted from the abstract root constructor. -/
theorem coded_isLeast_of_equivalent_coverable
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} {P : Pat2} (hP : Rooted P) (e : Fin P.n ≃ Fin (size c))
    (hcov : ∀ f, Cov rows P (f ∘ e) ↔ covers rows 2 c f)
    (hne : ∃ f, covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) := by
  obtain ⟨f,hf⟩ := hne
  have hL := rooted_minimumMap_isLeast hR h1 h2 hP ⟨f ∘ e,(hcov f).2 hf⟩
  let g : Fin (size c) → Ord := minimumMap rows P ∘ e.symm
  have hge : g ∘ e = minimumMap rows P := by
    funext i
    simp only [g,Function.comp_apply,Equiv.symm_apply_apply]
  have hg : covers rows 2 c g := (hcov g).1 (by rw [hge]; exact hL.1)
  have hleast : ∀ f, covers rows 2 c f → g ≤ f := by
    intro f hf i
    simpa only [g,Function.comp_apply,Equiv.apply_symm_apply] using
      hL.2 ((hcov f).2 hf) (e.symm i)
  have hcode : IsLeast {f | Cov rows (codePat c) f} g :=
    ⟨(cov_codePat_iff hR.1 c g).2 hg,
      fun f hf => hleast f ((cov_codePat_iff hR.1 c f).1 hf)⟩
  have hmin := minimumMap_of_isLeast hcode
  exact ⟨(cov_codePat_iff hR.1 c _).1 hmin.1,
    fun f hf => hmin.2 ((cov_codePat_iff hR.1 c f).2 hf)⟩

theorem coded_isLeast_of_equivalent {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c)
    {P : Pat2} (hP : Rooted P) (e : Fin P.n ≃ Fin (size c))
    (hcov : ∀ f, Cov rows P (f ∘ e) ↔ covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  coded_isLeast_of_equivalent_coverable hR (by decide) (by decide) hP e hcov
    (code_coverable_of_pattern hR hc)

end LogicUnity.CrossRepo.RnRootedCodes
