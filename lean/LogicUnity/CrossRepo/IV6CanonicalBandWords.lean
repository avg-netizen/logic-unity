import LogicUnity.CrossRepo.IV6CanonicalBandDiagrams
import Proofs.Dec8.IV6OrderedFiniteMatching

/-! Any finite ordered word of canonical corridor labels occurs
arbitrarily late inside every adjacent first-level band, and
the whole diagram can move together to another such band. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem cofinal_finite_canonical_band_words_with_old (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    (G : Finset O) (hG : ∀ z∈G,z<a ∧ z<d)
    {n : ℕ} (labels : Fin n→ℕ) {p : O} (pb : p < nextEpsLevel hR a 1) :
    ∃ (X : Fin n→EpsilonAtom) (j : EpsilonAtom→ℕ) (g : O→O),
      StrictMono X ∧ (∀ i,p < (X i).val ∧ j (X i)=labels i) ∧
      EpsilonBandTransport R a d (nextEpsLevel hR d 1)
        (G∪canonicalBandDiagram a (Finset.univ.image X) j) g := by
  classical
  let B := nextEpsLevel hR a 1
  let P (i : Fin n) (_ : {k : Fin n // k < i}→O) (x : O) :=
    p<x ∧ a<x ∧ (ω:O)^x=x ∧
      multipleSuccessorPower x 2 (labels i+2) ≤ insideCap hR a 1 x ∧
      insideCap hR a 1 x < multipleSuccessorPower x 2 (labels i+3)
  have BP : 0<B := epsilon_pos (level_epsilon 1 (nextEpsLevel_isLeast hR a 1).1.1)
  have ext (i : Fin n) (prev : {k : Fin n // k < i}→O) (pv : ∀ j,prev j < B) :
      ∃ y < B,(∀ j,prev j<y) ∧ P i prev y := by
    let q := Finset.univ.sup prev
    have qb : q<B := (Finset.sup_lt_iff BP).mpr (fun j _=>pv j)
    obtain ⟨y,qy,ay,yb,ey,lo,hi⟩ := cofinal_adjacent_finite_tower_brackets hR a (labels i)
      (max p q) (max_lt pb qb)
    refine ⟨y,yb,(fun j=>?_), (le_max_left _ _).trans_lt qy,ay,ey,lo,hi⟩
    exact (Finset.le_sup (f:=prev) (Finset.mem_univ j)).trans_lt ((le_max_right _ _).trans_lt qy)
  obtain ⟨F,Fm,Fb,Fp⟩ := ordered_assignment_of_local_extension B P ext
  let X (i : Fin n) : EpsilonAtom := ⟨F i,(Fp i).2.2.1⟩
  have Xm : StrictMono X := fun _ _ lt=>Fm lt
  let j (x : EpsilonAtom) : ℕ := if h : ∃ i,X i=x then labels h.choose else 0
  have tag (i : Fin n) : j (X i)=labels i := by
    let h : ∃ k,X k=X i := ⟨i,rfl⟩
    change (if h : ∃ k,X k=X i then labels h.choose else 0)=_
    rw [dif_pos h,Xm.injective h.choose_spec]
  obtain ⟨g,M⟩ := canonical_band_diagrams_with_old_transfer hR ea ed G hG (Finset.univ.image X) j
    (fun x hx=>by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(Fp i).2.1,Fb i⟩)
    (fun x hx=>by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      rw [tag]
      exact (Fp i).2.2.2)
  exact ⟨X,j,g,Xm,fun i=>⟨(Fp i).1,tag i⟩,M⟩

theorem cofinal_finite_canonical_band_words (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    {n : ℕ} (labels : Fin n→ℕ) {p : O} (pb : p < nextEpsLevel hR a 1) :
    ∃ (X : Fin n→EpsilonAtom) (j : EpsilonAtom→ℕ) (g : O→O),
      StrictMono X ∧ (∀ i,p < (X i).val ∧ j (X i)=labels i) ∧
      EpsilonBandTransport R a d (nextEpsLevel hR d 1)
        (canonicalBandDiagram a (Finset.univ.image X) j) g := by
  simpa only [Finset.empty_union] using
    cofinal_finite_canonical_band_words_with_old hR ea ed ∅ (by simp) labels pb

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cofinal_finite_canonical_band_words

#print axioms LogicUnity.CrossRepo.cofinal_finite_canonical_band_words_with_old
