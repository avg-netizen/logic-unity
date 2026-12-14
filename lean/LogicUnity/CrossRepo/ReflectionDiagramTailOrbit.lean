import LogicUnity.CrossRepo.ReflectionDiagramOrbit

/-! A long enough common tail makes the map overlap its source.
The orbit points then have one ordinal displacement throughout. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open Ordinal

/-- This only checks the overlap criterion. It does not supply the
elementary tail map or the small gap between its two cuts. -/
theorem finiteOrbit_of_translated_tail {u v τ ξ : Ordinal.{0}} {B : ℕ}
    (gap : v = u+ξ) (ξpos : 0 < ξ) (room : ξ * (B : Ordinal) < τ)
    (f : Map Fact (u+τ) (v+τ) true)
    (fixed : ∀ x : Point (u+τ), x.val < u → (f.fn x).val = x.val)
    (translate : ∀ i : Ordinal, ∀ h : u+i ≤ u+τ, (f.fn ⟨u+i,h⟩).val = v+i) :
    Nonempty (FiniteOrbit (fun n : ℕ => u+ξ*(n : Ordinal)) B) := by
  have mono : StrictMono (fun n : ℕ => u+ξ*(n : Ordinal)) := by
    intro i j ij
    exact (isNormal_add_right u).strictMono
      ((isNormal_mul_right ξpos).strictMono (by exact_mod_cast ij))
  refine ⟨⟨u+τ,v+τ,f,fun i j ij _ => mono ij,?_,?_,?_⟩⟩
  · intro i hi
    apply (isNormal_add_right u).strictMono
    exact ((isNormal_mul_right ξpos).monotone (by exact_mod_cast hi)).trans_lt room
  · intro x hx
    apply fixed
    simpa using hx
  · intro i _ h
    rw [translate, gap,add_assoc]
    have swap : (1 : Ordinal) + (i : Ordinal) = ((i+1 : ℕ) : Ordinal) := by
      rw [← Nat.cast_one,← Nat.cast_add,Nat.add_comm]
    calc
      u + (ξ + ξ * (i : Ordinal)) = u + (ξ * 1 + ξ * (i : Ordinal)) := by simp
      _ = u + ξ*((1 : Ordinal) + (i : Ordinal)) := by rw [mul_add]
      _ = u + ξ*((i+1 : ℕ) : Ordinal) := by rw [swap]

/-- An additive-principal common tail longer than the gap supplies
every finite orbit at once. Finding the hypothesized map in ZFC
is the unresolved step. -/
theorem general_i1_of_translated_principal_tail {u v τ ξ : Ordinal.{0}}
    (gap : v = u+ξ) (ξpos : 0 < ξ) (overlap : ξ < τ)
    (principal : ∀ {a b : Ordinal}, a < τ → b < τ → a+b < τ)
    (f : Map Fact (u+τ) (v+τ) true)
    (fixed : ∀ x : Point (u+τ), x.val < u → (f.fn x).val = x.val)
    (translate : ∀ i : Ordinal, ∀ h : u+i ≤ u+τ, (f.fn ⟨u+i,h⟩).val = v+i) :
    ∀ P : LogicUnity.TrackA.Raw.Pat, RawBLPWellFormed.Valid P → RawMacroLeaves.Ranked P := by
  have small : ∀ n : ℕ, ξ * (n : Ordinal) < τ := by
    intro n
    induction n with
    | zero => simpa using ξpos.trans overlap
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      exact principal ih overlap
  intro P valid
  obtain ⟨O⟩ := finiteOrbit_of_translated_tail gap ξpos (small (P.length+1)) f fixed translate
  exact ranked_of_finite_orbit valid O

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.finiteOrbit_of_translated_tail

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.general_i1_of_translated_principal_tail
