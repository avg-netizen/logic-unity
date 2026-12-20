import LogicUnity.CrossRepo.BOPathRanked
import LogicUnity.CrossRepo.BOPathVeblen

/-!
# Cut elimination at BO heights

The formula bound and derivation height can both be arbitrary BO codes.
The theorem gives the exact Veblen height as a unique code.
The exact output uses the order isomorphism, not an executable translator.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open CarlsonRankedBetaCalculus

def proves (ξ : O) (Γ : Sequent) (c : Code) :=
  (Γ,c) ∈ PseudoderivableSet (onCodes (CInf (SigmaAt ξ)))

theorem proves_iff {ξ : O} {Γ : Sequent} {c : Code} :
    proves ξ Γ c ↔ Derivable (CInfOrd (SigmaAt ξ)) (Γ,c.val) :=
  pseudo_iff _ _ _

theorem cut_mono {ξ η : O} {Γ : Sequent} {c : Code} (l : ξ ≤ η)
    (h : proves ξ Γ c) : proves η Γ c := by
  have aux : ∀ p, Derivable (CInfOrd (SigmaAt ξ)) p →
      Derivable (CInfOrd (SigmaAt η)) p := by
    intro p hp
    induction hp with
    | step hR _ ih =>
      obtain ⟨P,hP,e,f⟩ := hR
      exact .step ⟨P,CInfHierarchy.mono l hP,e,f⟩ ih
  exact proves_iff.mpr (aux _ (proves_iff.mp h))

theorem eliminate {ξ : O} {Γ : Sequent} {c : Code} (d : Code)
    (h : proves (ξ + (ω : O) ^ d.val) Γ c) :
    ∃! e : Code, e.val = veblen d.val c.val ∧ proves ξ Γ e := by
  obtain ⟨e,t⟩ := Code.onto (veblen_lt d.below c.below)
  refine ⟨e,⟨t,proves_iff.mpr ?_⟩,fun z r => Code.injective (r.1.trans t.symm)⟩
  rw [t]
  exact cut_elimination_veblen ξ d.val c.val Γ (proves_iff.mp h)

theorem cut_free {Γ : Sequent} {c d : Code} (h : proves d.val Γ c) :
    ∃! e : Code, e.val = veblen d.val c.val ∧
      Derivable (onCodes (CInf ∅)) (Γ,e) := by
  have t : proves (0 + (ω : O) ^ d.val) Γ c := by
    rw [zero_add]
    exact cut_mono (right_le_opow _ one_lt_omega0) h
  have r := eliminate d t
  simp only [proves,sigmaAt_zero_eq_empty,pseudo,DerivableSet,Set.mem_setOf_eq] at r
  exact r

theorem consistent (ξ : O) (c : Code) : ¬ proves ξ ∅ c :=
  fun h => cinf_consistent ξ c.val (proves_iff.mp h)


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.proves_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.cut_mono
#print axioms LogicUnity.CrossRepo.BOPath.Notation.eliminate
#print axioms LogicUnity.CrossRepo.BOPath.Notation.cut_free
#print axioms LogicUnity.CrossRepo.BOPath.Notation.consistent
