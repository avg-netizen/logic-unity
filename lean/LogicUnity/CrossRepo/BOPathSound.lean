import LogicUnity.CrossRepo.BOPathRanked

/-!
# Semantics without any restriction on cuts

Truth is defined by structural recursion on infinitary formulas.
This separates the logical step from accessibility of the height.
A false conclusion forces a false premise even at an arbitrary cut.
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
open Classical

namespace Semantics

def truth (v : ℕ → Prop) : IFormula → Prop
  | .atom n => v n
  | .negAtom n => ¬ v n
  | .conj f => ∀ n, truth v (f n)
  | .disj f => ∃ n, truth v (f n)

theorem neg (v : ℕ → Prop) (A : IFormula) : truth v A.neg ↔ ¬ truth v A := by
  induction A with
  | atom n => rfl
  | negAtom n => simp [IFormula.neg,truth]
  | conj f ih => simp only [IFormula.neg,truth,ih,not_forall]
  | disj f ih => simp only [IFormula.neg,truth,ih,not_exists]

def sat (v : ℕ → Prop) (Γ : Sequent) := ∃ A ∈ Γ, truth v A

theorem inserted (v : ℕ → Prop) {Γ : Sequent} {A : IFormula} (h : ¬sat v Γ)
    (t : sat v (insert A Γ)) : truth v A := by
  obtain ⟨B,m,w⟩ := t
  rcases Finset.mem_insert.mp m with rfl|u
  · exact w
  exact (h ⟨B,u,w⟩).elim

theorem rule (v : ℕ → Prop) {Γ : Sequent} {P : Set Sequent} {cuts : Set IFormula}
    (h : CInfRule cuts P Γ) (p : ∀ Δ ∈ P, sat v Δ) : sat v Γ := by
  by_contra bad
  apply bad
  cases h with
  | ax n l r =>
    by_cases a : v n
    · exact ⟨_,l,a⟩
    exact ⟨_,r,a⟩
  | disj f i m =>
    exact ⟨_,m,i,inserted v bad (p _ (Set.mem_singleton _))⟩
  | conj f m =>
    exact ⟨_,m,fun i => inserted v bad (p _ ⟨i,Set.mem_univ _,rfl⟩)⟩
  | wait => exact p _ (Set.mem_singleton _)
  | cut A _ =>
    have t := inserted v bad (p _ (Set.mem_insert _ _))
    have u := inserted v bad (p _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact ((neg v A).mp t u).elim

theorem sound {W : Type*} {r : W → W → Prop} {w : W} {Γ : Sequent}
    {cuts : Set IFormula} (v : ℕ → Prop) (a : Acc r w)
    (h : (Γ,w) ∈ PseudoderivableSet (RankedProd (CInf cuts) r)) : sat v Γ := by
  induction a generalizing Γ with
  | intro w _ ih =>
    rw [← phi_pseudoderivableSet] at h
    obtain ⟨Q,⟨P,t,e,l⟩,d⟩ := h
    apply rule v (show CInfRule cuts P Γ from t)
    intro Δ m
    rw [← e] at m
    obtain ⟨⟨Δ',z⟩,j,u⟩ := m
    change Δ' = Δ at u
    subst Δ'
    exact ih z (l _ j) (d j)

theorem sound_codes {c : Code} {Γ : Sequent} {cuts : Set IFormula}
    (h : (Γ,c) ∈ PseudoderivableSet (onCodes (CInf cuts))) (v : ℕ → Prop) :
    sat v Γ := sound v (Code.wf.apply c) h

end Semantics


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.neg
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.rule
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.sound
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.sound_codes
