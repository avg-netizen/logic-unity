import LogicUnity.CrossRepo.BOPathSeriesDouble

/-!
# Two stages above a pair of names in the same primitive recursive order
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}
open CarlsonRankedBetaCalculus Ordinal
variable {p : ℕ → Pat} {f : ℕ → O} {ξ ρ : O} {Γ : Sequent}

def common (p : ℕ → Pat) (i j : ℕ) := max (origin p i) (origin p j)

def reserve (p : ℕ → Pat) (i j : ℕ) := rootNumber p (common p i j+2)

theorem Chain.reserve_pr (h : Chain p f) : Primrec₂ (reserve p) := by
  have a : Primrec (origin p) := fst.comp (Primrec.unpair.comp h.select_pr)
  have b : Primrec (rootNumber p) := h.index_pr.comp (Primrec₂.natPair.comp Primrec.id (const 0))
  exact (b.comp (nat_add.comp (nat_max.comp (a.comp fst) (a.comp snd)) (const 2))).to₂

theorem Chain.common_below (h : Chain p f) (i j : ℕ) :
    h.val i ≤ f (common p i j) ∧ h.val j ≤ f (common p i j) :=
  ⟨(h.bound (h.rep i).1).trans (h.strict.monotone (le_max_left _ _)),
   (h.bound (h.rep j).1).trans (h.strict.monotone (le_max_right _ _))⟩

theorem Chain.reserve_le (h : Chain p f) (i j : ℕ) :
    let m := max i j
    let k := m*m+m+2
    reserve p i j ≤ k*k+k := by
  have u (a : ℕ) (l : a ≤ max i j) : origin p a ≤ baseCode (max i j) :=
    (Nat.unpair_left_le _).trans ((h.bounds a).2.trans (baseCode_mono.monotone l))
  have v : common p i j ≤ baseCode (max i j) :=
    max_le (u i (le_max_left _ _)) (u j (le_max_right _ _))
  rw [baseCode_eq] at v
  have d := (h.bounds (rootNumber p (common p i j+2))).1
  rw [h.root_sel] at d
  exact (d.trans (baseCode_mono.monotone (Nat.add_le_add_right v 2))).trans_eq (baseCode_eq _)

theorem Chain.relax (h : Chain p f) (l : ξ ≤ ρ)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt ξ)))) :
    (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt ρ))) := by
  have aux : ∀ t, Derivable (CInfOrd (SigmaAt ξ)) t → Derivable (CInfOrd (SigmaAt ρ)) t := by
    intro t ht
    induction ht with
    | step hR _ ih =>
      obtain ⟨P,hP,e,g⟩ := hR
      exact .step ⟨P,CInfHierarchy.mono l hP,e,g⟩ ih
  exact (h.pseudo _ _ _).mpr (aux _ ((h.pseudo _ _ _).mp d))

theorem Chain.veblen_cut (h : Chain p f) (l : veblen ρ (h.val i) ≤ h.val j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt (ξ+ω^ρ))))) :
    Derivable (ranked p (CInf (SigmaAt ξ))) (Γ,j) := by
  have a : Derivable (CInfOrd (SigmaAt (ξ+ω^ρ))) (Γ,h.val i) := (h.pseudo _ _ _).mp d
  obtain ⟨P,k,s⟩ := Notation.ranked_step.mp (cut_elimination_veblen ξ ρ _ _ a)
  refine (h.proof _ _ _).mpr (Notation.ranked_step.mpr ⟨P,k,fun x m=>?_⟩)
  obtain ⟨y,r,b⟩ := s x m
  exact ⟨y,r.trans_le l,b⟩


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.reserve_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.common_below
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.reserve_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.relax
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.veblen_cut
