import LogicUnity.CrossRepo.BOPathSeriesOrbit

/-!
# One output index for every finite sequence of bounded transfinite cut reductions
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

def ClosedStages (f : ℕ → O) :=
  ∀ ⦃n : ℕ⦄ ⦃a b : O⦄, a ≤ f n → b ≤ f (n+2) → veblen a b ≤ f (n+2)

noncomputable def bands (ξ : O) (r : List O) : O := r.foldl (fun q y=>q+ω^y) ξ

theorem Chain.reserve_room (h : Chain p f) (t : ClosedStages f)
    (l : ρ ≤ h.val j) (m : a ≤ h.val (reserve p i j)) :
    veblen ρ a ≤ h.val (reserve p i j) := by
  rw [reserve,h.root_val] at m ⊢
  exact t (l.trans (h.common_below i j).2) m

theorem Chain.initial_room (h : Chain p f) (i j : ℕ) : h.val i ≤ h.val (reserve p i j) := by
  rw [reserve,h.root_val]
  exact (h.common_below i j).1.trans (h.strict.monotone (by omega))

theorem Chain.transfinite (h : Chain p f) (t : ClosedStages f)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt (ξ+ω^(h.val j)))))) :
    Derivable (ranked p (CInf (SigmaAt ξ))) (Γ,reserve p i j) :=
  h.veblen_cut (h.reserve_room t le_rfl (h.initial_room i j)) d

theorem Chain.free (h : Chain p f) (t : ClosedStages f)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt (h.val j))))) :
    Derivable (ranked p (CInf ∅)) (Γ,reserve p i j) := by
  rw [←sigmaAt_zero_eq_empty]
  exact h.transfinite t (h.relax (by rw [zero_add];exact right_le_opow _ one_lt_omega0) d)

theorem Chain.run (h : Chain p f) (t : ClosedStages f) {r : List O}
    (l : ∀ y∈r, y ≤ h.val j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt (bands ξ r))))) :
    Derivable (ranked p (CInf (SigmaAt ξ))) (Γ,reserve p i j) := by
  induction r generalizing ξ with
  | nil =>
    change (Γ,i) ∈ PseudoderivableSet (ranked p (CInf (SigmaAt ξ))) at d
    have a : Derivable (CInfOrd (SigmaAt ξ)) (Γ,h.val i) := (h.pseudo _ _ _).mp d
    obtain ⟨P,k,s⟩ := Notation.ranked_step.mp a
    refine (h.proof _ _ _).mpr (Notation.ranked_step.mpr ⟨P,k,fun x m=>?_⟩)
    obtain ⟨y,v,b⟩ := s x m
    exact ⟨y,v.trans_le (h.initial_room i j),b⟩
  | cons y r ih =>
    have a := ih (ξ:=ξ+ω^y) (fun z m=>l z (by simp [m])) d
    exact h.veblen_cut (h.reserve_room t (l y (by simp)) le_rfl)
      ((h.pseudo _ _ _).mpr ((h.proof _ _ _).mp a))


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.reserve_room
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.initial_room
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.transfinite
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.free
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.run
