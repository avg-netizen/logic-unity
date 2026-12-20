import LogicUnity.CrossRepo.BOPathSeriesCapacity

/-!
# A height bound independent of the depth of the cut expression

Arbitrary nested coefficients and arguments are allowed. The positions
in a transfinite symbol stay below the intermediate stage.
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
open Above.Product RawTransientClosure
open Alexander313.Carlson (coreBound)
open Ordinal
variable {U V : Pat} {T : ℕ → Pat} {F : O → O}
open CarlsonRankedBetaCalculus

open TransfiniteVeblenCodeSem (Entry Dec V_normal absorb FixAll Diag)
variable {ξ ρ : O} {Γ : Sequent} {K : List Entry}

inductive Expression (i j : ℕ) : O → Prop
  | small {x : O} : x<lvAxis i j → Expression i j x
  | add {x y : O} : Expression i j x → Expression i j y → Expression i j (x+y)
  | mul {x y : O} : Expression i j x → Expression i j y → Expression i j (x*y)
  | exp {x y : O} : Expression i j x → Expression i j y → Expression i j (x^y)
  | symbol {K : List Entry} {x : O} : Dec K → (∀ a∈K, a.1<lvAxis i j) → (∀ a∈K, Expression i j a.2) →
      Expression i j x → Expression i j (TransfiniteVeblenCodeSem.V omegaPower K x)

theorem Expression.left (i j : ℕ) : Expression i j (lvPos i) :=
  .small (lv_sandwich i j).1.1

theorem Expression.right (i j : ℕ) : Expression i j (lvPos j) :=
  .small (lv_sandwich i j).1.2

theorem Expression.bound (h : Expression i j x) : x<lvCap i j := by
  have u : (ω:O)^lvCap i j=lvCap i j := (lv_fix i j).1
  have a : IsPrincipal (· + ·) (lvCap i j) := u ▸ isPrincipal_add_omega0_opow (lvCap i j)
  have m : IsPrincipal (· * ·) (lvCap i j) := by
    have q := isPrincipal_mul_omega0_opow_opow (lvCap i j)
    rwa [u,u] at q
  induction h with
  | small p => exact p.trans (lv_sandwich i j).2
  | add _ _ p q => exact a p q
  | mul _ _ p q => exact m p q
  | @exp x y _ _ p q =>
    refine (opow_le_opow_left y (right_le_opow x one_lt_omega0)).trans_lt ?_
    rw [←opow_mul]
    exact ((isNormal_opow one_lt_omega0).strictMono (m p q)).trans_eq u
  | symbol k w _ _ p q => exact lv_symbol k w p q

theorem lv_below (l : ρ<lvCap i j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked lvTapes (CInf (SigmaAt ρ)))) :
    Derivable (ranked lvTapes (CInf ∅)) (Γ,lvCode i j) := by
  rw [←sigmaAt_zero_eq_empty]
  apply lv_chain.veblen_cut (ρ:=ρ)
  · have t := (lv_sandwich i j).1.1.trans (lv_sandwich i j).2
    simpa only [lvCap,lvPos,lv_chain.exact_pos] using lv_veblen l t.le

  exact lv_chain.relax (by rw [zero_add];exact right_le_opow _ one_lt_omega0) d

theorem lv_expression (l : Expression i j ρ)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked lvTapes (CInf (SigmaAt ρ)))) :
    Derivable (ranked lvTapes (CInf ∅)) (Γ,lvCode i j) := lv_below l.bound d

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Expression.left
#print axioms LogicUnity.CrossRepo.BOPath.Series.Expression.right
#print axioms LogicUnity.CrossRepo.BOPath.Series.Expression.bound
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_below
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_expression
