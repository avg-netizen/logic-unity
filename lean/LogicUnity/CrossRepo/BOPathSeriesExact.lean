import LogicUnity.CrossRepo.BOPathSeriesNoFix

/-!
# The expressions give the full interval below the bound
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

theorem split_power (p : 0<x) (e : (ω:O)^x≠x) :
    ∃ (y : O) (n : ℕ) (r : O), y<x ∧ r<x ∧ (ω:O)^y*n+r=x := by
  let y := log ω x
  obtain ⟨n,g⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
  have r := mod_lt x (opow_pos y omega0_pos).ne'
  have z : (ω:O)^y*n+x%ω^y=x := by rw [←g];exact div_add_mod x _
  have m : y<x := by
    refine lt_of_le_of_ne (log_le_self ω x) fun t=>e ?_
    have w : (ω:O)^y≤x := opow_log_le_self _ p.ne'
    rw [t] at w
    exact le_antisymm w (right_le_opow _ one_lt_omega0)
  exact ⟨y,n,_,m,r.trans_le (opow_log_le_self _ p.ne'),z⟩

theorem expression_iff : Expression i j x ↔ x<lvCap i j := by
  refine ⟨Expression.bound,?_⟩
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro h
    rcases lt_or_ge x (lvAxis i j) with l|l
    · exact .small l
    have u : (ω:O)<lvAxis i j :=
      (omega0_lt_epsilon 0).trans (core_large.trans_le (lv_chain.strict.monotone (Nat.zero_le _)))
    have p := omega0_pos.trans (u.trans_le l)
    by_cases e : (ω:O)^x=x
    · obtain ⟨K,y,d,f,c,s,v⟩ := TransfiniteVeblenCodeSurj.exists_nf _ power_normal power_positive x
        ⟨_,e⟩ (lv_no_fix l h)
      rw [←v]
      exact .symbol d f (fun a t=>ih _ (c a t).2 ((c a t).2.trans h)) (ih _ s (s.trans h))
    obtain ⟨y,n,r,m,q,z⟩ := split_power p e
    rw [←z]
    exact .add (.mul (.exp (.small u) (ih _ m (m.trans h))) (.small ((natCast_lt_omega0 n).trans u)))
      (ih _ q (q.trans h))

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.split_power
#print axioms LogicUnity.CrossRepo.BOPath.Series.expression_iff
