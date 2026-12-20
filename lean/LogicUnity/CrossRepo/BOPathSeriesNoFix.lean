import LogicUnity.CrossRepo.BOPathSeriesExpressions

/-!
# The intermediate stage is not fixed at its own position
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

theorem lvCap_eq (i j : ℕ) :
    lvCap i j = nextOf (level (lvAxis i j) omegaPower 1) (lvAxis i j) := by
  rw [←standard_level (zero_le.trans_lt (lv_sandwich i j).1.1) zero_lt_one,lvCap,lvPos,
    lv_chain.exact_pos,lvCode,reserve,lv_chain.root_val,lvHeights,axis_next]
  rfl

theorem axis_unfixed (n : ℕ) : ¬FixAll (lvHeights (n+1)) omegaPower (lvHeights (n+1)) := by
  let a := lvHeights n
  let b := lvHeights (n+1)
  have p : 0<a := (zero_lt_one.trans strong).trans_le (lv_chain.strict.monotone (Nat.zero_le n))
  have l : a<b := lv_chain.strict (Nat.lt_succ_self n)
  have w : b=nextOf (level a omegaPower 1) a := by
    rw [←standard_level p zero_lt_one]
    exact axis_next _ _ _
  intro f
  have u : (ω:O)^b=b := f.1
  have q : level a omegaPower 1 b=b :=
    (TransfiniteVeblenCodeSem.sec_fix a power_normal power_positive
      (one_lt_omega0.trans_le (epsilon_ge u)) (a:=b) (z:=b) ⟨0,f.2 a l⟩).1
  have j := TransfiniteVeblenCodeSem.sec_normal a power_normal power_positive 1
  exact lt_irrefl b (w.trans_lt
    (((next_spec j a).2 ⟨(lt_add_one a).trans_le j.strictMono.le_apply,_,rfl⟩).trans_lt
      ((j.strictMono ((eps_limit u).add_one_lt l)).trans_eq q)))

theorem lv_no_fix (p : lvAxis i j≤x) (l : x<lvCap i j) : ¬FixAll (lvAxis i j) omegaPower x := by
  rcases p.eq_or_lt with e|r
  · subst x
    exact axis_unfixed _
  intro t
  rw [lvCap_eq] at l
  exact l.not_ge ((next_spec (TransfiniteVeblenCodeSem.sec_normal _ power_normal power_positive 1) _).2
    ⟨r,(first_mem power_normal power_positive).mpr t⟩)

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.lvCap_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.axis_unfixed
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_no_fix
