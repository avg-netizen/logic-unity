import LogicUnity.CrossRepo.BOPathSeriesLarge

/-!
# How much one primitive recursive output name covers

The chosen root is closed under all the transfinite symbols whose
positions are bounded by the preceding stage. Coefficients and final
arguments may be arbitrarily close to the chosen root.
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

noncomputable def lvCap (i j : ℕ) := lvPos (lvCode i j)
noncomputable def lvAxis (i j : ℕ) := lvHeights (common lvTapes i j+1)

theorem lv_sandwich (i j : ℕ) :
    (lvPos i < lvAxis i j ∧ lvPos j < lvAxis i j) ∧ lvAxis i j < lvCap i j := by
  have t := lv_chain.common_below i j
  have s := lv_chain.strict (Nat.lt_succ_self (common lvTapes i j))
  simp only [lvCap,lvCode,lvPos,lv_chain.exact_pos,reserve,lv_chain.root_val]
  exact ⟨⟨t.1.trans_lt s,t.2.trans_lt s⟩,lv_chain.strict (Nat.lt_succ_self _)⟩

theorem lv_fix (i j : ℕ) : FixAll (lvAxis i j) omegaPower (lvCap i j) := by
  have y : 0<lvAxis i j := zero_le.trans_lt (lv_sandwich i j).1.1
  rw [←first_mem power_normal power_positive,←standard_level y zero_lt_one]
  have u := next_spec (level_normal base_step.normal eps_range (lvAxis i j) 1) (lvAxis i j)
  simp only [lvCap,lvCode,lvPos,lv_chain.exact_pos,reserve,lv_chain.root_val]
  rw [lvHeights,axis_next]
  exact u.1.2

theorem lv_symbol (d : Dec K) (p : ∀ a∈K,a.1<lvAxis i j)
    (l : ∀ a∈K,a.2<lvCap i j) (w : x<lvCap i j) :
    TransfiniteVeblenCodeSem.V omegaPower K x < lvCap i j :=
  ((V_normal power_normal power_positive K).strictMono w).trans_eq
    (absorb K power_normal power_positive d p l (lv_fix i j))

theorem lv_veblen (p : a<lvCap i j) (l : b≤lvCap i j) : veblen a b ≤ lvCap i j := by
  have h := lv_fix i j
  have t := h.2 0 (zero_le.trans_lt (lv_sandwich i j).1.1)
  have u := (TransfiniteVeblenCodeSem.sec_fix 0 power_normal power_positive p
    (show lvCap i j ∈ Set.range (level 0 omegaPower (lvCap i j)) from ⟨0,t⟩)).1
  rw [TransfiniteVeblenCodeFinite.sec_zero_eq power_normal power_positive] at u
  exact ((isNormal_veblen a).monotone l).trans_eq u

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_sandwich
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_fix
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_symbol
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_veblen
