import LogicUnity.CrossRepo.RnNuSamples

/-!
# The least canonical value above the sibling supremum

In every pure two-row presentation, σ = sup B(n) has
lh(σ) = V(S_ω) = σ·(ω+1) + ω + 1. No numerical evaluation of σ is required.
-/

namespace LogicUnity.CrossRepo.RnNu

open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact (ConstAbove iso_of_zeroC)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh rows1_trans laws)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnLimitIterationCode (iterationSup value_lt_iterationSup)
open LogicUnity.CrossRepo.RnSigmaOmegaBound
open LogicUnity.CrossRepo.RnWilkenLandmarksSibling (value_pair_lh value_le_of_pair)
open scoped Ordinal

variable {rows : Rows}
local notation "S" => iterationSup
local notation "C" => iterationSup * ω
local notation "T" => iterationSup * ω + iterationSup
local notation "B" => RnLimitRowCode.value


open Proofs.N61 (canonicalRange)

theorem reachOmega (hR : presents (· ≤ 2) false rows) : rows 1 C (T + ω) := by
  apply RnKappaIndex.rows1_closed hR (le_self_add.trans le_self_add)
  intro z hz
  obtain ⟨d,hd,he⟩ := (lt_add_iff_of_isSuccLimit isSuccLimit_omega0).1 hz
  obtain ⟨n,rfl⟩ := lt_omega0.1 hd
  exact ⟨_,he,(add_lt_add_iff_left _).2 hd,reachFinite hR n⟩

/-- No proper row-two pair can end at the end of an ω-tail. -/
theorem noIncomingOmega (hR : presents (· ≤ 2) false rows) (b : Ord)
    {d : Ord} (l : d < b + ω) : ¬ rows 2 d (b+ω) := by
  intro r
  have l' : d + 1 < b + ω := by
    rw [← Order.succ_eq_add_one]
    exact (isSuccLimit_add b isSuccLimit_omega0).succ_lt l
  obtain ⟨x,y,hx,hxy,hy,h⟩ := exists_rowOne_pair_above_of_rowTwo hR (lt_add_one d) l'
    (rows1_between hR le_self_add l'.le (rows2_rows1 hR r)) r (lt_add_pos b omega0_pos)
  have xlt := hxy.trans hy
  obtain ⟨z,hz,e⟩ := (RnDepthTwo.lt_add_cases xlt).resolve_left hx.not_gt
  obtain ⟨n,rfl⟩ := lt_omega0.1 hz
  cases n with
  | zero => simp at e; exact hx.ne e.symm
  | succ n =>
    rw [Nat.cast_succ,← add_assoc] at e
    rw [e] at hxy h
    exact not_rows1_succ hR hxy h

theorem omegaStep (hR : presents (· ≤ 2) false rows) (b : Ord) :
    rows 1 (b+ω) (b+ω+1) :=
  (RnWilken313.successor_iff hR _).2 ⟨isSuccLimit_add b isSuccLimit_omega0,
    fun _ l p => (noIncomingOmega hR b l p).elim⟩

theorem lastReach (hR : presents (· ≤ 2) false rows) : rows 1 C (T + ω + 1) :=
  rows1_trans hR (reachOmega hR) (omegaStep hR _)

theorem top (hR : presents (· ≤ 2) false rows) :
    RealizesSOmega rows ![C, T, T + ω, T + ω + 1] :=
  sCover (lt_add_pos _ (pos hR)) (lt_add_pos _ omega0_pos) (lt_add_one _)
    (last_pair hR) (lastReach hR) (omegaStep hR _)

/-- The least canonical value above σ is exactly the four-point S_ω value. -/
theorem next (hR : presents (· ≤ 2) false rows) :
    IsLh (rows 1) S sOmegaValue ∧
      IsLeast {w | w ∈ canonicalRange 2 ∧ S < w} sOmegaValue ∧
      sOmegaValue = S * (ω + 1) + ω + 1 := by
  obtain ⟨_,v,h,l⟩ := RnKappaIndex.iterationSup_next_value hR
  have mv : v ≤ sOmegaValue := l.2 ⟨⟨sOmegaCode,sOmegaCode_pattern,rfl⟩,
    iterationSup_lt_sOmegaValue hR⟩
  have hi : sOmegaValue ≤ T + ω + 1 := sOmegaValue_le hR (top hR)
  have lo : T + ω + 1 ≤ v := h.2 (rows1_trans hR (toC hR) (lastReach hR))
  obtain rfl := le_antisymm mv (hi.trans lo)
  rw [mul_add_one]
  exact ⟨h,l,le_antisymm hi lo⟩

theorem sOmega_eq (hR : presents (· ≤ 2) false rows) :
    sOmegaValue = S * (ω + 1) + ω + 1 := (next hR).2.2

theorem sOmega_numerical_of_sigma (hs : S = ε_ (ω ^ ω)) :
    sOmegaValue = ε_ (ω ^ ω) * (ω+1) + ω + 1 := by
  rw [sOmega_eq RnWilken313.presents_rows,hs]

theorem sOmega_lower :
    ε_ (ω ^ ω) * (ω+1) + ω + 1 ≤ sOmegaValue := by
  have hR := RnWilken313.presents_rows
  rw [sOmega_eq hR]
  exact add_le_add (add_le_add (mul_le_mul_left
    (RnSigmaOmegaOmega.epsilon_omega_omega_le_sigma hR) _) le_rfl) le_rfl

end LogicUnity.CrossRepo.RnNu

#print axioms LogicUnity.CrossRepo.RnNu.omegaStep
#print axioms LogicUnity.CrossRepo.RnNu.lastReach
#print axioms LogicUnity.CrossRepo.RnNu.top
#print axioms LogicUnity.CrossRepo.RnNu.next
#print axioms LogicUnity.CrossRepo.RnNu.sOmega_eq
#print axioms LogicUnity.CrossRepo.RnNu.sOmega_numerical_of_sigma
#print axioms LogicUnity.CrossRepo.RnNu.sOmega_lower
