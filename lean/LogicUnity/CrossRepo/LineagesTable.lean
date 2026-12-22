import LogicUnity.CrossRepo.LineagesCycles

/-!
# Lineages' numerical prefix tables work for any attained hard wall

This is the table induction of N61 PureRestartTable and PureRestartEffective
with the general cut lemma. No additional parameters enter the algorithms.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

namespace Cycle

variable (T : Cycle R b)
include T

theorem lookup {fit : ℕ→Bool} (hFit : FirstFitSpec R b fit)
    {c : ℕ} (hc : pattern 3 c) :
    ∀ n j, j≤size c → (prefixFitLookup fit c n j=true ↔
      j=0 ∨ canonicalValue 3 (intervalCode 3 c 0 j)<restartWidth b*(n : Ord)) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [prefixFitLookup,prefixFitTable,range_map_lookup _ _ (Nat.lt_succ_of_le hj)]
    simp
  | succ n ih =>
    intro j hj
    rw [prefixFitLookup,prefixFitTable,range_map_lookup _ _ (Nat.lt_succ_of_le hj)]
    by_cases hj0 : j=0
    · simp [prefixFitStep,hj0]
    rw [prefixFitStep,if_neg hj0,existsB_spec,or_iff_right hj0,restart_successor_cut,Order.lt_succ_iff]
    have hp : pattern 3 (intervalCode 3 c 0 j) := intervalCode_pattern hc (Nat.pos_of_ne_zero hj0) (by omega)
    rw [T.benchmark hp n,intervalCode_size]
    apply exists_congr
    intro s
    by_cases hs : s≤j
    · simp only [Nat.lt_succ_iff,hs,true_and,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
        safeCutBool_spec,prefix_of_intervalCode hs,suffix_of_prefixCode hs]
      rw [show (prefixFitTable fit c n).getD s false=prefixFitLookup fit c n s from rfl,ih s (hs.trans hj)]
      constructor
      · rintro ⟨⟨hS,hP⟩,hL⟩
        refine ⟨hS,fun h0 => hP.resolve_left h0.ne',fun hsr => ?_⟩
        have hl := hL.resolve_left hsr.ne
        have hp' : pattern 3 (intervalCode 3 c s (j-s)) := intervalCode_pattern hc (by omega) (by omega)
        exact (firstArenaFit_iff_value_le T.H hp' b).mp ((hFit _ hp').mp hl)
      · rintro ⟨hS,hP,hL⟩
        refine ⟨⟨hS,?_⟩,?_⟩
        · by_cases he : s=0
          · exact Or.inl he
          · exact Or.inr (hP (Nat.pos_of_ne_zero he))
        · rcases hs.lt_or_eq with hsr|rfl
          · have hp' : pattern 3 (intervalCode 3 c s (j-s)) := intervalCode_pattern hc (by omega) (by omega)
            exact Or.inr ((hFit _ hp').mpr ((firstArenaFit_iff_value_le T.H hp' b).mpr (hL hsr)))
          · exact Or.inl rfl
    · simp [hs]

theorem check {δ : Ord}
    {fit allow : ℕ→Bool} (hFit : FirstFitSpec R b fit)
    (hAllow : ∀ c, pattern 3 c → (allow c=true ↔ canonicalValue 3 c≤δ))
    {c : ℕ} (hc : pattern 3 c) (n : ℕ) :
    benchmarkCheck fit allow c n=true ↔ canonicalValue 3 c≤restartWidth b*(n : Ord)+δ := by
  rw [benchmarkCheck,existsB_spec,T.benchmark hc n]
  apply exists_congr
  intro s
  by_cases hs : s≤size c
  · simp only [Nat.lt_succ_iff,hs,true_and,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      benchmarkStep,safeCutBool_spec,T.lookup hFit hc _ _ hs]
    constructor
    · rintro ⟨⟨hS,hP⟩,hT⟩
      exact ⟨hS,fun hp => hP.resolve_left hp.ne',fun ht =>
        (hAllow _ (suffixCode_pattern hc ht)).mp (hT.resolve_left ht.ne)⟩
    · rintro ⟨hS,hP,hT⟩
      refine ⟨⟨hS,?_⟩,?_⟩
      · by_cases h0 : s=0
        · exact Or.inl h0
        · exact Or.inr (hP (Nat.pos_of_ne_zero h0))
      · rcases hs.lt_or_eq with ht|rfl
        · exact Or.inr ((hAllow _ (suffixCode_pattern hc ht)).mpr (hT ht))
        · exact Or.inl rfl
  · simp [hs]


theorem recognizes {fit : ℕ → Bool} (B : FirstFitSpec R b fit) (P : pattern 3 c) :
    restartBelowLimit fit c = true ↔ canonicalValue 3 c < restartLimit b := by
  unfold restartBelowLimit
  rw [T.lookup B P _ _ le_rfl,or_iff_right P.1.ne',T.budget P,canonicalValue_full_interval P]

end Cycle

#print axioms Cycle.lookup
#print axioms Cycle.check
#print axioms Cycle.recognizes

end
end LogicUnity.CrossRepo.Lineages
