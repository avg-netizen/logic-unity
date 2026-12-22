import LogicUnity.CrossRepo.LineagesBench

/-!
# Every recursive call uses only codes from the bounded table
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
variable {N : ℕ} {α : Type} [Primcodable α]
set_option maxHeartbeats 1500000

variable {f g h : ℕ → Bool}

theorem bounded_exists {j : ℕ} (p : ∀ i < j, f i = g i) : existsB j f = existsB j g := by
  apply Bool.eq_iff_iff.mpr
  rw [existsB_spec,existsB_spec]
  exact exists_congr fun i => and_congr_right fun a => by rw [p i a]

theorem bounded_all {j : ℕ} (p : ∀ i < j, f i = g i) : forallB j f = forallB j g := by
  apply Bool.eq_iff_iff.mpr
  rw [forallB_spec,forallB_spec]
  exact forall_congr' fun i => forall_congr' fun a => by rw [p i a]

theorem cut_local (B : Small N c) (p : ∀ x, Small N x → f x = g x) :
    cutBool f h c = cutBool g h c := by
  unfold cutBool
  apply bounded_exists
  intro i a
  rw [p _ (small_interval _ _ ((Nat.le_of_lt_succ a).trans B.1))]

theorem prefix_local (B : Small N c) (p : ∀ x, Small N x → f x = g x) (m : ℕ) :
    prefixFitTable f c m = prefixFitTable g c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixFitTable,prefixFitTable,ih]
    apply List.map_congr_left
    intro j v
    have z := (Nat.le_of_lt_succ (List.mem_range.mp v)).trans B.1
    simp only [prefixFitStep]
    split
    · rfl
    apply bounded_exists
    intro i _
    rw [p _ (small_interval _ _ ((Nat.sub_le j i).trans z))]

theorem restart_local (B : Small N c) (p : ∀ x, Small N x → f x = g x) :
    restartBelowLimit f c = restartBelowLimit g c := by
  unfold restartBelowLimit prefixFitLookup
  rw [prefix_local B p]

theorem bench_local (B : Small N c) (p : ∀ x, Small N x → f x = g x) :
    benchmarkCheck h f c n = benchmarkCheck h g c n := by
  unfold benchmarkCheck
  apply bounded_exists
  intro i _
  unfold benchmarkStep
  rw [p _ (B.suffix i)]

theorem compare_local {t v : ℕ × ℕ → Bool} (C : Small N c) (D : Small N j)
    (p : ∀ x y, Small N x → Small N y → t (x,y) = v (x,y)) :
    cycleCompare h t c j = cycleCompare h v c j := by
  unfold cycleCompare
  apply bounded_all
  intro n _
  apply bounded_all
  intro s _
  dsimp only
  have e (x) (u : Small N x) : localTest h t (suffixCode 3 j s) x =
      localTest h v (suffixCode 3 j s) x := by
    unfold localTest
    rw [p _ _ u (D.suffix s)]
  rw [bench_local D e,bench_local C e]

#print axioms cut_local
#print axioms restart_local
#print axioms compare_local

end
end LogicUnity.CrossRepo.Lineages
