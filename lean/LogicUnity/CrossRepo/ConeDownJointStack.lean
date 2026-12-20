import LogicUnity.CrossRepo.ConeDownJointHull

/-!
# The single-operator stack of plain Buchholz collapses

At each level the hull uses exactly the functions of the original N-cardinal
hierarchy. Above the top of the stack the argument is unchanged.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
noncomputable def nestN (N k : ℕ) (x : O) : O :=
  if h : k < N then psiN N k (nestN N (k + 1) x) else x
termination_by N - k

theorem nestN_of_lt {N k : ℕ} (h : k < N) (x : O) :
    nestN N k x = psiN N k (nestN N (k + 1) x) := by
  rw [nestN, dif_pos h]

theorem nestN_of_ge {N k : ℕ} (h : N ≤ k) (x : O) :
    nestN N k x = x := by
  rw [nestN, dif_neg (not_lt.mpr h)]

theorem genHull_natMul_baseN {N k : ℕ} {b : O} (hb : (0 : O) < b) :
    ∀ m : ℕ, GenHull ([baseN N]) (fsN N k) b (baseN N * (m : O))
  | 0 => by simpa using GenHull.old hb
  | m + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact .add (genHull_natMul_baseN hb m) (.c (by simp))

theorem genHull_nestN {N k : ℕ} {b x : O}
    (hx : GenHull ([baseN N]) (fsN N k) b x) :
    ∀ j : ℕ, k < j → GenHull ([baseN N]) (fsN N k) b (nestN N j x) := by
  intro j
  induction hdiff : N - j using Nat.strong_induction_on generalizing j with
  | h m ihm =>
    intro hkj
    by_cases hjN : j < N
    · rw [nestN_of_lt hjN]
      exact .app (psiN_mem_fsN hkj hjN) (ihm (N - (j + 1)) (by omega) (j + 1) rfl (by omega))
    · rw [nestN_of_ge (not_lt.mp hjN)]
      exact hx


theorem nestN_mono (N k : ℕ) : Monotone (nestN N k) := by
  intro u v l
  induction hdiff : N-k using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hk : k < N
    · rw [nestN_of_lt hk,nestN_of_lt hk]
      exact psiN_mono _ _ (ih (N-(k+1)) (by omega) (k+1) rfl)
    · rw [nestN_of_ge (not_lt.mp hk),nestN_of_ge (not_lt.mp hk)]
      exact l

theorem nestN_bounds (hk : k < N) (x : O) :
    baseN k < nestN N k x ∧ nestN N k x < ΩN (k+1) ∧ E (nestN N k x) := by
  rw [nestN_of_lt hk]
  exact ⟨(psiN_spec ..).1,(psiN_spec ..).2.1,psiN_E ..⟩

theorem nestN_lt_of_hull (l : x < y)
    (h : ∀ j, k ≤ j → j < N → GenHull [baseN N] (fsN N j) (nestN N j y) x) :
    nestN N k x < nestN N k y := by
  induction hdiff : N-k using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hk : k < N
    · have g := genHull_nestN (h k le_rfl hk) (k+1) (Nat.lt_succ_self k)
      rw [nestN_of_lt hk] at g
      rw [nestN_of_lt hk,nestN_of_lt hk]
      exact psiN_lt_of_hull (ih (N-(k+1)) (by omega) (k:=k+1)
        (fun j r => h j (by omega)) rfl) g
    · rw [nestN_of_ge (not_lt.mp hk),nestN_of_ge (not_lt.mp hk)]
      exact l


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.nestN_of_lt
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.nestN_of_ge
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.genHull_natMul_baseN
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.genHull_nestN
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.nestN_mono
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.nestN_bounds
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.nestN_lt_of_hull

