import LogicUnity.CrossRepo.RnLimitRowCode
import LogicUnity.TrackA.Phi20Limit

/-!
# Literal repeated units and their exact epsilon indices

A nonempty run of units is different from a forest of independent ordinary
wrapped unit roots. Its initial forest is retained by each next unit. This
module keeps that syntax, proves its literal E operation, and computes its
rank. At the first unit depth, n+1 repetitions have rank epsilon_n. The
next one-unit limit-row source has rank epsilon_omega.
-/

namespace LogicUnity.CrossRepo.RnLimitIterationSource

open Ordinal Order
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnLimitRowCode

/-- Keep the two ordinary wrappers used by pEp. -/
def enclose (u : U) : U := .child .nil (.child .nil u)

/-- n+1 units, all with k+1 literal limit-row leaves, sharing their initial
forest through the actual unit constructor. -/
def repeated (k n : ℕ) : U :=
  enclose (U.repUnit (n+1) .nil (leaves (k+1)))

theorem repeated_zero (k : ℕ) : repeated k 0 = source k := rfl

theorem repeated_next (k n : ℕ) :
    repeated k (n+1) =
      enclose (.unit (U.repUnit (n+1) .nil (leaves (k+1))) (leaves (k+1))) := rfl

theorem repeated_value (k n : ℕ) :
    U.t (repeated k n) =
      (ω : Ordinal) ^ ((ω : Ordinal) ^
        ((J ((k+1 : ℕ) : Ordinal))^[n+1] 0)) := by
  simp only [repeated,enclose,U.t,zero_add,U.t_repUnit,leaves_value]

theorem repeated_rank (k n : ℕ) :
    HasRankU (repeated k n)
      ((ω : Ordinal) ^ ((ω : Ordinal) ^
        ((J ((k+1 : ℕ) : Ordinal))^[n+1] 0))) := by
  rw [← repeated_value]
  exact theorem_J _

theorem repUnit_noEmpty {i l : U} (hi : NoEmptyUnit i)
    (hl : NoEmptyUnit l) (hne : l ≠ .nil) (n : ℕ) :
    NoEmptyUnit (U.repUnit n i l) := by
  induction n with
  | zero => exact hi
  | succ n ih => exact ⟨hne,ih,hl⟩

theorem repeated_noEmpty (k n : ℕ) : NoEmptyUnit (repeated k n) := by
  refine ⟨trivial,trivial,?_⟩
  exact repUnit_noEmpty (i := .nil) (l := leaves (k+1)) trivial (leaves_noEmptyUnit (k+1))
    (by simp [leaves,U.rep]) (n+1)

theorem repeated_unitCount (k n : ℕ) :
    unitCount (repeated k n) = n+1 := by
  simp [repeated,enclose,unitCount,repUnit_unitCount,leaves_unitCount]

/-- Literal E retains the preceding units and repeats the last lowered unit. -/
theorem repeated_E (k n m : ℕ) :
    U.E m (repeated k n) =
      enclose (U.repUnit (2^m)
        (U.repUnit n .nil (leaves (k+1))) (leaves k)) := rfl

theorem repeated_E_value (k n m : ℕ) :
    U.t (U.E m (repeated k n)) =
      (ω : Ordinal) ^ ((ω : Ordinal) ^
        ((J (k : Ordinal))^[2^m] ((J ((k+1 : ℕ) : Ordinal))^[n] 0))) := by
  rw [repeated_E]
  simp only [enclose,U.t,zero_add,U.t_repUnit,leaves_value]

/-- Every successor limit-row expansion is a member of the repeated-unit
family, with the exact power-of-two index. -/
theorem limitRow_E (k m : ℕ) :
    U.E m (source (k+1)) = repeated k (2^m-1) := by
  rw [source_E_succ]
  have hpos : 0 < 2^m := Nat.two_pow_pos m
  simp only [repeated,enclose,show 2^m-1+1=2^m by omega]

theorem repeated_strictMono (k : ℕ) :
    StrictMono (fun n => U.t (repeated k n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [repeated_value,repeated_value]
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (isNormal_opow one_lt_omega0).strictMono
  conv_rhs => rw [Function.iterate_succ_apply']
  exact lt_J _ _

theorem repeated_lt_next_limitRow (k n : ℕ) :
    U.t (repeated k n) < U.t (source (k+1)) := by
  rw [repeated_value,source_value]
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (isNormal_opow one_lt_omega0).strictMono
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
    J_iter_lt ((k+1 : ℕ) : Ordinal) 0 (n+1)

theorem repeated_count_separation {k l : ℕ} (hkl : k < l) (n m : ℕ) :
    U.t (repeated k n) < U.t (repeated l m) := by
  have hm := (repeated_strictMono l).monotone (Nat.zero_le m)
  rw [repeated_zero] at hm
  exact (repeated_lt_next_limitRow k n).trans_le
    ((source_rank_strictMono.monotone (show k+1≤l by omega)).trans hm)

theorem repeated_lt_iff (k n l m : ℕ) :
    U.t (repeated k n) < U.t (repeated l m) ↔
      k < l ∨ k=l ∧ n<m := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · exact iff_of_true (repeated_count_separation hkl n m) (Or.inl hkl)
  · simpa using (repeated_strictMono k).lt_iff_lt (a := n) (b := m)
  · exact iff_of_false
      (not_lt_of_ge (repeated_count_separation hlk m n).le) (by omega)

theorem J_one_iter_zero (n : ℕ) :
    (J 1)^[n+1] 0 = ε_ (n : Ordinal) := by
  induction n with
  | zero => simpa using J_one_zero
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,J_one_eps,Nat.cast_succ]

/-- The actual finite iterations of a one-leaf unit enumerate epsilon_n. -/
theorem first_repeated_value (n : ℕ) :
    U.t (repeated 0 n) = ε_ (n : Ordinal) := by
  rw [repeated_value]
  simp only [Nat.zero_add,Nat.cast_one]
  rw [J_one_iter_zero,omega0_opow_epsilon,omega0_opow_epsilon]

theorem first_repeated_rank (n : ℕ) :
    HasRankU (repeated 0 n) (ε_ (n : Ordinal)) := by
  rw [← first_repeated_value]
  exact theorem_J _

/-- Positive higher finite unit depths start at epsilon_(omega^depth).
The depth-zero initial value epsilon_0 is the separate first-repetition case. -/
theorem limitRow_value_succ (k : ℕ) :
    U.t (source (k+1)) = ε_ ((ω : Ordinal)^((k+1 : ℕ) : Ordinal)) := by
  rw [source_value,J_zero_eq _ (by
    change (2 : Ordinal) ≤ ((k+1+1 : ℕ) : Ordinal)
    exact_mod_cast (show 2≤k+1+1 by omega))]
  have heq : ((k+1+1 : ℕ) : Ordinal) = 1+((k+1 : ℕ) : Ordinal) := by
    exact_mod_cast (show k+1+1=1+(k+1) by omega)
  rw [heq,J_eps]
  simp only [zero_add,omega0_opow_epsilon]

theorem first_limitRow_value : U.t (source 1) = ε_ (ω : Ordinal) := by
  simpa using limitRow_value_succ 0

theorem first_limitRow_rank : HasRankU (source 1) (ε_ (ω : Ordinal)) := by
  rw [← first_limitRow_value]
  exact theorem_J _

theorem first_limitRow_E_rank (m : ℕ) :
    HasRankU (U.E m (source 1)) (ε_ ((2^m-1 : ℕ) : Ordinal)) := by
  rw [show (1 : ℕ)=0+1 by rfl,limitRow_E]
  exact first_repeated_rank _

theorem first_limitRow_E_value (m : ℕ) :
    U.t (U.E m (source 1)) = ε_ ((2^m-1 : ℕ) : Ordinal) := by
  rw [show (1 : ℕ)=0+1 by rfl,limitRow_E,first_repeated_value]

theorem first_repeated_cofinal :
    (⨆ m : ℕ, U.t (repeated 0 (2^(m+1)-1))) = ε_ (ω : Ordinal) := by
  simpa only [← limitRow_E,first_limitRow_value] using (source_E_facts 1).2

/-- An exact finite-index comparison for the actual E approximants. -/
theorem first_limitRow_E_lt (m n : ℕ) :
    U.t (U.E m (source 1)) < U.t (U.E n (source 1)) ↔ m<n := by
  rw [limitRow_E,limitRow_E,(repeated_strictMono 0).lt_iff_lt]
  have hm : 0 < 2^m := Nat.two_pow_pos m
  have hn : 0 < 2^n := Nat.two_pow_pos n
  have hp : StrictMono (fun i : ℕ => 2^i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hpos := Nat.two_pow_pos i
    rw [pow_succ]
    omega
  constructor
  · intro h
    exact hp.lt_iff_lt.mp (by omega)
  · intro h
    have hh : 2^m < 2^n := hp h
    omega

/-- Any finite ordinary power and leaf tail over an epsilon base remains
strictly below the next epsilon. This is the source-side cross-family bound. -/
theorem epsilon_nat_power_add_lt_succ (ζ : Ordinal.{0}) (k n : ℕ) :
    (ε_ ζ)^(k : Ordinal)+(n : Ordinal) < ε_ (ζ+1) := by
  have hadd := isPrincipal_add_omega0_opow (ε_ (ζ+1))
  rw [omega0_opow_epsilon] at hadd
  have heps : ε_ ζ < ε_ (ζ+1) := (isNormal_veblen 1).strictMono (lt_add_one ζ)
  have hmul : ∀ j : ℕ, (ε_ ζ)*(j : Ordinal) < ε_ (ζ+1) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero,mul_zero]
      exact omega0_pos.trans (omega0_lt_epsilon (ζ+1))
    | succ j ih =>
      rw [Nat.cast_succ,mul_add_one]
      exact hadd ih heps
  have hpow : (ε_ ζ)^(k : Ordinal) < ε_ (ζ+1) := by
    simpa only [opow_mul,omega0_opow_epsilon] using
      (isNormal_opow one_lt_omega0).strictMono (hmul k)
  exact hadd hpow (natCast_lt_epsilon n (ζ+1))

/-- Every ordinary-rooted finite epsilon-zero forest and finite leaf tail
lies below every positive-index repeated one-leaf unit source. -/
theorem finite_root_lt_repeated {j : ℕ} (hj : 0<j) (k n : ℕ) :
    ε₀^(k : Ordinal)+(n : Ordinal) < U.t (repeated 0 j) := by
  rw [first_repeated_value]
  have hbase := epsilon_nat_power_add_lt_succ 0 k n
  simp only [zero_add] at hbase
  exact hbase.trans_le (eps_mono (by exact_mod_cast (show 1≤j by omega)))

end LogicUnity.CrossRepo.RnLimitIterationSource
