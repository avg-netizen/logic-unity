import LogicUnity.CrossRepo.RnLimitRowCode
import LogicUnity.CrossRepo.RnCrossBlockSource

/-!
# A cross-family rank reversal for two fixed target rules

The limit-row sibling family and the fully saturated cross-block chain family
each have correct internal rank comparisons. Their chosen encodings cannot
both be restrictions of one monotone rank calibration. The ordinary-rooted
two-unit source has rank epsilon_0 squared, strictly below the first extra
limit-row source. Its six-point chain code, however, contains the four-point
limit-row code as an initial positive subdiagram and has a strictly later top.

The obstruction compares these two specified encoders. It does not decide
which target assignment must change in a compatible full correspondence.
-/

namespace LogicUnity.CrossRepo.RnLimitRowCompatibility

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnLimitRowCode
open Proofs.N61

theorem epsilon_sq_le_Jzero_twice :
    ε₀ ^ (2 : Ord) ≤ (J 0)^[2] ε₀ := by
  have hz : J 0 ε₀ = ε₀ * 2 := by
    rw [J_zero,omega0_opow_epsilon,show (2 : Ord) = 1+1 by norm_num,mul_add_one,mul_one]
  change ε₀ ^ (2 : Ord) ≤ J 0 (J 0 ε₀)
  rw [hz,J_zero,opow_mul,omega0_opow_epsilon]
  exact le_add_self

/-- A source bound from the actual J iteration; no epsilon enumeration
formula for J(2,0) is assumed. -/
theorem epsilon_sq_lt_Jtwo_zero : ε₀ ^ (2 : Ord) < J 2 0 := by
  have hfirst : ε₀ ^ (2 : Ord) < J 1 ε₀ :=
    epsilon_sq_le_Jzero_twice.trans_lt (by simpa using J_iter_lt 0 ε₀ 2)
  have heq : J 1 ε₀ = (J 1)^[2] 0 := by
    change J 1 ε₀ = J 1 (J 1 0)
    rw [J_one_zero]
  have htwo : (1 : Ord) + 1 = 2 := by norm_num
  exact (hfirst.trans_eq heq).trans (by simpa only [htwo] using J_iter_lt 1 0 2)

theorem rooted_two_rank :
    U.t (RnCrossBlockSource.rootedSource [0,0] 0) = ε₀ ^ (2 : Ord) := by
  rw [RnCrossBlockSource.rootedSource_value,RnCrossBlockSource.rootedKeyValue_power]
  simp

theorem rooted_two_rank_lt_limit_one :
    U.t (RnCrossBlockSource.rootedSource [0,0] 0) < U.t (source 1) := by
  rw [rooted_two_rank,source_value]
  change ε₀ ^ (2 : Ord) < (ω : Ord) ^ ((ω : Ord) ^ J 2 0)
  exact epsilon_sq_lt_Jtwo_zero.trans_le
    ((right_le_opow (J 2 0) one_lt_omega0).trans
      (right_le_opow ((ω : Ord) ^ J 2 0) one_lt_omega0))

/-- Numerical inclusion of the four-point source-placement diagram in the
six-point two-unit first-row chain. -/
def intoTwoChain (i : Fin (diagram 1).n) : Fin (3*2+0) :=
  ⟨i.val,by
    have hi := i.isLt
    change i.val < 4 at hi
    change i.val < 6
    omega⟩

theorem cov_prefix_of_two_chain {rows : Rows} {f : Fin (3*2+0) → Ord}
    (hf : RnCrossBlockComparison.Realizes rows 2 0 f) :
    Cov rows (diagram 1) (f ∘ intoTwoChain) := by
  refine ⟨fun i j hij => hf.1 hij,?_⟩
  intro r hr i j hij
  rcases hr with rfl | rfl
  · apply hf.2.1
    change first i.val j.val at hij
    change RnCrossBlockCode.first 2 i.val j.val
    refine ⟨hij.1,Or.inr ?_⟩
    have hj := j.isLt
    change j.val < 4 at hj
    omega
  · apply hf.2.2
    change second i.val j.val at hij
    change RnCompositionalCode.second 2 i.val j.val
    rcases hij with heq | ⟨hi,hj⟩
    · exact Or.inl heq
    · simp [RnCompositionalCode.second,hi,hj]

/-- The target order is reversed before any numerical pair calibration. -/
theorem limit_one_value_lt_two_chain {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    value 1 < RnCrossBlockCode.value 2 0 := by
  obtain ⟨f,hf,hft⟩ :=
    RnCrossBlockComparison.value_attained hR (show 0 < 3*2+0 by decide)
  have hle := value_le hR (cov_prefix_of_two_chain hf)
  have hlast : intoTwoChain (top 1) <
      RnCrossBlockComparison.top 2 0 (by decide) := by decide
  exact hle.trans_lt ((hf.1 hlast).trans_eq hft)

theorem rank_value_order_reversal {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    U.t (RnCrossBlockSource.rootedSource [0,0] 0) < U.t (source 1) ∧
      canonicalValue 2 (siblingCode 1) <
        canonicalValue 2 (RnCrossBlockCode.chainCode 2 0) :=
  ⟨rooted_two_rank_lt_limit_one,limit_one_value_lt_two_chain hR⟩

/-- No monotone ordinal calibration can respect both fixed assignments. -/
theorem no_monotone_joint_calibration {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    ¬ ∃ H : Ord → Ord, Monotone H ∧
      H (U.t (RnCrossBlockSource.rootedSource [0,0] 0)) =
        canonicalValue 2 (RnCrossBlockCode.chainCode 2 0) ∧
      H (U.t (source 1)) = canonicalValue 2 (siblingCode 1) := by
  rintro ⟨H,hH,hroot,hlimit⟩
  have hle := hH rooted_two_rank_lt_limit_one.le
  rw [hroot,hlimit] at hle
  exact (limit_one_value_lt_two_chain hR).not_ge hle

end LogicUnity.CrossRepo.RnLimitRowCompatibility

#print axioms LogicUnity.CrossRepo.RnLimitRowCompatibility.rank_value_order_reversal
#print axioms LogicUnity.CrossRepo.RnLimitRowCompatibility.no_monotone_joint_calibration
