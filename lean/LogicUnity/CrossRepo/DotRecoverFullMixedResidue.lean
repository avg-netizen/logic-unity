import LogicUnity.CrossRepo.DotRecoverFullMixedTable
import Proofs.III25.DyadicLD
namespace LogicUnity.CrossRepo.DotRecoverFullMixedResidue
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeQiComparison DotRecoverFullMixedTable
theorem merge_range (N k a b : ℕ) (A : 0<a) (AN : a≤N) (B : 0<b) (BN : b≤N) :
    0<mergeFuel N k a b ∧ mergeFuel N k a b≤N := by
  induction k generalizing a b with
  | zero => exact ⟨B,BN⟩
  | succ k IH =>
    by_cases E : a=N
    · simp [mergeFuel,E,B,BN]
    · obtain ⟨P,Q,_⟩:=value_range A AN B BN
      simpa [mergeFuel,E] using IH (value N a b) a P Q A AN

/-- The braid-to-top computation is exactly the standard
finite Laver composition residue, not a new choice of code. -/
theorem merge_eq (n k a b : ℕ) (A : 0<a) (AN : a≤2^n) (B : 0<b) (BN : b≤2^n)
    (F : 2^n-a≤k) :
    mergeFuel (2^n) k a b=prev n (value (2^n) a (value (2^n) b 1)) := by
  induction k generalizing a b with
  | zero =>
    have E : a=2^n := by omega
    subst a
    change b=prev n (value (2^n) (2^n) (value (2^n) b 1))
    obtain ⟨P,Q,_⟩:=value_range B BN Nat.one_pos Nat.one_le_two_pow
    rw [(value_source _).top P Q,prev_first ⟨B,BN⟩]
  | succ k IH =>
    by_cases E : a=2^n
    · subst a
      simp [mergeFuel]
      obtain ⟨P,Q,_⟩:=value_range B BN Nat.one_pos Nat.one_le_two_pow
      rw [(value_source _).top P Q,prev_first ⟨B,BN⟩]
    · obtain ⟨P,Q,R⟩:=value_range A AN B BN
      have G := R (lt_of_le_of_ne AN E)
      rw [mergeFuel,if_neg E,IH _ _ P Q A AN (by omega)]
      rw [←dyadic_left_distrib n A AN B BN Nat.one_pos Nat.one_le_two_pow]

theorem codeRep_range (n : ℕ) (w : Code) : 0<codeRep n w∧codeRep n w≤2^n := by
  induction w with
  | gen => exact ⟨Nat.one_pos,Nat.one_le_two_pow⟩
  | app _ _ A B => exact (value_range A.1 A.2 B.1 B.2).1 |> fun p=>⟨p,(value_range A.1 A.2 B.1 B.2).2.1⟩
  | comp _ _ A B => exact merge_range _ _ _ _ A.1 A.2 B.1 B.2

theorem codeRep_eq_residue (n : ℕ) (w : Code) : codeRep n w=residue n w := by
  induction w with
  | gen => rfl
  | app a b A B => rw [codeRep,residue,A,B]
  | comp a b A B =>
    have X := codeRep_range n a
    have Y := codeRep_range n b
    rw [codeRep,merge_eq n _ _ _ X.1 X.2 Y.1 Y.2 (Nat.sub_le ..),residue,A,B]

#print axioms merge_eq
#print axioms codeRep_eq_residue
end LogicUnity.CrossRepo.DotRecoverFullMixedResidue
