import LogicUnity.CrossRepo.RoadCrossRootPlainArithProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal
open Ordinal
#print axioms arithResults
#print axioms entry_iff
#print axioms narrow_iff
/-- h_ω(n) = n + 2^(n+1), read off the plain relation. -/
example (n : ℕ) : Hardy (ω : Ordinal.{0}) n (n+2^(n+1)) := by
  have h := hardy_run (1:CNam).mulW n
  rwa [CNam.ord_mulW,CNam.ord_one,one_mul,CNam.hardy_omega] at h
/-- ω[n] = 2^(n+1), from `SeqFormulas` with e = 0. -/
example (n : ℕ) : Entry (ω : Ordinal.{0}) n ((2^(n+1) : ℕ) : Ordinal.{0}) := by
  have h := arithResults.2.2.1.2.2.2.1.1 0 n (by rw [zero_add,opow_one]; exact omega_low)
  rwa [zero_add,opow_one,opow_zero,one_mul] at h
/-- The classes of the statements are not empty: OrdW has tapes of the ranks ε₀ and C. -/
example : ∃ P Q, OrdW P ∧ OrdW Q ∧ PlainRank P ε₀ ∧ PlainRank Q C := by
  obtain ⟨P,Q,a,b,c,d,_⟩ := arithResults.2.2.2.2.1.2.2.1
  exact ⟨P,Q,a,b,c,d⟩
#check @arithResults
