import LogicUnity.CrossRepo.RoadWeakBaseKpiFfm

/-!
# WEAK BASE: KT(Σ), the well-order of the codes, covering and its finite forms are true on ℕ, by soundness

`PI1` derives the five sentences (`RoadWeakBaseKpiMain`, `RoadWeakBaseKpiFfm`), and ℕ with all sets is a model of `PI1` (`pi1_nat`). So they are true on ℕ. `ktSent_nat`, `codSent_nat`, `ffmArSent_nat`, `flmArSent_nat` in older modules
say the same with other proofs; the proofs here use nothing about trees or tapes on ℕ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Kpi
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

/-- What `PI1` derives is true on ℕ. -/
theorem nat_of_pi1 {φ : Sentence} (h : Prv PI1 φ) : Tru standard φ := prv_iff.{0}.mp h standard pi1_nat

/-- KT(Σ) is true on ℕ. -/
theorem kt_true : Tru standard Uni.ktSent := nat_of_pi1 pi1_kt
/-- On ℕ the canonical codes are a well-order. -/
theorem cod_true : Tru standard Uni.codSent := nat_of_pi1 pi1_cod
/-- On ℕ covering has good pairs in each sequence of recognized tapes. -/
theorem cov_true : Tru standard Uni.covSent := nat_of_pi1 pi1_cov
/-- **The finite form of covering is true on ℕ**, with the bound 2^(k^(i+1)). -/
theorem ffm_true : Tru standard Fnf.ffmArSent := nat_of_pi1 pi1_ffm
/-- **The same with the bound k + i.** -/
theorem flm_true : Tru standard Fnl.flmArSent := nat_of_pi1 pi1_flm

#print axioms kt_true
#print axioms cod_true
#print axioms cov_true
#print axioms ffm_true
#print axioms flm_true
end LogicUnity.CrossRepo.WeakBase.Kpi
