import LogicUnity.CrossRepo.RoadWeakBaseKpiCap
import LogicUnity.CrossRepo.RoadWeakBaseKpiMain
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE: covering and its finite form as sentences

* **`cov_ffm_aca : Prv ACA (covSent ⟹ ffmArSent)`**: ACA₀ derives that the covering principle for infinite sequences of recognized tapes implies the finite form with the bound 2^(k^(i+1)) on the number of rows.
* `cov_flm_aca`, `pi1_flm`: the same with the bound k + i (`flmArSent`).
* **`kt_ffm_aca : Prv ACA (ktSent ⟹ ffmArSent)`**; **`pi1_ffm : Prv PI1 ffmArSent`**.
Nothing is said on whether less than ACA₀, or less than Π¹₁-CA₀, is enough.
-/

namespace LogicUnity.CrossRepo.WeakBase.Kpi
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 Fnf

set_option autoImplicit false

/-- **ACA₀ derives: covering for infinite sequences implies the finite form.** -/
theorem cov_ffm_aca : Prv ACA (Uni.covSent ⟹ ffmArSent) := prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mpr fun h => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact (tru_ffmArSent 𝔐).mpr fun k => ffm_of_cov A ((Uni.tru_covSent 𝔐).mp h) (B := fun i => pw (1 + 1) (pw k (i + 1))) (by rdd [fn_pw.app2])
/-- **ACA₀ derives: KT(Σ) implies the finite form of covering.** -/
theorem kt_ffm_aca : Prv ACA (Uni.ktSent ⟹ ffmArSent) := prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mpr fun h =>
  sat_imp.mp (prv_iff.{0}.mp cov_ffm_aca 𝔐 m) (sat_imp.mp (prv_iff.{0}.mp Uni.kt_cov_prv 𝔐 fun χ c => m χ (.inl c)) h)
/-- **Π¹₁-CA₀ derives the finite form of covering.** -/
theorem pi1_ffm : Prv PI1 ffmArSent := prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mp (prv_iff.{0}.mp cov_ffm_aca 𝔐 (pi1_aca m)) (prv_iff.{0}.mp pi1_cov 𝔐 m)
/-- The same with at most k + i rows in the member number i. -/
theorem cov_flm_aca : Prv ACA (Uni.covSent ⟹ Fnl.flmArSent) := prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mpr fun h => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact (Fnl.tru_flmArSent 𝔐).mpr fun k => ffm_of_cov A ((Uni.tru_covSent 𝔐).mp h) (B := fun i => k + i) (by rdd)
theorem pi1_flm : Prv PI1 Fnl.flmArSent := prv_iff.{0}.mpr fun 𝔐 m => sat_imp.mp (prv_iff.{0}.mp cov_flm_aca 𝔐 (pi1_aca m)) (prv_iff.{0}.mp pi1_cov 𝔐 m)

#print axioms cov_flm_aca
#print axioms pi1_flm
#print axioms cov_ffm_aca
#print axioms kt_ffm_aca
#print axioms pi1_ffm
end LogicUnity.CrossRepo.WeakBase.Kpi
