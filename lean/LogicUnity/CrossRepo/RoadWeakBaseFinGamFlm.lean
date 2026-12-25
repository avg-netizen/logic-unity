import LogicUnity.CrossRepo.RoadWeakBaseFinGamEnd
import LogicUnity.CrossRepo.RoadWeakBaseFinGamHtQ
import LogicUnity.CrossRepo.RoadWeakBaseFinNmLab

/-!
# WEAK BASE: the finite form of covering for recognized tapes is the finite form for descents in M_Γ

For `finite-tapes-exact`. No hypothesis is left.
* `Hts.bw`: the bound for one quotient of a name, in every model of RCA₀.
* **`flm_iff_smg`**: RCA₀ ⊢ flmArSent ⟺ smgSent. `smg_flm_prv`: the direction from smgSent; the other one is `flm_smg_prv`.

`flmArSent`: for each k there is an n so that among any n recognized tapes, the i-th with at most k + i rows, an earlier one is covered by a later one (`Cov`). `smgSent`: for each k there is an n so that no descending sequence in M_Γ has n members, the i-th with at most k + i symbols.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)

set_option autoImplicit false

theorem Hts.bw (𝔐 : Model.{0}) [RCA0 𝔐] : Hts.Bw (𝔐 := 𝔐) (2 * 128 + 8) := by
  letI := Gup.Rk.theLS 𝔐
  exact fun t W h o m => Hts.hw_qq Hts.fn_ml (fun b L hb hL m => Hts.ml_quo hb hL m) h o m
/-- **RCA₀ derives `flmArSent ⟺ smgSent`.** -/
theorem flm_iff_smg : Prv RCA (flmArSent ⟺ smgSent) := Hts.smg_flm_of_bw fun 𝔐 _ => ⟨_, Hts.bw 𝔐⟩
/-- **RCA₀ derives `smgSent ⟹ flmArSent`**: if the slow descents in M_Γ are bounded, then the slow bad sequences of recognized tapes are. -/
theorem smg_flm_prv : Prv RCA (smgSent ⟹ flmArSent) := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr (sat_iff.mp (prv_iff.{0}.mp flm_iff_smg 𝔐 M)).mpr

end LogicUnity.CrossRepo.WeakBase.FinTap
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_iff_smg
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.smg_flm_prv
