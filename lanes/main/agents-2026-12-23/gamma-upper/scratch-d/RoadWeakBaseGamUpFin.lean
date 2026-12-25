import LogicUnity.CrossRepo.RoadWeakBaseGamUpK2
import LogicUnity.CrossRepo.RoadWeakBaseGamUpSys
import LogicUnity.CrossRepo.RoadWeakBaseGamUpSep
import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabSys
import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabRef

/-!
# WEAK BASE, the well-order for the terms of `ntSent`: both directions over RCA₀, and the separations above it

After `nt-order/PROOF.md`. No hypothesis is left.
* **`Uni.mg_nt`**: RCA₀ ⊢ mgSent ⟹ ntSent: if no sequence in M_Γ descends, then each sequence of the terms of `ntSent` has a good pair.
* **`Uni.nt_iff_mg`**: with `nt_mg`: RCA₀ ⊢ ntSent ⟺ mgSent. **`Uni.cov_iff_mg`**: with `cov_nt_prv`: RCA₀ ⊢ covSent ⟺ mgSent, for the covering of all recognized tapes.
* **`Gts.OrdAG.full_nt'`**: ACA₀ with induction for all formulas derives neither ntSent ⟹ fuSent nor ntSent ⟹ ktSent. **`Gts.OrdAG.full_cov'`**: nor these two from covSent.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase
open RCA0 Syn
open Unprov (SOx)
set_option autoImplicit false

/-- **The sets of labels**, with values up to Γ, in each model of RCA₀. -/
@[reducible] noncomputable def Gup.Rk.theLS (𝔐 : Model.{0}) [RCA0 𝔐] : Gup.Box.LS 𝔐 := Gup.Rk.lsOf (Gup.Rk.theMp 𝔐)
/-- **RCA₀ derives: if no sequence in M_Γ descends, then Kruskal's theorem holds for the terms of `ntSent`.** -/
theorem Uni.mg_nt : Prv RCA (Uni.mgSent ⟹ Uni.ntSent) := Uni.mg_nt_of_down fun 𝔐 _ => ⟨Gup.Rk.theLS 𝔐, letI := Gup.Rk.theLS 𝔐; Gup.Box.down_all⟩
/-- **RCA₀ derives that the two are equivalent.** -/
theorem Uni.nt_iff_mg : Prv RCA (Uni.ntSent ⟺ Uni.mgSent) := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_iff.mpr ⟨sat_imp.mp (prv_iff.{0}.mp Uni.nt_mg 𝔐 M), sat_imp.mp (prv_iff.{0}.mp Uni.mg_nt 𝔐 M)⟩
/-- **RCA₀ derives: the covering principle for all recognized tapes is equivalent to "no sequence in M_Γ descends".** -/
theorem Uni.cov_iff_mg : Prv RCA (Uni.covSent ⟺ Uni.mgSent) := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_iff.mpr ((sat_iff.mp (prv_iff.{0}.mp Uni.cov_nt_prv 𝔐 M)).trans (sat_iff.mp (prv_iff.{0}.mp Uni.nt_iff_mg 𝔐 M)))

/-- **ACA₀ with induction for all formulas derives neither of these implications from `ntSent`.** -/
theorem Gts.OrdAG.full_nt' {ψ : Sentence} (hψ : ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.ntSent ⟹ ψ) := full_nt Uni.mg_nt hψ
/-- **Nor from the covering of all recognized tapes.** -/
theorem Gts.OrdAG.full_cov' {ψ : Sentence} (hψ : ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.covSent ⟹ ψ) := fun p =>
  tmg_none (hψ.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr e)))
    (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmg p).sound 𝔐 M) ((sat_iff.mp ((of_rca Uni.cov_nt_prv).sound 𝔐 M)).mpr ((tmg_mp Uni.mg_nt tmg_mg).sound 𝔐 M)))

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.mg_nt
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_iff_mg
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.cov_iff_mg
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.full_nt'
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.full_cov'
