import LogicUnity.CrossRepo.RoadWeakBaseKtOrdAEnd

/-!
# WEAK BASE, separations above Kruskal's theorem for the terms of `ntSent`, from one hypothesis

* **`full_nt`**: if RCA₀ derives mgSent ⟹ ntSent, then ACA₀ with induction for all formulas derives neither ntSent ⟹ fuSent nor ntSent ⟹ ktSent.

The hypothesis is the upper side of the order type for `ntSent` (`nt-order/PROOF.md`, section 4; modules `RoadWeakBaseGamUp*`); it is not proved here. The rest is `Gts.OrdAG.tmg_none`.
"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdAG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)
set_option autoImplicit false

/-- **ACA₀ with induction for all formulas derives neither of these implications from `ntSent`**, with the hypothesis that RCA₀ derives mgSent ⟹ ntSent. -/
theorem full_nt (h : Prv RCA (Uni.mgSent ⟹ Uni.ntSent)) {ψ : Sentence} (hψ : ψ = Uni.fuSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.ntSent ⟹ ψ) := fun p =>
  tmg_none (hψ.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr e)))
    (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmg p).sound 𝔐 M) ((tmg_mp h tmg_mg).sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdAG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdAG.full_nt
