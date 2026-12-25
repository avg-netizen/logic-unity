import LogicUnity.CrossRepo.RoadWeakBaseUnprovPax
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSen
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseGfSen
import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff
import LogicUnity.CrossRepo.RoadWeakBaseKpiFfm

/-!
# WEAK BASE: not derivable in ACA₀, derivable in Π¹₁-CA₀

**`between`**: each sentence in `principles` is not derivable in ACA₀ and is derivable in Π¹₁-CA₀ (`PI1`). In the list:

* no descent of notations: `epsSent` (below ε₀), `gamSent` (below Γ₀), `phiSent` (below φ(1,0,0,0)), `ndSent`, `codSent` (canonical codes), `stp0WOSent` (canonical tapes over every base step), `moSent` (the system M);
* cases of Kruskal's theorem: `gfSent`, `swSent`, `foSent`, `ntSent`, `ktSent`; covering: `covcSent` (canonical codes), `covSent` (recognized tapes);
* finite forms: `ftcSent`, `ftmSent`, `fndSent`, `flmArSent`, `ffmArSent`; `sSent` and `patArSent`, consistency of the coded systems S and PAT.

Nothing new is proved about the principles: the implications are those of earlier modules. `s_patAr_prv` uses that a derivation of PAT is one of S (`der_emb`).
Not claimed: that Π¹₁-CA₀ is needed for any of them; anything on systems between.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Uni Kpi
open LogicUnity.CrossRepo.WeakBase.Gtz (patArSent aPat eps_patAr_prv nd_patAr_prv)
open LogicUnity.CrossRepo.WeakBase.Gts (sSent dSno gam_s_prv)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftcSent ftmSent ftm_ftc_prv)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent ftm_fnd_iff_prv flm_ftm_prv flm_fnd_prv)
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent flmAr_patAr_prv)
open LogicUnity.CrossRepo.WeakBase.Fnf (ffmArSent ffmAr_patAr_prv)

set_option autoImplicit false

/-! Steps with derivable implications. -/
theorem imp_tr {φ ψ χ : Sentence} (h : Prv RCA (φ ⟹ ψ)) (k : Prv RCA (ψ ⟹ χ)) : Prv RCA (φ ⟹ χ) :=
  prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun a => sat_imp.mp (k.sound 𝔐 M) (sat_imp.mp (h.sound 𝔐 M) a)
theorem iff_l {φ ψ : Sentence} (h : Prv RCA (φ ⟺ ψ)) : Prv RCA (φ ⟹ ψ) := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr (sat_iff.mp (h.sound 𝔐 M)).mp
theorem iff_r {φ ψ : Sentence} (h : Prv RCA (φ ⟺ ψ)) : Prv RCA (ψ ⟹ φ) := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr (sat_iff.mp (h.sound 𝔐 M)).mpr

/-- **RCA₀ derives: if S has no derivation of the empty sequent, PAT has none.** -/
theorem s_patAr_prv : Prv RCA (sSent ⟹ patArSent) := prv_imp dSno aPat fun _ _ h ⟨d, hd, e⟩ => h ⟨d, (Gts.der_emb hd).1, (Gts.der_emb hd).2.1.trans e⟩

/-- **RCA₀ derives `patArSent` from φ, and Π¹₁-CA₀ derives φ.** -/
def Mid (φ : Sentence) : Prop := Prv RCA (φ ⟹ patArSent) ∧ Prv PI1 φ
theorem Mid.both {φ : Sentence} (h : Mid φ) : ¬ Prv ACA φ ∧ Prv PI1 φ := ⟨aca_not h.1, h.2⟩

noncomputable def principles : List Sentence :=
  [epsSent, gamSent, phiSent, ndSent, codSent, stp0WOSent, moSent, gfSent, swSent, foSent, ntSent, ktSent, covcSent, covSent,
    ftcSent, ftmSent, fndSent, flmArSent, ffmArSent, sSent, patArSent]

theorem mid_all : ∀ φ ∈ principles, Mid φ := by
  have gam : Prv RCA (gamSent ⟹ patArSent) := imp_tr gam_s_prv s_patAr_prv
  have gf : Prv RCA (gfSent ⟹ patArSent) := imp_tr (iff_l gf_nd_iff_prv) nd_patAr_prv
  have sw := imp_tr sw_gf_prv gf
  have fo := imp_tr (iff_l fo_sw_iff_prv) sw
  have cc := imp_tr covc_gf_prv gf
  have cv := imp_tr cov_covc_prv cc
  have p := pi1_gf
  have pc := pi1_mp kt_covc_prv pi1_kt
  have pf := pi1_mp covc_fo_prv pc
  have pn := pi1_mp (iff_l gf_nd_iff_prv) p
  have pm := pi1_mp flm_ftm_prv pi1_flm
  have pg := pi1_mp gf_gam_prv p
  have ps := pi1_mp gam_s_prv pg
  intro φ h
  simp only [principles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨eps_patAr_prv, pi1_mp gf_eps_prv p⟩
  · exact ⟨gam, pg⟩
  · exact ⟨imp_tr phi_gam_prv gam, pi1_mp gf_phi_prv p⟩
  · exact ⟨nd_patAr_prv, pn⟩
  · exact ⟨imp_tr (iff_r nd_cod_prv) nd_patAr_prv, pi1_cod⟩
  · exact ⟨imp_tr (iff_r nd_stp0WO_prv) nd_patAr_prv, pi1_mp gf_stp0WO_prv p⟩
  · exact ⟨imp_tr (iff_r fo_mo_iff_prv) fo, pi1_mp (iff_l fo_mo_iff_prv) pf⟩
  · exact ⟨gf, p⟩
  · exact ⟨sw, pi1_mp covc_sw_prv pc⟩
  · exact ⟨fo, pf⟩
  · exact ⟨imp_tr (iff_r cov_nt_prv) cv, pi1_mp (iff_l cov_nt_prv) pi1_cov⟩
  · exact ⟨imp_tr kt_gf_prv gf, pi1_kt⟩
  · exact ⟨cc, pc⟩
  · exact ⟨cv, pi1_cov⟩
  · exact ⟨Ftm.ftc_pat_prv, pi1_mp ftm_ftc_prv pm⟩
  · exact ⟨Ftm.ftm_pat_prv, pm⟩
  · exact ⟨imp_tr (iff_r ftm_fnd_iff_prv) Ftm.ftm_pat_prv, pi1_mp flm_fnd_prv pi1_flm⟩
  · exact ⟨flmAr_patAr_prv, pi1_flm⟩
  · exact ⟨ffmAr_patAr_prv, pi1_ffm⟩
  · exact ⟨s_patAr_prv, ps⟩
  · exact ⟨prv_iff.{0}.mpr fun _ _ => sat_imp.mpr id, pi1_mp s_patAr_prv ps⟩
/-- **Each of these sentences is not derivable in ACA₀, but in Π¹₁-CA₀.** -/
theorem between : ∀ φ ∈ principles, ¬ Prv ACA φ ∧ Prv PI1 φ := fun φ h => (mid_all φ h).both
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.between
