import LogicUnity.CrossRepo.RoadWeakBaseFinCodUp
import LogicUnity.CrossRepo.RoadWeakBaseFinCodLow
import LogicUnity.CrossRepo.RoadWeakBaseFinGamFlm
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSep

/-!
# WEAK BASE: the finite form of covering for canonical codes is the finite form for descents in M_ℓ, and the finite ladder

`flcArSent`: for each k there is n such that among any n canonical codes, the code number i with at most k + i rows, an earlier one is covered by a later one.
`smlSent`: for each k there is n such that no sequence of n members of M_ℓ descends in which the member number i has at most k + i symbols.
* **`flc_iff_sml`**: RCA₀ derives `flcArSent ⟺ smlSent`.
* **`sml_fou_prv`**, `flc_fou_prv`: RCA₀ derives `smlSent ⟹ fouSent` and `flcArSent ⟹ fouSent`; `fouSent` is the finite form of Kruskal's theorem for the terms over c, g, h, f.
* **`fou_flc`**: ACA₀ with induction for all formulas does not derive `fouSent ⟹ flcArSent`; `fou_flc_inf`: nor from the infinite forms `foSent`, `moSent`, `swSent`.
* **`flc_flm`**: ACA₀ with induction for all formulas does not derive `flcArSent ⟹ flmArSent` (canonical codes to all recognized tapes), nor `flcArSent ⟹ smgSent`.
* **`ladder`**: the four finite forms `ftmSent`, `fouSent`, `flcArSent`, `flmArSent` in this order: RCA₀ derives each from the next one, and ACA₀ with induction for all formulas derives none from the one before. `ladder_pa`: the same for Peano arithmetic.
* `covc_flc_aca`: ACA₀ derives `covcSent ⟹ flcArSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent ar_flm)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.FinSep (fouSent aFou ar_fou fou_ftm_prv finite_sep sox_of_pax)
open LogicUnity.CrossRepo.WeakBase.FinTap (smlSent aSml ar_sml smgSent comp tmo_sml tmo_fou tml_sml tml_flm tml_smg sep_tml ml_sml_aca)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)
open LogicUnity.CrossRepo.WeakBase.Gts.SepHG (TMo tmo_mp sox_tmo tmo_fo)
open LogicUnity.CrossRepo.WeakBase.Gts.SepKG (TMl tml_mp)

set_option autoImplicit false

/-- **RCA₀ derives: the finite form for descents in M_ℓ implies the finite form of covering for canonical codes.** -/
theorem sml_flc_prv : Prv RCA (smlSent ⟹ flcArSent) := Uni.prv_imp aSml.df aFlc.df fun _ _ => flc_of_sml
/-- **RCA₀ derives: the finite form of covering for canonical codes is equivalent to the finite form for descents in M_ℓ.** -/
theorem flc_iff_sml : Prv RCA (flcArSent ⟺ smlSent) := prv_iff.{0}.mpr fun 𝔐 M => sat_iff.mpr ⟨sat_imp.mp (flc_sml_prv.sound 𝔐 M), sat_imp.mp (sml_flc_prv.sound 𝔐 M)⟩
/-- **RCA₀ derives: the finite form for descents in M_ℓ implies the finite form of Kruskal's theorem for the terms over c, g, h, f.** -/
theorem sml_fou_prv : Prv RCA (smlSent ⟹ fouSent) := Uni.prv_imp aSml.df aFou.df fun _ _ => fou_of_sml
theorem flc_fou_prv : Prv RCA (flcArSent ⟹ fouSent) := comp flc_sml_prv sml_fou_prv

/-! ### The separations -/

/-- `TMo` (ACA₀, induction and transfinite induction along the system behind `moSent`, for all formulas) does not derive `flcArSent`. -/
theorem tmo_flc : ¬ Prv TMo flcArSent := fun p => tmo_sml (tmo_mp flc_sml_prv p)
/-- `TMl` derives `flcArSent`. -/
theorem tml_flc : Prv TMl flcArSent := tml_mp sml_flc_prv tml_sml
/-- What `TMo` derives does not give `flcArSent` over ACA₀ with induction for all formulas. -/
theorem sep_flc {φ : Sentence} (a : Prv TMo φ) : ¬ Prv SOx (φ ⟹ flcArSent) := fun p =>
  tmo_flc (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmo p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas does not derive that the finite form for the terms over c, g, h, f implies the finite form for canonical codes.** -/
theorem fou_flc : ¬ Prv SOx (fouSent ⟹ flcArSent) := sep_flc tmo_fou
/-- Nor from the infinite forms. -/
theorem fou_flc_inf : ¬ Prv SOx (Uni.foSent ⟹ flcArSent) ∧ ¬ Prv SOx (Uni.moSent ⟹ flcArSent) ∧ ¬ Prv SOx (Uni.swSent ⟹ flcArSent) :=
  ⟨sep_flc tmo_fo.1, sep_flc Gts.SepHG.tmo_mo, sep_flc tmo_fo.2⟩
/-- **ACA₀ with induction for all formulas does not derive that the finite form for canonical codes implies the one for all recognized tapes**, nor the one for descents in M_Γ. -/
theorem flc_flm : ¬ Prv SOx (flcArSent ⟹ flmArSent) ∧ ¬ Prv SOx (flcArSent ⟹ smgSent) := ⟨sep_tml tml_flc tml_flm, sep_tml tml_flc tml_smg⟩
/-- **ACA₀ derives the finite form for canonical codes from the infinite one.** -/
theorem covc_flc_aca : Prv ACA (Uni.covcSent ⟹ flcArSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  have r : Mod 𝔐 RCA := rca_iff.mpr (aca_iff.mp m).1
  exact sat_imp.mpr fun h => sat_imp.mp (sml_flc_prv.sound 𝔐 r) (sat_imp.mp (ml_sml_aca.sound 𝔐 m) (sat_imp.mp (Uni.covc_ml.sound 𝔐 r) h))

/-! ### The ladder -/

/-- **The finite ladder**: terms over c, g, f; terms over c, g, h, f; canonical codes; all recognized tapes. RCA₀ derives each from the next one, and ACA₀ with induction for all formulas derives none from the one before. -/
theorem ladder :
    (Prv RCA (fouSent ⟹ ftmSent) ∧ ¬ Prv SOx (ftmSent ⟹ fouSent)) ∧ (Prv RCA (flcArSent ⟹ fouSent) ∧ ¬ Prv SOx (fouSent ⟹ flcArSent)) ∧ (Prv RCA (flmArSent ⟹ flcArSent) ∧ ¬ Prv SOx (flcArSent ⟹ flmArSent)) :=
  ⟨⟨fou_ftm_prv, finite_sep.1⟩, ⟨flc_fou_prv, fou_flc⟩, ⟨flm_flc_prv, flc_flm.1⟩⟩
/-- **The same for Peano arithmetic.** -/
theorem ladder_pa :
    (Prv Unprov.PAx (fouSent ⟹ ftmSent) ∧ ¬ Prv Unprov.PAx (ftmSent ⟹ fouSent)) ∧ (Prv Unprov.PAx (flcArSent ⟹ fouSent) ∧ ¬ Prv Unprov.PAx (fouSent ⟹ flcArSent)) ∧
      (Prv Unprov.PAx (flmArSent ⟹ flcArSent) ∧ ¬ Prv Unprov.PAx (flcArSent ⟹ flmArSent)) :=
  ⟨⟨Unprov.cons_rca fou_ftm_prv (Unprov.ar_and.mpr ⟨ar_fou, Ftm.ar_ftm.1⟩), fun p => finite_sep.1 (sox_of_pax p)⟩,
    ⟨Unprov.cons_rca flc_fou_prv (Unprov.ar_and.mpr ⟨ar_flc, ar_fou⟩), fun p => fou_flc (sox_of_pax p)⟩,
    ⟨Unprov.cons_rca flm_flc_prv (Unprov.ar_and.mpr ⟨ar_flm, ar_flc⟩), fun p => flc_flm.1 (sox_of_pax p)⟩⟩
/-- Peano arithmetic derives both directions between `flcArSent` and `smlSent`. -/
theorem flc_sml_pa : Prv Unprov.PAx (flcArSent ⟹ smlSent) ∧ Prv Unprov.PAx (smlSent ⟹ flcArSent) :=
  ⟨Unprov.cons_rca flc_sml_prv (Unprov.ar_and.mpr ⟨ar_flc, ar_sml⟩), Unprov.cons_rca sml_flc_prv (Unprov.ar_and.mpr ⟨ar_sml, ar_flc⟩)⟩
end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_iff_sml
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.sml_fou_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.covc_flc_aca
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.fou_flc_inf
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_flm
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.ladder
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.ladder_pa
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_sml_pa
