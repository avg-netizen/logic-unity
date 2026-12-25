import LogicUnity.CrossRepo.RoadWeakBaseFinTapMap
import LogicUnity.CrossRepo.RoadWeakBaseKpiFfm

/-!
# WEAK BASE: the finite form of covering for recognized tapes is not derivable from the finite forms for terms without h and for descents of canonical codes

`flmArSent`: for each k there is n such that each sequence of n recognized tapes, the tape number i with at most k + i rows, has a tape that is covered by a later one.
* **`tape_chain`**: RCA₀ derives `flmArSent ⟹ fouSent` and `fouSent ⟹ ftmSent`.
* **`tape_sep`**: ACA₀ with induction for all formulas derives neither `ftmSent ⟹ flmArSent` nor `fndSent ⟹ flmArSent`. So the converses of `Feq.flm_ftm_prv` and `Feq.flm_fnd_prv` are not derivable. **`tape_sep_pa`**: the same for Peano arithmetic, which derives the implications.
* `tape_sep_ffm`: the same with `ffmArSent`, the bound 2^(k^(i+1)), in place of `flmArSent`.
* `tape_sep_inf`: nor does it derive `flmArSent` from `gfSent` or `ndSent`, the statements on infinite sequences.
* `tco_flm`: ACA₀ with induction for all formulas and transfinite induction along all canonical codes does not derive `flmArSent`.

Whether `fouSent ⟹ flmArSent` is derivable is not decided here.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent ar_flm ffmAr_flmAr_prv)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent)
open LogicUnity.CrossRepo.WeakBase.FinSep (fouSent fou_ftm_prv fou_tc_prv ar_fou tco_ftm sox_of_pax)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)
open LogicUnity.CrossRepo.WeakBase.Gts.SepFG (TCo tco_not sox_tco)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit (tcPi1)

set_option autoImplicit false

theorem comp {φ ψ χ : Sentence} (p : Prv RCA (φ ⟹ ψ)) (q : Prv RCA (ψ ⟹ χ)) : Prv RCA (φ ⟹ χ) :=
  prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun h => sat_imp.mp (q.sound 𝔐 M) (sat_imp.mp (p.sound 𝔐 M) h)
/-- **RCA₀ derives the finite form for terms with h from that for tapes, and the one without h from the one with h.** -/
theorem tape_chain : Prv RCA (flmArSent ⟹ fouSent) ∧ Prv RCA (fouSent ⟹ ftmSent) := ⟨flm_fou_prv, fou_ftm_prv⟩
/-- RCA₀ derives: the finite form for tapes implies that S with transfinite induction along all canonical codes derives no contradiction. -/
theorem flm_tc_prv : Prv RCA (flmArSent ⟹ tcPi1) := comp flm_fou_prv fou_tc_prv
/-- **`TCo` does not derive `flmArSent`.** -/
theorem tco_flm : ¬ Prv TCo flmArSent := tco_not flm_tc_prv
/-- What `TCo` derives gives neither finite form of covering over ACA₀ with induction for all formulas. -/
theorem sep_of {φ : Sentence} (a : Prv TCo φ) : ¬ Prv SOx (φ ⟹ flmArSent) ∧ ¬ Prv SOx (φ ⟹ ffmArSent) := by
  have key {ψ : Sentence} (h : Prv RCA (ψ ⟹ tcPi1)) : ¬ Prv SOx (φ ⟹ ψ) := fun p =>
    tco_not h (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tco p).sound 𝔐 M) (a.sound 𝔐 M))
  exact ⟨key flm_tc_prv, key (comp ffmAr_flmAr_prv flm_tc_prv)⟩
/-- **ACA₀ with induction for all formulas derives the finite form of covering for tapes neither from the finite form for the terms over c, g, f nor from the one for descents of canonical codes.** -/
theorem tape_sep : ¬ Prv SOx (ftmSent ⟹ flmArSent) ∧ ¬ Prv SOx (fndSent ⟹ flmArSent) := ⟨(sep_of tco_ftm.1).1, (sep_of tco_ftm.2).1⟩
/-- The same with the faster bound. -/
theorem tape_sep_ffm : ¬ Prv SOx (ftmSent ⟹ ffmArSent) ∧ ¬ Prv SOx (fndSent ⟹ ffmArSent) := ⟨(sep_of tco_ftm.1).2, (sep_of tco_ftm.2).2⟩
/-- Nor from Kruskal's theorem for the terms over c, g, f on infinite sequences, nor from the well-foundedness of the canonical codes. -/
theorem tape_sep_inf : ¬ Prv SOx (Uni.gfSent ⟹ flmArSent) ∧ ¬ Prv SOx (Uni.ndSent ⟹ flmArSent) := ⟨(sep_of Gts.SepFG.tco_gf.1).1, (sep_of Gts.SepFG.tco_nd).1⟩
/-- **Peano arithmetic derives the implications from tapes to terms with h and to terms without h, and not the converse of the second.** -/
theorem tape_sep_pa : Prv Unprov.PAx (flmArSent ⟹ fouSent) ∧ Prv Unprov.PAx (flmArSent ⟹ ftmSent) ∧ ¬ Prv Unprov.PAx (ftmSent ⟹ flmArSent) ∧ ¬ Prv Unprov.PAx (fndSent ⟹ flmArSent) :=
  ⟨Unprov.cons_rca flm_fou_prv (Unprov.ar_and.mpr ⟨ar_flm, ar_fou⟩), Unprov.cons_rca Feq.flm_ftm_prv (Unprov.ar_and.mpr ⟨ar_flm, Ftm.ar_ftm.1⟩),
    fun p => tape_sep.1 (sox_of_pax p), fun p => tape_sep.2 (sox_of_pax p)⟩

#print axioms tape_chain
#print axioms tape_sep
#print axioms tape_sep_ffm
#print axioms tape_sep_pa
#print axioms tape_sep_inf
#print axioms tco_flm
end LogicUnity.CrossRepo.WeakBase.FinTap
