import LogicUnity.CrossRepo.RoadWeakBaseFinTapUp
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSep
import LogicUnity.CrossRepo.RoadWeakBaseFinTapPad
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize
import LogicUnity.CrossRepo.RoadWeakBaseSepHGMain
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

/-!
# WEAK BASE: the finite form for descents in M_ℓ, and what it gives for the finite form of covering

* **`smlSent`**: for each k there is n such that no sequence of n members of M_ℓ descends in which the member number i has at most k + i symbols. A sentence without a set variable (`ar_sml`).
* **`sml_tc_prv`**: RCA₀ derives `smlSent ⟹ Gts.SepH.Pit.tcPi1`, "S with transfinite induction along the system M, for all formulas, derives no contradiction".
* `tmo_fou`: `TMo` (ACA₀, induction and transfinite induction along M for all formulas) derives `fouSent`. `tmo_sml`: it does not derive `smlSent`.
* **`fou_sml`**: ACA₀ with induction for all formulas does not derive `fouSent ⟹ smlSent`.
* **`sml_of_flm`**: in every model of RCA₀, `Fnl.Flm` implies `Sml`: M_ℓ goes into the terms in `Nt` (`Qn`), the tapes of these terms have at most 2^(k'^(i+1)) rows (`rows_Qn`), and `pad_slow`. **`flm_sml_prv`**: RCA₀ derives `flmArSent ⟹ smlSent`.
* **`flm_sep`**: ACA₀ with induction for all formulas does not derive `fouSent ⟹ flmArSent`. With `flm_fou_prv`: the finite form of covering for all recognized tapes is above the finite form of Kruskal's theorem for the terms over c, g, h, f, and not derivable from it. The same for `ffmArSent`, for Peano arithmetic (`flm_sep_pa`), and from the infinite forms `foSent`, `moSent`, `swSent` (`flm_sep_inf`).

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls Lx LStep lx_iff sig_lx ell)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz qs_ne lz_ne sy_s0 lz_zero Sml)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)
open LogicUnity.CrossRepo.WeakBase.Gts.SepHG (TMo tmo_not tmo_mp tmo_fo sox_tmo)
open LogicUnity.CrossRepo.WeakBase.Gts.SepH.Pit (tcPi1 tru_tcPi1)
open LogicUnity.CrossRepo.WeakBase.FinSep (fouSent fo_fou_aca)
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The sentence -/

noncomputable section
open Classical in
def aLx : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Lx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => LStep R k x) (by unfold LStep ell; afr [AfF.mv, AfF.tm, AfF.op, AfF.ato, AfO.app2 Feq.Num.dST, AfO.app2 Feq.Num.dcE]) (fun _ _ _ x => x) (fun _ _ _ x => x + 1) (fun _ _ => .var 1) (fun _ _ => .add (.var 1) (.const _)) (fun _ _ => sig_lx) (fun _ _ _ _ => lx_iff) fun 𝔐 _ R R' k x h => by
    have g {q y : 𝔐.N} (hq : q ≤ 1) (l : y < x) : R q y ↔ R' q y := h q y l (hq.trans le_add_self) (l.le.trans le_self_add)
    have z : (0 : 𝔐.N) ≤ 1 := _root_.zero_le
    by_cases e : x = 0
    · simp [LStep, e]
    · rw [LStep, LStep, g z (t1_lt e), g z (t2_lt e), g le_rfl (t3_lt e), g z (ato_lt e), g le_rfl (tl_lt e)]
def aMl : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Ml (v 0 : 𝔐.N) :=
  (Af.ap2 (P := fun 𝔐 _ k x => Lx k x) aLx .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Lx, one_ne.symm]
open Classical in
def aQl : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => pair (qs (v 0 : 𝔐.N)) (lz (v 0)) :=
  .reco (F := fun _ _ u => pair (qs u) (lz u)) (fun _ _ G u => pair (if u = 0 then 1 + 1 else hd u + 1 + fst (G (t1 u)) + fst (G (t2 u)) + snd (G (t3 u))) (if u = 0 then 1 else 1 + fst (G (ato u)) + 1 + snd (G (tl u))))
    (by afr [AfF.ato]) (fun _ _ => by rdd [fn_qs.app1, fn_lz.app1])
    (fun _ _ u => by
      by_cases e : u = 0
      · rw [if_pos e, if_pos e, e, sy_s0, lz_zero, one_add_one_eq_two]
      · rw [if_neg e, if_neg e, fst_pair, fst_pair, snd_pair, fst_pair, snd_pair, ← qs_ne e, ← lz_ne e])
    fun _ _ G G' u h => by
      by_cases e : u = 0
      · simp only [if_pos e]
      · rw [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e), h _ (ato_lt e), h _ (tl_lt e)]
def aQs : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => qs (v 0 : 𝔐.N) := aQl.fst.cast fun _ _ _ _ => fst_pair _ _
def aMlLt : Af (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by afr [AfO.app2 Feq.Num.dcE]
def aSml : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Sml 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ml (ent s i) ∧ qs (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Ml (ent s i) ∧ qs (ent s i) ≤ v 0 + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Ml (ent s i) ∧ qs (ent s i) ≤ v 1 + i) → ∃ i, i + 1 < v 0 ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Ml (ent (v 0) i) ∧ qs (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Ml U) aMl (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => qs U) aQs (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0))))))
          (.ex (R := fun 𝔐 _ v i _ => i + 1 < v 1 ∧ cE (ent (v 0) (i + 1)) (ent (v 0) i) ≠ .lt)
            (.and (.ltF (.add (.var 0) .one) (.var 2)) (.not (.ap2 (P := fun _ _ U V => cE U V = .lt) aMlLt (.ent (.var 1) (.add (.var 0) .one)) (.ent (.var 1) (.var 0)))))))))
/-- **The finite form for descents in M_ℓ**, with at most k + i symbols for the member number i, as a sentence without a set variable. -/
def smlSent : Sentence := aSml.φ
theorem ar_sml : Gtz.Ar smlSent = true := aSml.ar
/-- **What `smlSent` says in a model of RCA₀.** -/
theorem tru_smlSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 smlSent ↔ Sml 𝔐 := aSml.df.tru_iff 𝔐
end

/-! ### Its strength -/

/-- **RCA₀ derives: the finite form for descents in M_ℓ implies that S with transfinite induction along M derives no contradiction.** -/
theorem sml_tc_prv : Prv RCA (smlSent ⟹ tcPi1) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_tcPi1 𝔐).mpr (Ftp.Tib.sep_con ((tru_smlSent 𝔐).mp h))
/-- **`TMo` does not derive `smlSent`.** -/
theorem tmo_sml : ¬ Prv TMo smlSent := tmo_not sml_tc_prv
/-- **`TMo` derives `fouSent`.** -/
theorem tmo_fou : Prv TMo fouSent := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_imp.mp (fo_fou_aca.sound 𝔐 fun χ r => M χ (sox_tmo (.inl r))) (tmo_fo.1.sound 𝔐 M)
/-- **ACA₀ with induction for all formulas does not derive `fouSent ⟹ smlSent`.** -/
theorem fou_sml : ¬ Prv SOx (fouSent ⟹ smlSent) := fun p =>
  tmo_sml (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmo p).sound 𝔐 M) (tmo_fou.sound 𝔐 M))

/-! ### From covering to M_ℓ -/

/-- **The finite form of covering for recognized tapes implies the finite form for descents in M_ℓ**, in every model of RCA₀. -/
theorem sml_of_flm {𝔐 : Model.{0}} [RCA0 𝔐] (w : Fnl.Flm 𝔐) : Sml 𝔐 := fun k => by
  obtain ⟨k', hk⟩ := rows_Qn k
  obtain ⟨n, hn⟩ := pad_slow w k'
  refine ⟨n, fun s hs => ?_⟩
  by_contra bad
  push Not at bad
  obtain ⟨i, j, l, l', e⟩ := hn (fun i => Qn (ent s i)) (by rdd [fn_Qn.app1]) fun i l => ⟨Qn_nt _, hk _ _ (hs i l).2⟩
  refine Qn_refl (hs i (l.trans l')).1 (hs j l').1 e ?_
  obtain ⟨d, rfl⟩ := exists_add_of_le ((succ_le _ _).mpr l)
  have down (m : 𝔐.N) : i + 1 + m < n → cE (ent s (i + 1 + m)) (ent s i) = .lt := by
    refine strong1 (R := fun m => i + 1 + m < n → cE (ent s (i + 1 + m)) (ent s i) = .lt) (by odd [OFn.sig, ofn_cE.app2]) (fun m ih lm => ?_) m
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [_root_.add_zero] at lm ⊢; exact bad i lm
    · rw [← _root_.add_assoc] at lm ⊢
      exact cE_lt_trans (bad _ lm) (ih m (lt_succ_self m) ((lt_succ_self _).trans lm))
  rw [cE_swap, down d l']; rfl
/-- **RCA₀ derives: the finite form of covering for recognized tapes implies the finite form for descents in M_ℓ.** -/
theorem flm_sml_prv : Prv RCA (flmArSent ⟹ smlSent) := Uni.prv_imp Fnl.aFlm.df aSml.df fun _ _ => sml_of_flm
/-- **`TMo` does not derive the finite form of covering for recognized tapes.** -/
theorem tmo_flm : ¬ Prv TMo flmArSent := fun p => tmo_sml (tmo_mp flm_sml_prv p)
/-- What `TMo` derives does not give the finite form of covering over ACA₀ with induction for all formulas. -/
theorem sep_of' {φ : Sentence} (a : Prv TMo φ) : ¬ Prv SOx (φ ⟹ flmArSent) := fun p =>
  tmo_flm (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tmo p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas does not derive that the finite form of Kruskal's theorem for the terms over c, g, h, f implies the finite form of covering for recognized tapes.** -/
theorem flm_sep : ¬ Prv SOx (fouSent ⟹ flmArSent) := sep_of' tmo_fou
/-- The same with the faster bound 2^(k^(i+1)). -/
theorem ffm_sep : ¬ Prv SOx (fouSent ⟹ ffmArSent) := fun p => flm_sep (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun h =>
  sat_imp.mp (Fnl.ffmAr_flmAr_prv.sound 𝔐 fun χ r => M χ (.inl (.inl r))) (sat_imp.mp (p.sound 𝔐 M) h))
/-- Nor from the infinite forms. -/
theorem flm_sep_inf : ¬ Prv SOx (Uni.foSent ⟹ flmArSent) ∧ ¬ Prv SOx (Uni.moSent ⟹ flmArSent) ∧ ¬ Prv SOx (Uni.swSent ⟹ flmArSent) := ⟨sep_of' tmo_fo.1, sep_of' Gts.SepHG.tmo_mo, sep_of' tmo_fo.2⟩
/-- **Peano arithmetic derives `flmArSent ⟹ fouSent`, and not the converse.** -/
theorem flm_sep_pa : Prv Unprov.PAx (flmArSent ⟹ fouSent) ∧ ¬ Prv Unprov.PAx (fouSent ⟹ flmArSent) :=
  ⟨Unprov.cons_rca flm_fou_prv (Unprov.ar_and.mpr ⟨Fnl.ar_flm, FinSep.ar_fou⟩), fun p => flm_sep (FinSep.sox_of_pax p)⟩
end LogicUnity.CrossRepo.WeakBase.FinTap
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_tc_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.fou_sml
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_sml_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_sep
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_sep_inf
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_sep_pa
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.ffm_sep
#print axioms LogicUnity.CrossRepo.WeakBase.Ftp.Tib.sep_con
