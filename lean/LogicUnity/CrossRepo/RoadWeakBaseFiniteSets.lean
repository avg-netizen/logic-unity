import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsSlow
import LogicUnity.CrossRepo.RoadWeakBaseGtsHilSen
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE: the finite form of covering and the system with variables for sets

`Flm` is the finite form of covering with at most k + i rows for the tape number i (`RoadWeakBaseFnlMain`); `flmArSent` is it as a sentence without a set variable.

* **`s_of_flm`**: in every model of RCA₀, `Flm` ⇒ there is no d with `Der d` and `need d = 0` for the system S of `RoadWeakBaseGtsDrv`.
* **`flmAr_u2_prv`**: **RCA₀ derives `flmArSent ⟹ u2Sent`**: the finite form implies that the usual system with variables for sets, comprehension for formulas without quantifiers over sets and induction for all formulas does not derive ⊥. `flmAr_s_prv`: the same for S.
* `ffmAr_s_prv`, `ffmAr_u2_prv`: the same from the finite form with 2^(k^(i+1)) rows.

The proof: the reductions of a derivation of the empty sequent have weights of at most 2^(k^(i+1)) (`seq_wg`), the tapes of their notations have at most c + C·weight rows (`lo_tO`, `leng_fT`), and this descent is slowed down to K + t rows (`slow`).

Not claimed: that one of the sentences is not provable in one of the systems; the converse; that `u2Sent` or `sSent` has no set variable (they are written with the general recursion of `RoadWeakBaseLinDfn`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw mx_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false
section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **From a derivation of the empty sequent: a descent of notations with at most 2^(k^(i+1)) terms.** -/
theorem small_dsc {d : 𝔐.N} (hd : Der d) (h0 : need d = 0) : ∃ k : 𝔐.N, ∃ G : 𝔐.N → 𝔐.N, Dsc G ∧ ∀ i, ell (G i) ≤ Fnl.hh k i := by
  have gd : Gd false (sL d 0) := gd_L.mpr hd
  have r X := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (sE (Rn (sL d 0) (dh d)))
  have p (n : 𝔐.N) : ∀ X, Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0 := by
    refine strong2 (R := fun n X => Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨gd_E.mpr ⟨(r 0).1, b⟩, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp ((r X).2.1.mp (in_E.mp k)); rw [h0] at m; exact mem_nil m, tb_E⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  obtain ⟨r1, r2, r3⟩ := ms_Rn (T := sL d 0) (dh d)
  refine ⟨kk d + (1 + 1 + 1) * (d + dh d + 1), fun i => tO (F i), ⟨by rdd [fn_tO.app1, hF.app1], fun i => ⟨(vn_tO _ (p i 0).1).1, (lo_tO _ (p i 0).1).1⟩, fun i => ?_⟩, fun i => ?_⟩
  · beta_reduce; rw [Fs]; exact (step_empty (p i 0).1 (fun X => (p i X).2.1) (p i 0).2.2).2.2.2
  · exact (lo_tO _ (p i 0).1).2.trans (seq_wg hF Fs (fun i => (p i 0).1) (D := d) (by rw [F0, lD_E, r1, lD_L]) (by rw [F0, lR_E, r2, lR_L, mx_zero]) le_self_add (by rw [F0, wg_E, r3, wg_L]; exact le_add_self) i)

/-- A descending sequence descends between any two places. -/
theorem dsc_lt {G : 𝔐.N → 𝔐.N} (hG : Dsc G) {i j : 𝔐.N} (l : i < j) : vLt (G j) (G i) := by
  obtain ⟨gF, -, h⟩ := hG
  revert l
  refine strong1 (R := fun j => i < j → vLt (G j) (G i)) (by gdd [sig_vLt.ap2, gF.app1]) (fun j ih l => ?_) j
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · exact absurd l (not_lt_zero _)
  rcases ((lt_succ_le _ _).mp l).lt_or_eq with k | rfl
  · exact vLt_tr (h j) (ih j (lt_succ_self j) k)
  · exact h i

/-- **The finite form of covering with k + i rows excludes a derivation of the empty sequent in S**, in every model of RCA₀. -/
theorem s_of_flm (w : Fnl.Flm 𝔐) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, sm⟩ := small_dsc hd h0
  obtain ⟨K, B, hB, sm⟩ := slow hG sm
  obtain ⟨n, hn⟩ := w K
  have hE : Fn fun v : Fin 1 → 𝔐.N => fT (B (v 0)) := fn_fT.app1 hB.1
  have nf i : NFV (B i) := (hB.2.1 i).1.1
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => fT (B i)) hE n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun i => fT (B i)) fun i hi => by
    rw [val i hi]; exact ⟨ls_fT (nf i), rcg_fT (nf i), sm i⟩
  rw [val i (l.trans l'), val j l'] at cv
  exact cov_clash cv ((clt_fT (nf j) (nf i)).mpr (dsc_lt hB l))
end

/-! ### The sentences -/

open LogicUnity.CrossRepo.WeakBase.Syn
noncomputable section
/-- **RCA₀ derives: the finite form with k + i implies that S has no derivation of the empty sequent.** -/
theorem flmAr_s_prv : Prv RCA (Fnl.flmArSent ⟹ sSent) := Uni.prv_imp Fnl.aFlm.df dSno fun _ _ => s_of_flm
/-- **RCA₀ derives: the finite form with k + i implies that the usual system with variables for sets, comprehension for formulas without quantifiers over sets and induction for all formulas does not derive ⊥.** -/
theorem flmAr_u2_prv : Prv RCA (Fnl.flmArSent ⟹ Hil.u2Sent) := Uni.prv_imp Fnl.aFlm.df Hil.dU2 fun _ _ h ⟨_, hd, b⟩ => s_of_flm h (Hil.hder_bot hd b)
/-- The same from the finite form with 2^(k^(i+1)) rows. -/
theorem ffmAr_s_prv : Prv RCA (Fnf.ffmArSent ⟹ sSent) := Uni.prv_imp Fnf.aFfm.df dSno fun _ _ h => s_of_flm (Fnl.flm_of_ffm h)
theorem ffmAr_u2_prv : Prv RCA (Fnf.ffmArSent ⟹ Hil.u2Sent) := Uni.prv_imp Fnf.aFfm.df Hil.dU2 fun _ _ h ⟨_, hd, b⟩ => s_of_flm (Fnl.flm_of_ffm h) (Hil.hder_bot hd b)
end
end LogicUnity.CrossRepo.WeakBase.Gts.Fns
