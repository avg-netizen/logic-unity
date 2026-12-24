import LogicUnity.CrossRepo.RoadWeakBaseFnfTape

/-!
# WEAK BASE: the finite form of covering excludes a derivation of the empty sequent, in every model of RCA₀

* `Ffm`: for all k there is n such that in each finite sequence in which the entry number i < n is a list, is recognized as a tape and has at most 2^(k^(i+1)) rows, some earlier tape is covered by a later one.
  This is a statement about numbers only: the sequence is coded by a number. The bound does not mention derivations.
* `small_desc`: from a derivation d of the empty sequent and a number c: a k and a function of the model with values in the notations below ε₀, which descends at every place, and whose value at i has, plus c, at most the length 2^(k^(i+1)).
* **`pat_of_ffm`**: `Ffm` ⇒ there is no d with `Der d` and `need d = 0`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The finite form of covering**, with the bound 2^(k^(i+1)) for the number of rows of the tape number i. -/
def Ffm (𝔐 : Model.{u}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw k (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j)

variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

/-- **A slow descent from a derivation of the empty sequent.** -/
theorem small_desc {d : 𝔐.N} (hd : Der d) (h0 : need d = 0) (c : 𝔐.N) : ∃ k : 𝔐.N, ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ (∀ i, NF (G i)) ∧ (∀ i, nLt (G (i + 1)) (G i)) ∧ ∀ i, lw (G i) + c ≤ pw (1 + 1) (pw k (i + 1)) := by
  -- lower the rank bound to 0
  obtain ⟨R, hR, R0, Rs⟩ := iter_ex (𝔐 := 𝔐) (G := sR) (by ddd) (sL d 0)
  have r (n X : 𝔐.N) : Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d) ∧ lD (R n) = d ∧ lR (R n) = 0 ∧ wg (R n) = d + n := by
    refine strong1 (R := fun n => Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d) ∧ lD (R n) = d ∧ lR (R n) = 0 ∧ wg (R n) = d + n)
      (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hR.app1, fn_lD.app1, fn_lR.app1, fn_wg.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [R0]
      exact ⟨gd_L.mpr hd, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp k; rw [h0] at m; exact mem_nil m, fun _ => by rw [tg_L, _root_.add_zero], lD_L _ _, by rw [lR_L, mx_zero], by rw [wg_L, _root_.add_zero]⟩
    · obtain ⟨a, b, c, e1, e2, e3⟩ := ih n (lt_succ_self n)
      rw [Rs]
      refine ⟨gd_R.mpr a, fun k => b (in_R.mp k), fun l => ?_, by rw [lD_R, e1], by rw [lR_R, e2], by rw [wg_R, e3, add_assoc]⟩
      have c := c ((lt_succ_self n).le.trans l)
      rcases zero_or_succ (tg (R n)) with e | ⟨z, e⟩
      · rw [e, _root_.zero_add] at c; exact absurd ((lt_succ_self n).trans_le (l.trans c.symm.le)) (lt_irrefl _)
      · rw [tg_R, e, pd_succ, ← c, e, add_assoc, add_comm 1 n]
  have g0 : tg (R (dg d)) = 0 := by
    have := (r (dg d) 0).2.2.1 le_rfl
    exact add_right_cancel (this.trans (_root_.zero_add _).symm)
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (R (dg d))
  have p (n : 𝔐.N) : ∀ X, Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0 := by
    refine strong2 (R := fun n X => Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0) (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨(r _ X).1, (r _ X).2.1, g0⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp hd)
  obtain ⟨-, -, -, e1, e2, e3⟩ := r (dg d) 0
  refine ⟨d + d + (1 + 1 + 1) + (d + dg d + c), fun i => tO (F i), fn_tO.app1 hF, fun i => (nf_tO _ (p i 0).1).1, fun i => ?_, fun i => ?_⟩
  · beta_reduce; rw [Fs]; exact (step_empty (p i 0).1 (fun X => (p i X).2.1) (p i 0).2.2).2.2.2
  · refine (add_le_add_left (lw_tO _ (p i 0).1) c).trans (seq_wg hF Fs (fun i => (p i 0).1) (one_le_of d0) (by rw [F0, e1]) (by rw [F0, e2]) le_self_add ?_ i)
    rw [F0, e3]; exact le_add_self

/-- A sequence that descends at every place descends between any two places. -/
theorem desc_lt {G : 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0)) (nf : ∀ i, NF (G i)) (h : ∀ i, nLt (G (i + 1)) (G i)) {i j : 𝔐.N} (l : i < j) : nLt (G j) (G i) := by
  revert l
  refine strong1 (R := fun j => i < j → nLt (G j) (G i)) (by gdd [sig_nLt.ap2, hG.app1]) (fun j ih l => ?_) j
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · exact absurd l (not_lt_zero _)
  rcases ((lt_succ_le _ _).mp l).lt_or_eq with k | rfl
  · exact nlt_tr (nf _) (nf _) (nf _) (h j) (ih j (lt_succ_self j) k)
  · exact h i

/-- **The finite form of covering excludes a derivation of the empty sequent**, in every model of RCA₀. -/
theorem pat_of_ffm (w : Ffm 𝔐) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, de, sm⟩ := small_desc hd h0 (leng (eT (0 : 𝔐.N)))
  obtain ⟨n, hn⟩ := w k
  have hE : Fn fun v : Fin 1 → 𝔐.N => eT (G (v 0)) := fn_eT.app1 hG
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => eT (G i)) hE n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun i => eT (G i)) fun i hi => by
    rw [val i hi]; exact ⟨ls_eT (nf i), rcg_eT (nf i), by rw [leng_eT (nf i), add_comm]; exact sm i⟩
  rw [val i (l.trans l'), val j l'] at cv
  exact cov_clash cv ((clt_eT (nf j) (nf i)).mpr (desc_lt hG nf de l))
end LogicUnity.CrossRepo.WeakBase.Fnf
