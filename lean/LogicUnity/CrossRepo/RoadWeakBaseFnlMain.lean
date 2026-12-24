import LogicUnity.CrossRepo.RoadWeakBaseFnlSlow

/-!
# WEAK BASE: the finite form of covering with at most k + i rows, in every model of RCA₀

* `Flm`: for all k there is n such that in each finite sequence in which the entry number i < n is a list, is recognized as a tape and has at most k + i rows, some earlier tape is covered by a later one. The sequence is coded by a number.
* **`pat_of_flm`**: `Flm` ⇒ there is no d with `Der d` and `need d = 0`.
* **`flm_of_ffm`**: the finite form with the bound 2^(k^(i+1)) (`Ffm`) implies the one with k + i. The converse is not proved here.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0

set_option autoImplicit false

/-- **The finite form of covering**, with at most k + i rows for the tape number i. -/
def Flm (𝔐 : Model.{u}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j)

variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **The finite form with k + i excludes a derivation of the empty sequent**, in every model of RCA₀. -/
theorem pat_of_flm (w : Flm 𝔐) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, de, sm⟩ := small_desc hd h0 0
  obtain ⟨K, B, hB, nf', de', sm'⟩ := slow (k := k) hG nf de fun i => le_self_add.trans (sm i)
  obtain ⟨n, hn⟩ := w (leng (eT (0 : 𝔐.N)) + K)
  have hE : Fn fun v : Fin 1 → 𝔐.N => eT (B (v 0)) := fn_eT.app1 hB
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => eT (B i)) hE n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun i => eT (B i)) fun i hi => by
    rw [val i hi]; exact ⟨ls_eT (nf' i), rcg_eT (nf' i), by rw [leng_eT (nf' i), add_assoc]; exact add_le_add_right (sm' i) _⟩
  rw [val i (l.trans l'), val j l'] at cv
  exact cov_clash cv ((clt_eT (nf' j) (nf' i)).mpr (desc_lt hB nf' de' l))

/-- k + i ≤ 2^((k+2)^(i+1)). -/
theorem lin_le (k i : 𝔐.N) : k + i ≤ pw (1 + 1) (pw (k + (1 + 1)) (i + 1)) := by
  have a : (i + 1) * (k + (1 + 1)) ≤ pw (k + (1 + 1)) (i + 1) := by rw [pw_succ]; exact mul_le _ _ _ _ (lt_pw le_add_self i) le_rfl
  have b : k + i ≤ (i + 1) * (k + (1 + 1)) := (le_iff _ _).mpr ⟨i * k + i + (1 + 1), by ring⟩
  exact b.trans (a.trans (le_self_add.trans (lt_pw le_rfl _)))
/-- **The finite form with the larger bound implies the one with the smaller bound.** -/
theorem flm_of_ffm (w : Ffm 𝔐) : Flm 𝔐 := fun k => by
  obtain ⟨n, h⟩ := w (k + (1 + 1))
  exact ⟨n, fun s hs => h s fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2.trans (lin_le k i)⟩⟩
end LogicUnity.CrossRepo.WeakBase.Fnl
