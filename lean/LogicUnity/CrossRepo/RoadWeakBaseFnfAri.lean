import LogicUnity.CrossRepo.RoadWeakBaseFnfArp
import LogicUnity.CrossRepo.RoadWeakBaseFnfStd
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilSen

/-!
# WEAK BASE: the finite form of covering as a sentence without a set variable

The finite form of covering (`Ffm`): for every k there is an n such that in each finite sequence s 0, …, s (n−1) of recognized tapes in which s i has at most 2^(k^(i+1)) rows, some s i is covered by some s j with i < j. The sequence is coded by one number.

* **`ffmArSent`**: the sentence. **`ar_ffm`**: it has no set variable, free or bound. **`tru_ffmArSent`**: it says `Ffm` in every model of RCA₀.
* `ffm_ar_prv`: RCA₀ derives that it is equivalent to `ffmSent` of `RoadWeakBaseFnfSen`.
* **`ffmAr_patAr_prv`**: RCA₀ derives `ffmArSent ⟹ patArSent`; no set variable occurs in this implication (`ar_imp`). `ffmAr_pat_prv`, **`ffmAr_pa_prv`**: the same with `patSent`, and with `paSent`, the usual Peano arithmetic on codes; these two conclusions are written with set variables.
* **`ffmArSent_nat`**: the sentence is true on ℕ.

Not claimed: a bound on the quantifiers of `ffmArSent`. The proof on ℕ is by compactness and gives no bound for n.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar patSent patArSent dPat aPat ar_pat)
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (paSent dPa hder_bot)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

def aFfm : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Ffm 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw k (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw (v 0) (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw (v 1) (i + 1))) → ∃ i j, i < j ∧ j < v 0 ∧ Cov (ent s i) (ent s j))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Ls (ent (v 0) i) ∧ Rcg (ent (v 0) i) ∧ leng (ent (v 0) i) ≤ pw (1 + 1) (pw (v 2) (i + 1)))
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Ls U) Num.dLs (.ent (.var 1) (.var 0))) (.and (.ap1 (P := fun _ _ U => Rcg U) Num.dRcg (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => leng U) Num.dleng (.ent (.var 1) (.var 0))) (.app2 (F := fun _ _ M t => pw M t) Num.dpw (.add .one .one) (.app2 (F := fun _ _ M t => pw M t) Num.dpw (.var 3) (.add (.var 0) .one))))))))
          (.ex (R := fun 𝔐 _ v i _ => ∃ j, i < j ∧ j < v 1 ∧ Cov (ent (v 0) i) (ent (v 0) j)) (.ex (R := fun 𝔐 _ v j _ => v 0 < j ∧ j < v 2 ∧ Cov (ent (v 1) (v 0)) (ent (v 1) j))
            (.and (.ltF (.var 1) (.var 0)) (.and (.ltF (.var 0) (.var 3)) (.ap2 (P := fun _ _ U V => Cov U V) Num.dCov (.ent (.var 2) (.var 1)) (.ent (.var 2) (.var 0))))))))))
/-- **The finite form of covering**, as a sentence without a set variable. -/
def ffmArSent : Sentence := aFfm.φ
/-- **`ffmArSent` has no set variable, free or bound.** -/
theorem ar_ffm : Ar ffmArSent = true := aFfm.ar
/-- **What `ffmArSent` says in a model of RCA₀.** -/
theorem tru_ffmArSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 ffmArSent ↔
    ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw k (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) := aFfm.df.tru_iff 𝔐
/-- RCA₀ derives that the two sentences are equivalent. -/
theorem ffm_ar_prv : Prv RCA (ffmSent ⟺ ffmArSent) := (dFfm.iff aFfm.df).prv fun _ _ => Iff.rfl
/-- **RCA₀ derives: the finite form of covering implies that PAT has no derivation of the empty sequent.** Both sentences have no set variable. -/
theorem ffmAr_patAr_prv : Prv RCA (ffmArSent ⟹ patArSent) := Uni.prv_imp aFfm.df aPat fun _ _ => pat_of_ffm
theorem ar_imp : Ar (ffmArSent ⟹ patArSent) = true := Af.ar2 ar_ffm ar_pat
/-- The same with `patSent`. -/
theorem ffmAr_pat_prv : Prv RCA (ffmArSent ⟹ patSent) := Uni.prv_imp aFfm.df dPat fun _ _ => pat_of_ffm
/-- **The same for the usual Peano arithmetic on codes.** -/
theorem ffmAr_pa_prv : Prv RCA (ffmArSent ⟹ paSent) := Uni.prv_imp aFfm.df dPa fun _ _ h ⟨_, hd, b⟩ => pat_of_ffm h (hder_bot hd b)
/-- **`ffmArSent` is true on ℕ.** -/
theorem ffmArSent_nat : Syn.Tru standard ffmArSent := (tru_ffmArSent _).mpr ffm_nat

/-! ### Controls -/

/-- The test sees a set variable in the formula of `ffmSent`. -/
theorem ar_ffmSent : Ar ffmSent = false := by decide +kernel
/-- **Without a bound on the number of rows the statement is false in every model of RCA₀**: for each n there is a sequence of n recognized tapes without a good pair, the tapes for the notations n, n − 1, …, 1. -/
theorem unbounded_not {𝔐 : Model.{0}} [RCA0 𝔐] : ¬ ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i)) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) := by
  rintro ⟨n, h⟩
  have nf (m : 𝔐.N) : NF (om 0 m 0) := nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩
  have lt {m l : 𝔐.N} (e : m < l) : nLt (om 0 m 0) (om 0 l 0) := by
    have z : cN (0 : 𝔐.N) 0 = .eq := by rw [cN_def]; simp
    unfold nLt
    rw [cN_om, z, cO_lt.mpr e]; rfl
  have fg : Fn fun v : Fin 1 → 𝔐.N => eT (om 0 (mns n (v 0)) 0) := fn_eT.app1 (by have := fn_mns (𝔐 := 𝔐); rdd [Fn.om, this.app2])
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => eT (om 0 (mns n i) 0)) fg n
  obtain ⟨i, j, l, l', cv⟩ := h (mkS n fun i => eT (om 0 (mns n i) 0)) fun i hi => by
    rw [val i hi]; exact ⟨ls_eT (nf _), rcg_eT (nf _)⟩
  rw [val i (l.trans l'), val j l'] at cv
  refine cov_clash cv ((clt_eT (nf _) (nf _)).mpr (lt ?_))
  have a := mns_add l'.le
  have b := mns_add (l.trans l').le
  by_contra c
  have := add_lt_add_of_lt_of_le l (not_lt.mp c)
  rw [a, b] at this
  exact lt_irrefl _ this
end
end LogicUnity.CrossRepo.WeakBase.Fnf
