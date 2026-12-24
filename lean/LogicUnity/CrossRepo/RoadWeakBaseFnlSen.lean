import LogicUnity.CrossRepo.RoadWeakBaseFnlMain
import LogicUnity.CrossRepo.RoadWeakBaseFnfPa

/-!
# WEAK BASE: the finite form of covering with at most k + i rows, as a sentence without a set variable

* **`flmArSent`**: the sentence. **`ar_flm`**: it has no set variable, free or bound. **`tru_flmArSent`**: what it says in every model of RCA₀.
* **`flmAr_patAr_prv`**, **`flmAr_paAr_prv`**: RCA₀ derives that it implies that PAT, and the usual Peano arithmetic on codes, have no contradiction. No set variable occurs in these implications (`ar_impFl`).
* **`ffmAr_flmAr_prv`**: RCA₀ derives that the finite form with 2^(k^(i+1)) rows implies it. The converse is not claimed.
* **`flmArSent_nat`**: it is true on ℕ.

Not claimed: a bound for n; a bound on the number of quantifiers.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar patArSent aPat ar_pat)
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (hder_bot HDer fml Fa)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

def aFlm : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Flm 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ v 0 + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ v 1 + i) → ∃ i j, i < j ∧ j < v 0 ∧ Cov (ent s i) (ent s j))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Ls (ent (v 0) i) ∧ Rcg (ent (v 0) i) ∧ leng (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Ls U) Num.dLs (.ent (.var 1) (.var 0))) (.and (.ap1 (P := fun _ _ U => Rcg U) Num.dRcg (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => leng U) Num.dleng (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0)))))))
          (.ex (R := fun 𝔐 _ v i _ => ∃ j, i < j ∧ j < v 1 ∧ Cov (ent (v 0) i) (ent (v 0) j)) (.ex (R := fun 𝔐 _ v j _ => v 0 < j ∧ j < v 2 ∧ Cov (ent (v 1) (v 0)) (ent (v 1) j))
            (.and (.ltF (.var 1) (.var 0)) (.and (.ltF (.var 0) (.var 3)) (.ap2 (P := fun _ _ U V => Cov U V) Num.dCov (.ent (.var 2) (.var 1)) (.ent (.var 2) (.var 0))))))))))
/-- **The finite form of covering with at most k + i rows**, as a sentence without a set variable. -/
def flmArSent : Sentence := aFlm.φ
/-- **`flmArSent` has no set variable, free or bound.** -/
theorem ar_flm : Ar flmArSent = true := aFlm.ar
/-- **What `flmArSent` says in a model of RCA₀.** -/
theorem tru_flmArSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 flmArSent ↔
    ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) := aFlm.df.tru_iff 𝔐
/-- **RCA₀ derives: the finite form with k + i implies that PAT has no derivation of the empty sequent.** -/
theorem flmAr_patAr_prv : Prv RCA (flmArSent ⟹ patArSent) := Uni.prv_imp aFlm.df aPat fun _ _ => pat_of_flm
/-- **RCA₀ derives: the finite form with k + i implies that the usual Peano arithmetic does not derive ⊥.** -/
theorem flmAr_paAr_prv : Prv RCA (flmArSent ⟹ paArSent) := Uni.prv_imp aFlm.df aPa.df fun _ _ h ⟨_, hd, b⟩ => pat_of_flm h (hder_bot hd b)
/-- **RCA₀ derives: the finite form with the larger bound implies the one with k + i.** -/
theorem ffmAr_flmAr_prv : Prv RCA (ffmArSent ⟹ flmArSent) := Uni.prv_imp aFfm.df aFlm.df fun _ _ => flm_of_ffm
/-- No set variable occurs in the three implications. -/
theorem ar_impFl : Ar (flmArSent ⟹ patArSent) = true ∧ Ar (flmArSent ⟹ paArSent) = true ∧ Ar (ffmArSent ⟹ flmArSent) = true :=
  ⟨Af.ar2 ar_flm ar_pat, Af.ar2 ar_flm ar_pa, Af.ar2 ar_ffm ar_flm⟩
/-- **`flmArSent` is true on ℕ.** -/
theorem flmArSent_nat : Syn.Tru standard flmArSent := (tru_flmArSent _).mpr (flm_of_ffm ffm_nat)
end
end LogicUnity.CrossRepo.WeakBase.Fnl
