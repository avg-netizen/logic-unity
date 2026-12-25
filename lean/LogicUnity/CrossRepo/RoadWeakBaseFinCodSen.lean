import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqArith
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE: the finite form of covering for canonical codes, as a sentence without a set variable

* **`Flc`**: for each k there is n such that among any n canonical codes, the code number i with at most k + i rows, an earlier one is covered by a later one. As `Fnl.Flm`, with `Cod` (canonical code) for `Ls` and `Rcg` (a list, and a recognized tape).
* **`flcArSent`**: the sentence. `ar_flc`: it has no set variable. `tru_flcArSent`: what it says in every model of RCA₀.
* `ls_cod`: a canonical code is a list. **`flm_flc_prv`**: RCA₀ derives `flmArSent ⟹ flcArSent`, since a canonical code is a recognized tape. `flcArSent_nat`: it is true on ℕ.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)

set_option autoImplicit false
set_option linter.unusedVariables false

/-- **The finite form of covering for canonical codes with at most k + i rows.** -/
def Flc (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j)

noncomputable section
def aFlc : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Flc 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ v 0 + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Cod (ent s i) ∧ leng (ent s i) ≤ v 1 + i) → ∃ i j, i < j ∧ j < v 0 ∧ Cov (ent s i) (ent s j))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Cod (ent (v 0) i) ∧ leng (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Cod U) Feq.Num.dCodA (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => leng U) Num.dleng (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0))))))
          (.ex (R := fun 𝔐 _ v i _ => ∃ j, i < j ∧ j < v 1 ∧ Cov (ent (v 0) i) (ent (v 0) j)) (.ex (R := fun 𝔐 _ v j _ => v 0 < j ∧ j < v 2 ∧ Cov (ent (v 1) (v 0)) (ent (v 1) j))
            (.and (.ltF (.var 1) (.var 0)) (.and (.ltF (.var 0) (.var 3)) (.ap2 (P := fun _ _ U V => Cov U V) Num.dCov (.ent (.var 2) (.var 1)) (.ent (.var 2) (.var 0))))))))))
/-- **The finite form of covering for canonical codes with at most k + i rows**, as a sentence without a set variable. -/
def flcArSent : Sentence := aFlc.φ
/-- **`flcArSent` has no set variable, free or bound.** -/
theorem ar_flc : Gtz.Ar flcArSent = true := aFlc.ar
/-- **What `flcArSent` says in a model of RCA₀.** -/
theorem tru_flcArSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 flcArSent ↔
    ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) := aFlc.df.tru_iff 𝔐
end

/-- A canonical code is a list. -/
theorem ls_cod {𝔐 : Model.{0}} [RCA0 𝔐] {U : 𝔐.N} (h : Cod U) : Ls U := by
  rw [← h.2, prt]; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can (srcT_leg U)) 0).1.1
/-- The finite form for recognized tapes implies the one for canonical codes. -/
theorem flc_of_flm {𝔐 : Model.{0}} [RCA0 𝔐] (w : Fnl.Flm 𝔐) : Flc 𝔐 := fun k => by
  obtain ⟨n, hn⟩ := w k
  exact ⟨n, fun s hs => hn s fun i l => ⟨ls_cod (hs i l).1, rcg_of_cod (hs i l).1, (hs i l).2⟩⟩
/-- **RCA₀ derives: the finite form for recognized tapes implies the one for canonical codes.** -/
theorem flm_flc_prv : Prv RCA (flmArSent ⟹ flcArSent) := Uni.prv_imp Fnl.aFlm.df aFlc.df fun _ _ => flc_of_flm
/-- **`flcArSent` is true on ℕ.** -/
theorem flcArSent_nat : Syn.Tru standard flcArSent := (tru_flcArSent _).mpr (flc_of_flm ((Fnl.tru_flmArSent _).mp Fnl.flmArSent_nat))

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.ar_flc
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flm_flc_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flcArSent_nat
