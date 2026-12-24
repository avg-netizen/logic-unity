import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqArith

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 7: the sentences

* **`fndSent`**: for each k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows. No set variable occurs in it, free or bound (`ar_fnd`). `tru_fndSent`: what it says in every model of RCA₀. `fndSent_nat`: it is true on ℕ.
* **`ftm_fnd_iff_prv`**: RCA₀ derives `ftmSent ⟺ fndSent`.
* **`flm_fnd_prv`**, **`flm_ftm_prv`**: RCA₀ derives `flmArSent ⟹ fndSent` and `flmArSent ⟹ ftmSent`.
* **`fnd_u2_prv`**: RCA₀ derives `fndSent ⟹ u2Sent`.

Not claimed: the converse of `flm_ftm_prv`; a bound for n; anything over a system weaker than RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 aFtm ftmSent ar_ftm tru_ftmSent ftmSent_nat s_of_fin)
open LogicUnity.CrossRepo.WeakBase.Fnl (aFlm flmArSent ar_flm)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

def aFnd : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Fnd 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ v 0 + i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Cod (ent s i) ∧ leng (ent s i) ≤ v 1 + i) → ∃ i, i + 1 < v 0 ∧ ¬ cLt (ent s (i + 1)) (ent s i))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Cod (ent (v 0) i) ∧ leng (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Cod U) Num.dCodA (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => leng U) Fnf.Num.dleng (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0))))))
          (.ex (R := fun 𝔐 _ v i _ => i + 1 < v 1 ∧ ¬ cLt (ent (v 0) (i + 1)) (ent (v 0) i))
            (.and (.ltF (.add (.var 0) .one) (.var 2)) (.not (.ap2 (P := fun _ _ U V => cLt U V) Num.dcLtA (.ent (.var 1) (.add (.var 0) .one)) (.ent (.var 1) (.var 0)))))))))
/-- **The finite form for descents of canonical codes**, with at most k + i rows for the code number i, as a sentence without a set variable. -/
def fndSent : Sentence := aFnd.φ
/-- **`fndSent` has no set variable, free or bound.** -/
theorem ar_fnd : Ar fndSent = true := aFnd.ar
/-- **What `fndSent` says in a model of RCA₀.** -/
theorem tru_fndSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 fndSent ↔
    ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i) := aFnd.df.tru_iff 𝔐

/-- **RCA₀ derives that the finite form of Kruskal's theorem for terms over c, g, f and the finite form for descents of canonical codes are equivalent.** -/
theorem ftm_fnd_iff_prv : Prv RCA (ftmSent ⟺ fndSent) := (aFtm.df.iff aFnd.df).prv fun _ _ => ftm_iff_fnd
/-- **RCA₀ derives: the finite form of covering implies the one for descents of canonical codes.** -/
theorem flm_fnd_prv : Prv RCA (flmArSent ⟹ fndSent) := Uni.prv_imp aFlm.df aFnd.df fun _ _ => fnd_of_flm
/-- **RCA₀ derives: the finite form of covering implies the one for terms over c, g, f.** -/
theorem flm_ftm_prv : Prv RCA (flmArSent ⟹ ftmSent) := Uni.prv_imp aFlm.df aFtm.df fun _ _ => ftm_of_flm
/-- **RCA₀ derives: `fndSent` implies that the usual system with set variables does not derive ⊥.** -/
theorem fnd_u2_prv : Prv RCA (fndSent ⟹ Gts.Hil.u2Sent) :=
  Uni.prv_imp aFnd.df Gts.Hil.dU2 fun _ _ w ⟨_, hd, b⟩ => s_of_fin (ftm_of_fnd w) (Gts.Hil.hder_bot hd b)
/-- No set variable occurs in the equivalence and in the two implications. -/
theorem ar_all : Ar (ftmSent ⟺ fndSent) = true ∧ Ar (flmArSent ⟹ fndSent) = true ∧ Ar (flmArSent ⟹ ftmSent) = true :=
  ⟨Bool.and_eq_true_iff.mpr ⟨Af.ar2 ar_ftm.1 ar_fnd, Af.ar2 ar_fnd ar_ftm.1⟩, Af.ar2 ar_flm ar_fnd, Af.ar2 ar_flm ar_ftm.1⟩
/-- **`fndSent` is true on ℕ.** -/
theorem fndSent_nat : Tru standard fndSent := (tru_fndSent _).mpr (fnd_of_ftm ((tru_ftmSent _).mp ftmSent_nat))
end
end LogicUnity.CrossRepo.WeakBase.Feq
