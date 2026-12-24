import LogicUnity.CrossRepo.RoadWeakBaseFnfMain
import LogicUnity.CrossRepo.RoadWeakBaseGtzSen
import LogicUnity.CrossRepo.RoadWeakBaseLinCod
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc

/-!
# WEAK BASE: the finite form of covering as a sentence, and RCA₀ derives that it excludes a derivation of the empty sequent

* **`ffmSent`**: the sentence; **`tru_ffmSent`**: it says `Ffm` in every model of RCA₀. All its variables for the statement are numbers; the formulas for the functions given by recursion quantify over sets (`DfF.rec1`).
* **`ffm_pat_prv`**: RCA₀ derives `ffmSent ⟹ patSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
/-- The formula for the power. -/
def dpw : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => pw (v 0) (v 1) :=
  .rec2 (fun _ _ G M t => if t = 0 then 1 else G M (pd t) * M) (by dfr) (fun _ _ _ t => t) (fun _ _ => .var 1) (fun _ _ => fn_pw) (fun _ _ M t => pw_ex.choose_spec.2 M t) fun _ _ G G' M t h => by
    by_cases e : t = 0
    · simp [e]
    · simp only [h _ _ (pd_lt e)]
def dFfm : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Ffm 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw k (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw (v 0) (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ pw (1 + 1) (pw (v 1) (i + 1))) → ∃ i j, i < j ∧ j < v 0 ∧ Cov (ent s i) (ent s j))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Ls (ent (v 0) i) ∧ Rcg (ent (v 0) i) ∧ leng (ent (v 0) i) ≤ pw (1 + 1) (pw (v 2) (i + 1)))
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Ls U) dLs (.ent (.var 1) (.var 0))) (.and (.ap1 (P := fun _ _ U => Rcg U) dRcg (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => leng U) dleng (.ent (.var 1) (.var 0))) (.app2 (F := fun _ _ M t => pw M t) dpw (.add .one .one) (.app2 (F := fun _ _ M t => pw M t) dpw (.var 3) (.add (.var 0) .one))))))))
          (.ex (R := fun 𝔐 _ v i _ => ∃ j, i < j ∧ j < v 1 ∧ Cov (ent (v 0) i) (ent (v 0) j)) (.ex (R := fun 𝔐 _ v j _ => v 0 < j ∧ j < v 2 ∧ Cov (ent (v 1) (v 0)) (ent (v 1) j))
            (.and (.ltF (.var 1) (.var 0)) (.and (.ltF (.var 0) (.var 3)) (.ap2 (P := fun _ _ U V => Cov U V) dCov (.ent (.var 2) (.var 1)) (.ent (.var 2) (.var 0))))))))))
/-- **The finite form of covering**, as a sentence. -/
def ffmSent : Sentence := dFfm.φ
/-- **What `ffmSent` says in a model of RCA₀.** -/
theorem tru_ffmSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 ffmSent ↔ Ffm 𝔐 := dFfm.tru_iff 𝔐
/-- **RCA₀ derives: the finite form of covering implies that PAT has no derivation of the empty sequent.** -/
theorem ffm_pat_prv : Prv RCA (ffmSent ⟹ patSent) := Uni.prv_imp dFfm dPat fun _ _ => pat_of_ffm
end
end LogicUnity.CrossRepo.WeakBase.Fnf
