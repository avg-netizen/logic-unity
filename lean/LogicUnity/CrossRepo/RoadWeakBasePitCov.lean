import LogicUnity.CrossRepo.RoadWeakBasePitArp
import LogicUnity.CrossRepo.RoadWeakBasePitFin
import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE: the finite forms of covering as sentences ∀k ∃w θ with bounded θ

* **`flmDec`**, **`ffmDec`**: the relation D(k, n), "each sequence of n tapes within the bound on the rows has a good pair" (`Good`; the bound is k + i, or 2^(k^(i+1)), for the tape number i), is in the class `Pf`: D and ¬D are each ∃x θ with bounded θ, without set variables and with one θ for all models of RCA₀.
* **`flmPi2`**, **`ffmPi2`**: sentences of the form ∀k ∃w θ; **`flmPi2_shape`**, `ffmPi2_shape`: θ is bounded (`Bdd`) and has no set variable, free (its type) or bound (`Bdd`).
* **`flm_pi2_prv`**, **`ffm_pi2_prv`**: RCA₀ derives that they are equivalent to `flmArSent` and `ffmArSent`.

In the sentences w bounds both n and the witness x for D(k, n).
Not claimed: a sentence in which w is the number n itself; anything on the size of n; that no simpler form exists.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnl RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- Equivalent in all models of RCA₀, so equivalent by a derivation. -/
theorem prv_eqv {φ ψ : Sentence} (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Syn.Tru 𝔐 φ ↔ Syn.Tru 𝔐 ψ) : Prv RCA (φ ⟺ ψ) :=
  Uni.Df.prv (K := fun 𝔐 _ => Syn.Tru 𝔐 φ ↔ Syn.Tru 𝔐 ψ) ⟨φ ⟺ ψ, fun 𝔐 _ v V => by rw [sat_iff, Subsingleton.elim v nil, Subsingleton.elim V nil]; rfl⟩ fun 𝔐 _ => h 𝔐

open Classical in
def dRp : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => Rp (v 0) (v 1) :=
  .recq (fun _ _ G c m => if m = 0 then 0 else cons c (G c (pd m))) (by pfr) (fun _ _ => fn_Rp) (fun _ _ c m => Rp_def c m) fun _ _ G G' c m h => by
    by_cases e : m = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]
def dcap : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => cap (v 0) := by unfold cap; pfr [dfNu, dfStm, dapp.app2, dRp.app2]

/-- `Good` is in the class if the bounds are. -/
def dGood {n k : ℕ} {b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N} {M F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
    (hb : PfF (n := n+1) (k := k) fun 𝔐 _ w V => b 𝔐 (fun i => w i.succ) V (w 0)) (hM : PfF M) (hF : PfF F) : Pf fun 𝔐 _ v V => Good (b 𝔐 v V) (M 𝔐 v V) (F 𝔐 v V) :=
  .ball (B := fun 𝔐 _ v V => Rp (cap (M 𝔐 v V)) (F 𝔐 v V) + 1) (R := fun 𝔐 _ v L V => (∀ i, i < F 𝔐 v V → Ls (nth L i) ∧ Rcg (nth L i) ∧ leng (nth L i) ≤ b 𝔐 v V i) → ∃ i, i < F 𝔐 v V ∧ ∃ j, j < F 𝔐 v V ∧ (i < j ∧ Cov (nth L i) (nth L j)))
    (.add (.app2 (F := fun _ _ c m => Rp c m) dRp (.app1 (F := fun _ _ N => cap N) dcap hM) hF) .one)
    (.imp (.ball (B := fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ) V) (R := fun 𝔐 _ w i V => Ls (nth (w 0) i) ∧ Rcg (nth (w 0) i) ∧ leng (nth (w 0) i) ≤ b 𝔐 (fun i => w i.succ) V i) hF.up
        (.and (.ap1 (P := fun _ _ U => Ls U) dLs (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0))) (.and (.ap1 (P := fun _ _ U => Rcg U) dRcg (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0)))
          (.leF (.app1 (F := fun _ _ U => leng U) dleng (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0))) ⟨hb.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩))))
      (.bex (B := fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ) V) (R := fun 𝔐 _ w i V => ∃ j, j < F 𝔐 (fun i => w i.succ) V ∧ (i < j ∧ Cov (nth (w 0) i) (nth (w 0) j))) hF.up
        (.bex (B := fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ.succ) V) (R := fun 𝔐 _ w j V => w 0 < j ∧ Cov (nth (w 1) (w 0)) (nth (w 1) j)) hF.up.up
          (.and (.ltF (.var 1) (.var 0)) (.ap2 (P := fun _ _ U V => Cov U V) dCov (.app2 (F := fun _ _ l i => nth l i) dnth (.var 2) (.var 1)) (.app2 (F := fun _ _ l i => nth l i) dnth (.var 2) (.var 0)))))))

/-- **D(k, n) for the bound k + i.** The variable number 0 is n, the variable number 1 is k. -/
def flmDec : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Good (fun i => v 1 + i) (v 1 + v 0) (v 0) :=
  dGood (b := fun 𝔐 _ v _ i => v 1 + i) (M := fun 𝔐 _ v _ => v 1 + v 0) (F := fun 𝔐 _ v _ => v 0) (.add (.var 2) (.var 0)) (.add (.var 1) (.var 0)) (.var 0)
/-- **D(k, n) for the bound 2^(k^(i+1)).** -/
def ffmDec : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Good (fun i => pw (1 + 1) (pw (v 1) (i + 1))) (pw (1 + 1) (pw (v 1 + 1) (v 0))) (v 0) :=
  dGood (b := fun 𝔐 _ v _ i => pw (1 + 1) (pw (v 1) (i + 1))) (M := fun 𝔐 _ v _ => pw (1 + 1) (pw (v 1 + 1) (v 0))) (F := fun 𝔐 _ v _ => v 0)
    (.app2 (F := fun _ _ M t => pw M t) dpw (.add .one .one) (.app2 (F := fun _ _ M t => pw M t) dpw (.var 2) (.add (.var 0) .one)))
    (.app2 (F := fun _ _ M t => pw M t) dpw (.add .one .one) (.app2 (F := fun _ _ M t => pw M t) dpw (.add (.var 1) .one) (.var 0))) (.var 0)
def flmSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Good (fun i => v 0 + i) (v 0 + n) n := .ex (R := fun 𝔐 _ v n _ => Good (fun i => v 0 + i) (v 0 + n) n) flmDec.pos
def ffmSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Good (fun i => pw (1 + 1) (pw (v 0) (i + 1))) (pw (1 + 1) (pw (v 0 + 1) n)) n :=
  .ex (R := fun 𝔐 _ v n _ => Good (fun i => pw (1 + 1) (pw (v 0) (i + 1))) (pw (1 + 1) (pw (v 0 + 1) n)) n) ffmDec.pos

/-- **The finite form of covering with at most k + i rows**, as a sentence ∀k ∃w θ. -/
def flmPi2 : Sentence := (flmSg.θ.ex).all
/-- **The finite form of covering with at most 2^(k^(i+1)) rows**, as a sentence ∀k ∃w θ. -/
def ffmPi2 : Sentence := (ffmSg.θ.ex).all
/-- **The shape**: ∀k ∃w θ with a bounded formula θ without set variables. -/
theorem flmPi2_shape : ∃ θ : Fml Tm 2 0, Bdd θ ∧ flmPi2 = θ.ex.all := ⟨_, flmSg.b, rfl⟩
theorem ffmPi2_shape : ∃ θ : Fml Tm 2 0, Bdd θ ∧ ffmPi2 = θ.ex.all := ⟨_, ffmSg.b, rfl⟩

theorem all_one {𝔐 : Model.{0}} {P : (Fin 1 → 𝔐.N) → Prop} : (∀ k : 𝔐.N, P (cns k nil)) ↔ ∀ k : 𝔐.N, P fun _ => k :=
  forall_congr' fun k => iff_of_eq (congrArg P (funext fun i => Fin.cases rfl (fun i => i.elim0) i))
theorem tru_pi2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin 1 → 𝔐.N) → (Fin 0 → 𝔐.sets) → Prop} (h : Sg P) (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 h.θ.ex.all ↔ ∀ k : 𝔐.N, P 𝔐 (fun _ => k) nil := by
  refine Iff.trans ?_ (all_one (P := fun v => P 𝔐 v nil))
  exact forall_congr' fun k => (sat_ex (φ := h.θ)).trans (h.sat 𝔐 _ _).symm
/-- **What the sentences say in a model of RCA₀**: the finite forms. -/
theorem tru_flmPi2 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 flmPi2 ↔ Flm 𝔐 := (tru_pi2 flmSg 𝔐).trans flm_iff.symm
theorem tru_ffmPi2 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 ffmPi2 ↔ Ffm 𝔐 := (tru_pi2 ffmSg 𝔐).trans ffm_iff.symm
/-- **RCA₀ derives: `flmArSent` is equivalent to the sentence `flmPi2` of the form ∀k ∃w θ.** -/
theorem flm_pi2_prv : Prv RCA (flmArSent ⟺ flmPi2) := prv_eqv fun 𝔐 _ => (tru_flmArSent 𝔐).trans (tru_flmPi2 𝔐).symm
/-- **RCA₀ derives: `ffmArSent` is equivalent to the sentence `ffmPi2` of the form ∀k ∃w θ.** -/
theorem ffm_pi2_prv : Prv RCA (ffmArSent ⟺ ffmPi2) := prv_eqv fun 𝔐 _ => (tru_ffmArSent 𝔐).trans (tru_ffmPi2 𝔐).symm
end
end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
