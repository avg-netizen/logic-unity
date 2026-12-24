-- draft: the four formulas of agent B are stand-ins
import LogicUnity.CrossRepo.RoadWeakBaseLinSrc
import LogicUnity.CrossRepo.RoadWeakBaseRstMore

/-!
# WEAK BASE: RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order

* `codSent`: the canonical codes with their order are a well-order. `linSent`: they are a linear order. `covSent`: in each sequence of recognized tapes some earlier tape is covered by a later one. For each of them a theorem `tru_…` that says what it means in a model of RCA₀, with the notions of `RoadWeakBaseTapLegal`: `Cod`, `cLt`, `Rcg`, `Cov`.
* **`kt_cod_prv : Prv RCA (ktSent ⟹ codSent)`**, **`lin_prv : Prv RCA linSent`**, `kt_cov_prv : Prv RCA (ktSent ⟹ covSent)`.
* "The codes and the order are sets" is a part of `Lin`, `WO`, but the sentences do not say it, because it holds in every model of RCA₀.
* Checks. `codSent_nat`: `codSent` is true in ℕ. `eqSent`: the same statement on descent with ≤ in place of <; RCA₀ refutes it (`eqSent_not`), since there is a canonical code in every model.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
axiom dCod : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Cod (v 0)
axiom dRcg : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Rcg (v 0)
axiom dcLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cLt (v 0) (v 1)
axiom dCov : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Cov (v 0) (v 1)

def dLin : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) :=
  .lin (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt U V) dCod dcLt (fun _ _ => cod_lin.dom) fun _ _ => cod_lin.graph
def dWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) :=
  .wo (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt U V) dCod dcLt (fun _ _ => cod_lin.dom) fun _ _ => cod_lin.graph
def dCovGood : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {U : 𝔐.N | Rcg U} Cov :=
  .good (P := fun _ _ U => Rcg U) (E := fun _ _ U V => Cov U V) dRcg dCov

/-- **The canonical codes are a linear order**, as a sentence. -/
def linSent : Sentence := dLin.φ
/-- **The canonical codes are a well-order**, as a sentence. -/
def codSent : Sentence := dWO.φ
/-- **Each sequence of recognized tapes has a good pair under covering**, as a sentence. -/
def covSent : Sentence := dCovGood.φ

/-- **What `linSent` says in a model of RCA₀.** -/
theorem tru_linSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 linSent ↔ Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := dLin.tru_iff 𝔐
/-- **What `codSent` says in a model of RCA₀.** -/
theorem tru_codSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 codSent ↔ WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := dWO.tru_iff 𝔐
/-- What `covSent` says in a model of RCA₀. -/
theorem tru_covSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 covSent ↔ GoodPairs {U : 𝔐.N | Rcg U} Cov := dCovGood.tru_iff 𝔐

/-- **RCA₀ derives: the canonical codes are a linear order.** -/
theorem lin_prv : Prv RCA linSent := dLin.prv fun _ _ => cod_lin
/-- **RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order.** -/
theorem kt_cod_prv : Prv RCA (ktSent ⟹ codSent) := prv_imp dKt dWO fun 𝔐 _ => kt_wo
/-- RCA₀ derives: KT(Σ) implies the covering principle for recognized tapes. -/
theorem kt_cov_prv : Prv RCA (ktSent ⟹ covSent) := prv_imp dKt dCovGood fun 𝔐 _ => cov_good

/-- `codSent` is true in ℕ. -/
theorem codSent_nat : Tru standard codSent := (tru_codSent standard).mpr (kt_wo kt_nat)

/-! ### The statement on descent with ≤ is false -/

/-- No sequence F of canonical codes has F(n+1) ≤ F(n) for all n. -/
def dEq : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, ¬ cLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ U => Cod U) (E := fun _ _ U V => ¬ cLt V U) dCod (.not (.ap2 (P := fun _ _ U V => cLt U V) dcLt (.var 1) (.var 0)))
def eqSent : Sentence := dEq.φ
/-- **With ≤ in place of < the statement is refuted in RCA₀**: the constant sequence print(0). -/
theorem eqSent_not : Prv RCA (∼eqSent) := dEq.not.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = prt 0) := ⟨relSet_mem (by rdd [fn_prt.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = prt 0 := mem_relSet (R := fun _ y => y = prt 0).mp (f.pair_val x)
  exact fun h => h ⟨_, f, fun n => by rw [g]; exact cod_seed, fun n => by rw [g, g]; exact cLt_irrefl _⟩

end
end LogicUnity.CrossRepo.WeakBase.Uni
