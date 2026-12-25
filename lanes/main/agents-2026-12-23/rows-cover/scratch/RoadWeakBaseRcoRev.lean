import LogicUnity.CrossRepo.RoadWeakBaseUrdCode
import LogicUnity.CrossRepo.RoadWeakBaseLinCod
import LogicUnity.CrossRepo.RoadWeakBaseLinSrc

/-!
# WEAK BASE: with the order of the canonical codes reversed, the statement on descent is refuted in RCA₀

`codSent` says: the canonical codes with their order are a linear order, and no sequence of canonical codes descends. `rcdSent` is its second half with the order reversed: no sequence of canonical codes ascends.
* `asc_code`: the tapes print(asc n) are canonical codes and ascend, in every model of RCA₀. (`asc n` is the source with the value D_n(0, 0; 0); `cod_print`, `cLt_print`.)
* **`rcdSent_not : Prv RCA (∼rcdSent)`**. So the form of the statement alone does not make `codSent` true. This is a check of the statement; it says nothing on the strength of `codSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

theorem leg_asc {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : Leg (asc n) :=
  Urd.leg_rais (leg_mov.mpr ⟨leg_seed, leg_seed, ⟨ls_nil, fun i h => (RCA0.not_lt_zero i (leng_nil (𝔐 := 𝔐) ▸ h)).elim⟩, ls_nil, fun i h => (RCA0.not_lt_zero i (leng_nil (𝔐 := 𝔐) ▸ h)).elim⟩) n
/-- **The tapes print(asc n) are canonical codes, and they ascend**, in every model of RCA₀. -/
theorem asc_code {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : Cod (prt (asc n)) ∧ cLt (prt (asc n)) (prt (asc (n + 1))) :=
  ⟨Urd.cod_print (leg_asc n), (Urd.cLt_print (leg_asc n) (leg_asc (n + 1))).mpr (asc_lt n)⟩

/-- No sequence of canonical codes ascends. -/
def dRcd : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt V U) dCod (.ap2 (P := fun _ _ U V => cLt U V) dcLt (.var 1) (.var 0))
def rcdSent : Sentence := dRcd.φ
/-- What `rcdSent` says in a model of RCA₀. -/
theorem tru_rcdSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 rcdSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val n) (f.val (n + 1)) := dRcd.tru_iff 𝔐
/-- **With the order reversed the statement on descent of canonical codes is refuted in RCA₀.** -/
theorem rcdSent_not : Prv RCA (∼rcdSent) := dRcd.not.prv fun 𝔐 _ => by
  have hf : Fn fun v : Fin 2 → 𝔐.N => prt (asc (v 0)) := by unfold asc; rdd [fn_prt.app1, fn_rais.app2]
  have f : IsFun (relSet fun x y : 𝔐.N => y = prt (asc x)) := ⟨relSet_mem (by unfold asc; rdd [fn_prt.app1, fn_rais.app2]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = prt (asc x) := mem_relSet (R := fun x y => y = prt (asc x)).mp (f.pair_val x)
  exact fun h => h ⟨_, f, fun n => by rw [g]; exact (asc_code n).1, fun n => by rw [g, g]; exact (asc_code n).2⟩

end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.rcdSent_not
