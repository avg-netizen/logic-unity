import LogicUnity.CrossRepo.RoadWeakBaseLinTree
import LogicUnity.CrossRepo.RoadWeakBaseFinLin
import LogicUnity.CrossRepo.PointerCoverFour
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

/-! ### KT(Σ) -/

/-- **KT(Σ) as a sentence**: each sequence of trees of Σ has a good pair. -/
def ktSent : Sentence := dKT.φ
/-- What `ktSent` says in a model of RCA₀. -/
theorem tru_ktSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktSent ↔ KT 𝔐 sig4 sig4 := dKT.tru_iff 𝔐

/-- On ℕ, KT(Σ) is the theorem `Four.wqo`. -/
theorem kt_nat : KT standard sig4 sig4 := Std.kt_std.mpr PointerCover.Stack.Mixed.Normal.Four.wqo
/-- **`ktSent` is true in the model ℕ.** -/
theorem ktSent_nat : Tru standard ktSent := (tru_ktSent standard).mpr kt_nat

/-! ### Sources -/

section
variable (dsLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => sLt (v 0) (v 1))
def dSrc : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (f.val (n + 1)) (f.val n) :=
  (Df.noDesc (P := fun _ _ _ => True) (E := fun _ _ x y => sLt x y) .tru dsLt).cast fun 𝔐 _ _ _ => by simp only [implies_true, true_and]
/-- **No sequence of sources descends**, as a sentence. -/
def srcSent : Sentence := (dSrc dsLt).φ
/-- What `srcSent` says in a model of RCA₀. -/
theorem tru_srcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 (srcSent dsLt) ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (f.val (n + 1)) (f.val n) := (dSrc dsLt).tru_iff 𝔐
/-- **RCA₀ derives: KT(Σ) implies that no sequence of sources descends.** -/
theorem kt_src_prv : Prv RCA (ktSent ⟹ srcSent dsLt) := prv_imp dKT (dSrc dsLt) fun 𝔐 _ => no_descent_src

/-! ### A sentence of the same form that is false -/

/-- The source with value D_n(0, 0; 0): the move of the letter 0, raised n times. -/
def asc {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : 𝔐.N := rais (mov 0 0 0 0) n
theorem asc_lt {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : sLt (asc n) (asc (n + 1)) := by
  have c (k : 𝔐.N) : cp 0 (asc k) = mv k 0 0 0 := by rw [asc, cp_rais, RCA0.zero_add, cp_mov, cp_seed, cpl_nil, leng_nil, rd_nil, sm_nil]
  have z (k : 𝔐.N) : cE 0 (mv k 0 0 0) = .lt := by rw [cE_def]; simp [SE]
  have l : n < n + 1 := lt_succ_self n
  rw [sLt, c, c, cE_def]
  simp [SE, S1, S2, S3, z, l]
/-- "No sequence of sources ascends", as a sentence. -/
def revSent : Sentence := (Df.noDesc (P := fun _ _ _ => True) (E := fun _ _ x y => sLt y x) .tru (.ap2 (P := fun _ _ x y => sLt x y) dsLt (.var 1) (.var 0))).φ
/-- **With the order reversed the sentence is refuted in RCA₀.** So the form of `srcSent` alone does not make it true. -/
theorem revSent_not : Prv RCA (∼(revSent dsLt)) :=
  (Df.noDesc (P := fun _ _ _ => True) (E := fun _ _ x y => sLt y x) .tru (.ap2 (P := fun _ _ x y => sLt x y) dsLt (.var 1) (.var 0))).not.prv fun 𝔐 _ => by
    have f : IsFun (relSet fun x y : 𝔐.N => y = asc x) := ⟨relSet_mem (by unfold asc; rdd [fn_rais.app2]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have g (x : 𝔐.N) : f.val x = asc x := mem_relSet (R := fun x y => y = asc x).mp (f.pair_val x)
    exact fun h => h ⟨_, f, fun _ => trivial, fun n => by rw [g, g]; exact asc_lt n⟩
theorem srcSent_nat : Tru standard (srcSent dsLt) := (tru_srcSent dsLt standard).mpr (no_descent_src kt_nat)
end

/-! ### Codes -/

section
variable (dCod : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Cod (v 0)) (dcLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cLt (v 0) (v 1))
def dLin : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) :=
  .lin (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt U V) dCod dcLt (fun _ _ => cod_lin.dom) fun _ _ => cod_lin.graph
def dWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) :=
  .wo (P := fun _ _ U => Cod U) (E := fun _ _ U V => cLt U V) dCod dcLt (fun _ _ => cod_lin.dom) fun _ _ => cod_lin.graph
/-- **The canonical codes are a linear order**, as a sentence. -/
def linSent : Sentence := (dLin dCod dcLt).φ
/-- **The canonical codes are a well-order**, as a sentence. -/
def codSent : Sentence := (dWO dCod dcLt).φ
theorem tru_linSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 (linSent dCod dcLt) ↔ Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := (dLin dCod dcLt).tru_iff 𝔐
theorem tru_codSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 (codSent dCod dcLt) ↔ WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := (dWO dCod dcLt).tru_iff 𝔐
/-- **RCA₀ derives: the canonical codes are a linear order.** -/
theorem lin_prv : Prv RCA (linSent dCod dcLt) := (dLin dCod dcLt).prv fun _ _ => cod_lin
/-- **RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order.** -/
theorem kt_cod_prv : Prv RCA (ktSent ⟹ codSent dCod dcLt) := prv_imp dKT (dWO dCod dcLt) fun 𝔐 _ => kt_wo
theorem codSent_nat : Tru standard (codSent dCod dcLt) := (tru_codSent dCod dcLt standard).mpr (kt_wo kt_nat)
end
end
end LogicUnity.CrossRepo.WeakBase.Uni
