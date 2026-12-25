import LogicUnity.CrossRepo.RoadWeakBaseLinKt
import LogicUnity.CrossRepo.RoadWeakBaseFinLin


/-!
# WEAK BASE: RCA₀ derives: KT(Σ) implies that no sequence of sources descends

* `(srcSent dsLt)`: the sentence "there is no function F with F(n+1) < F(n) for all n", for the order `sLt` of the sources: `sLt p q` says that the comparator gives < for the compiled sources p⟨0⟩, q⟨0⟩. `tru_srcSent`: what it says in each model of RCA₀.
* **`kt_src_prv : Prv RCA (ktSent ⟹ (srcSent dsLt))`**.
* It says "no sequence descends", not "well-order": two sources can have the same value, so `sLt` is only a total preorder (`sLt_total`). It speaks about all numbers as sources, so in particular about the legal ones.
* Checks. `srcSent_nat`: `(srcSent dsLt)` is true in ℕ. `(revSent dsLt)` is the same sentence with the order reversed, and RCA₀ refutes it (`revSent_not`): the sources `asc n`, with the values D_n(0, 0; 0), ascend in every model. So the form of `(srcSent dsLt)` alone does not make it true.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

variable (dsLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => sLt (v 0) (v 1))
/-- No sequence of sources descends. -/
def dSrc : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (f.val (n + 1)) (f.val n) :=
  (Df.noDesc (P := fun _ _ _ => True) (E := fun _ _ x y => sLt x y) .tru dsLt).cast fun 𝔐 _ _ _ => by simp only [implies_true, true_and]
/-- **No sequence of sources descends**, as a sentence. -/
def srcSent : Sentence := (dSrc dsLt).φ
/-- **What `(srcSent dsLt)` says in a model of RCA₀.** -/
theorem tru_srcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 (srcSent dsLt) ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (f.val (n + 1)) (f.val n) := (dSrc dsLt).tru_iff 𝔐
/-- **RCA₀ derives: KT(Σ) implies that no sequence of sources descends.** -/
theorem kt_src_prv : Prv RCA (ktSent ⟹ (srcSent dsLt)) := prv_imp dKt (dSrc dsLt) fun 𝔐 _ => no_descent_src
/-- `(srcSent dsLt)` is true in ℕ. -/
theorem srcSent_nat : Tru standard (srcSent dsLt) := (tru_srcSent dsLt standard).mpr (no_descent_src kt_nat)

/-! ### The same sentence with the order reversed is false -/

/-- The source with the value D_n(0, 0; 0): the move of the letter 0, raised n times. -/
def asc {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : 𝔐.N := rais (mov 0 0 0 0) n
theorem asc_lt {𝔐 : Model.{0}} [RCA0 𝔐] (n : 𝔐.N) : sLt (asc n) (asc (n + 1)) := by
  have c (k : 𝔐.N) : cp 0 (asc k) = mv k 0 0 0 := by rw [asc, cp_rais, _root_.zero_add, cp_mov, cp_seed, cpl_nil, leng_nil, rd_nil, sm_nil]
  have z (k : 𝔐.N) : cE 0 (mv k 0 0 0) = .lt := by rw [cE_def]; simp [SE]
  have l : n < n + 1 := lt_succ_self n
  rw [sLt, c, c, cE_def]
  simp [SE, S1, S2, S3, z, l]
/-- No sequence of sources ascends. -/
def dRev : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n : 𝔐.N, True) ∧ ∀ n, sLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ _ => True) (E := fun _ _ x y => sLt y x) .tru (.ap2 (P := fun _ _ x y => sLt x y) dsLt (.var 1) (.var 0))
def revSent : Sentence := (dRev dsLt).φ
/-- **With the order reversed the sentence is refuted in RCA₀.** -/
theorem revSent_not : Prv RCA (∼(revSent dsLt)) := (dRev dsLt).not.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = asc x) := ⟨relSet_mem (by unfold asc; rdd [fn_rais.app2]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = asc x := mem_relSet (R := fun x y => y = asc x).mp (f.pair_val x)
  exact fun h => h ⟨_, f, fun _ => trivial, fun n => by rw [g, g]; exact asc_lt n⟩

end
end LogicUnity.CrossRepo.WeakBase.Uni
