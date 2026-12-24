import FinLin
import LogicUnity.CrossRepo.RoadWeakBaseTapStdParse

/-!
# WEAK BASE, finite objects: the theorem in the model ℕ is the statement of the chain

`no_descent_nat`: from `kt_wo` in the model ℕ with all sets, and the agreement of the codes, the order and the trees: if the embedding of the trees of Σ is a well-quasi-order, then no sequence in `QiCode` descends in `before`.
This proof does not use the earlier Lean proof of the chain; it is a check that `kt_wo` says what it should. `code_ex`: the model ℕ has a canonical code, the code of the seed, so the set in `kt_wo` is not empty there.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

set_option autoImplicit false

theorem no_descent_nat (w : WellQuasiOrdered Four.Emb) : ¬ ∃ a : ℕ → QiCode, ∀ n, before (a (n + 1)) (a n) := by
  rintro ⟨a, d⟩
  have f : IsFun (𝔐 := standard) (relSet (𝔐 := standard) fun x y => y = ct (a x).val) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (x : ℕ) : f.val x = ct (a x).val := mem_relSet (R := fun x y => y = ct (a x).val).mp (f.pair_val x)
  refine (kt_wo (𝔐 := standard) (kt_std.mpr w)).nd ⟨_, f, fun (n : ℕ) => ?_, fun (n : ℕ) => less_cod.mpr ?_⟩
  · rw [v]; exact cod_std.mpr ⟨a n, rfl⟩
  · have := (clt_std (a (n + 1)) (a n)).mpr (d n)
    have e1 : f.val (show standard.N from n) = ct (a n).val := v n
    have e2 : f.val ((show standard.N from n) + 1) = ct (a (n + 1)).val := v (n + 1)
    rw [e1, e2]; exact this
/-- The set of canonical codes of the model ℕ is not empty: the code of the seed. -/
theorem code_ex : ∃ u : standard.N, Cod u := ⟨_, cod_std.mpr ⟨pack LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_jump .seed (by simp [Mixed.legal]), rfl⟩⟩

end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.no_descent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Std.code_ex
