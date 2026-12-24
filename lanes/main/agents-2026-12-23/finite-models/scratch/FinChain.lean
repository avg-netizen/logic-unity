import LogicUnity.CrossRepo.RoadWeakBaseFinCover
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
import LogicUnity.CrossRepo.RoadWeakBaseChain

/-!
# WEAK BASE: the principle KT(Σ) excludes descending sequences of sources, in every model of RCA₀ (section 10 of the paper proof)

* **`no_descent_src`**: if each sequence of trees of Σ of the model has a good pair, then no sequence of the model descends in the order p⟨0⟩ < q⟨0⟩ of the sources. Hypothesis and conclusion speak about sequences that are sets of the model.
* `sLt_total`: this order is a total preorder up to ≡.
* `no_descent_along`: the same for the order p ↦ g(p), for each function g of the model.
* **`no_descent_cod`**: the same for the order `cLt` of the codes on a tape. This order compares the canonical sources, so it is the case g(U) = can(src U): the comparison of a source with its canonical form (section 8 of the paper proof)
  is not needed here. It is needed for "the order of the codes is linear" (section 9), which is not in this module.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false

theorem sLt_total (p q : 𝔐.N) : sLt p q ∨ sLt q p ∨ cE (cp 0 p) (cp 0 q) = .eq := by
  unfold sLt; rw [cE_swap (cp 0 q)]; cases cE (cp 0 p) (cp 0 q) <;> simp

/-- The set of the model that is the order of the sources. -/
theorem src_order_mem : relSet (fun x y : 𝔐.N => sLt x y) ∈ 𝔐.sets := relSet_mem sig_sLt

/-- **KT(Σ) ⇒ no sequence of sources descends**, in every model of RCA₀. -/
theorem no_descent_src (w : KT 𝔐 sig4 sig4) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (f.val (n + 1)) (f.val n) := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = sh x) := ⟨relSet_mem (by rdd [fn_sh.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (x : 𝔐.N) : h.val x = sh x := mem_relSet (R := fun x y => y = sh x).mp (h.pair_val x)
  have L (x y : 𝔐.N) : Less (relSet fun x y : 𝔐.N => sLt x y) x y ↔ sLt x y := mem_relSet
  rintro ⟨F, f, d⟩
  refine no_descent (T := {t | Tr sig4 sig4 t}) (D := Set.univ) (E := Emb) src_order_mem h (fun x _ => by rw [v]; exact sh_tr x) (fun x y z _ _ _ a b => (L x z).mpr (sLt_trans ((L x y).mp a) ((L y z).mp b)))
    (fun x y _ _ e k => ?_) w ⟨F, f, fun _ => Set.mem_univ _, fun n => (L _ _).mpr (d n)⟩
  rw [v, v] at e
  exact cover_clash e ((L y x).mp k)

/-- The same for the order of the sources g(x), for a function g of the model. -/
theorem no_descent_along {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (w : KT 𝔐 sig4 sig4) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, sLt (g (f.val (n + 1))) (g (f.val n)) := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = g x) := ⟨relSet_mem (by rdd [hg.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (x : 𝔐.N) : h.val x = g x := mem_relSet (R := fun x y => y = g x).mp (h.pair_val x)
  rintro ⟨F, f, d⟩
  obtain ⟨k, e⟩ := f.comp h
  exact no_descent_src w ⟨_, k, fun n => by rw [e, e, v, v]; exact d n⟩

/-- **KT(Σ) ⇒ no sequence of codes descends**, in every model of RCA₀; for all sequences of numbers, so in particular for sequences of canonical codes. -/
theorem no_descent_cod (w : KT 𝔐 sig4 sig4) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, cLt (f.val (n + 1)) (f.val n) :=
  no_descent_along (g := fun U => can (srcT U)) (by rdd [fn_can.app1, fn_srcT.app1]) w

/-- The same with the sets of the model: `NoDescent` of the module `RoadWeakBaseChain`, for the set of canonical codes and the set of the order. -/
theorem no_descent_codes (w : KT 𝔐 sig4 sig4) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := fun ⟨F, f, _, d⟩ => no_descent_cod w ⟨F, f, fun n => mem_relSet.mp (d n)⟩

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.no_descent_codes
#print axioms LogicUnity.CrossRepo.WeakBase.no_descent_src
