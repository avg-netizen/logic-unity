import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalMap
import LogicUnity.CrossRepo.RoadWeakBaseKswSen
import LogicUnity.CrossRepo.RoadWeakBaseLoeSen

/-!
# WEAK BASE, Kruskal's theorem for one constant and symbols with 1 and 3 places gives the well-order of the canonical codes, part 2: the sentences, and derivations in RCA₀

`gfSent`: each sequence of terms over one constant c, g (one place) and f (three places) has t_i embedded in t_j for some i < j. `ndSent`: no sequence of canonical codes descends. `codSent`: the canonical codes are a well-order.
* **`gf_nd_prv`: RCA₀ derives `gfSent ⟹ ndSent`**; `gf_cod_prv`: also `gfSent ⟹ codSent`. No implication back is stated.
* `wo_between`: ntSent ⟹ covcSent ⟹ swSent ⟹ gfSent ⟹ ndSent, in one statement.
* `gf_eps_prv`: the same case implies that no sequence of notations below ε₀ descends.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn WoK

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **Good pairs of terms over c, g, f exclude descent of canonical codes**, in every model of RCA₀. -/
theorem no_descent_of_gf (w : GoodPairs {t : 𝔐.N | Tgf t} Emb) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨G, h, e⟩ := comp_fun f (g := fun U => Qs (srcT U)) (by rdd [fn_Qs.app1, fn_srcT.app1])
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact tgf_Qs _
  rw [e, e] at k
  obtain ⟨n, -, -, c⟩ := break_of_good (D := {U : 𝔐.N | Cod U}) (relSet_mem sig_clt) (fun _ _ _ _ _ _ h k => less_cod.mpr (cLt_trans (less_cod.mp h) (less_cod.mp k)))
    (cov := fun U V => Emb (Qs (srcT U)) (Qs (srcT V))) (fun U V _ _ h c => Qs_refl (srcT_leg U) (srcT_leg V) h (cLt_iff.mp (less_cod.mp c))) f dom l k
  exact c (d n)
theorem nd_of_gf (w : GoodPairs {t : 𝔐.N | Tgf t} Emb) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) := by
  have := no_descent_of_gf w
  unfold NoDescent at this
  simpa only [less_cod, Set.mem_setOf_eq] using this
end

/-- **RCA₀ derives: Kruskal's theorem for the terms over one constant, one symbol with one place and one with three places implies that no sequence of canonical codes descends.** -/
theorem gf_nd_prv : Prv RCA (gfSent ⟹ ndSent) := prv_imp dGgf dNd fun _ _ => nd_of_gf
/-- **RCA₀ derives: the same case of Kruskal's theorem implies that the canonical codes are a well-order.** -/
theorem gf_cod_prv : Prv RCA (gfSent ⟹ codSent) := prv_imp dGgf dWO fun 𝔐 _ w => { cod_lin with nd := no_descent_of_gf w }
/-- RCA₀ derives: the same case implies that no sequence of legal sources descends. -/
theorem gf_lsrc_prv : Prv RCA (gfSent ⟹ lsrcSent) := prv_imp dGgf dLsrc fun _ _ w => src_code.mpr (nd_of_gf w)

/-- **From the covering of canonical codes to their well-order**: ntSent ⟹ covering of canonical codes ⟹ terms over c, g, h, f with exchange in h ⟹ terms over c, g, f ⟹ no sequence of canonical codes descends. -/
theorem wo_between : Prv RCA (ntSent ⟹ covcSent) ∧ Prv RCA (covcSent ⟹ swSent) ∧ Prv RCA (swSent ⟹ gfSent) ∧ Prv RCA (gfSent ⟹ ndSent) :=
  ⟨nt_covc_prv, covc_sw_prv, sw_gf_prv, gf_nd_prv⟩

/-- RCA₀ derives: the same case implies that no sequence of notations below ε₀ descends. -/
theorem gf_eps_prv : Prv RCA (gfSent ⟹ epsSent) := prv_imp dGgf dEps fun _ _ w => eps_nd_cod (nd_of_gf w)

end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_nd_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_cod_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.wo_between
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_eps_prv
