import LogicUnity.CrossRepo.RoadWeakBaseWoBackSen
import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalSen

/-!
# WEAK BASE: over RCA₀ the well-order of the canonical codes is a case of Kruskal's theorem

`gfSent`: each sequence of terms over one constant c, g (one place) and f (three places) has t_i embedded in t_j for some i < j. `ndSent`: no sequence of canonical codes descends. `codSent`: the canonical codes are a well-order.
* **`gf_nd_iff_prv`: RCA₀ derives `gfSent ⟺ ndSent`**; `gf_cod_iff_prv`: `gfSent ⟺ codSent`. The first direction is `gf_nd_prv` (`RoadWeakBaseWoKruskalSen`), the second `nd_gf_prv` (`RoadWeakBaseWoBackSen`).
* `gf_nd_model`: the same as a statement about every model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn

/-- **In every model of RCA₀**: Kruskal's theorem for the terms over c, g, f holds iff no sequence of canonical codes descends. -/
theorem gf_nd_model (𝔐 : Model.{0}) [RCA0 𝔐] : GoodPairs {t : 𝔐.N | Tgf t} Emb ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) :=
  ⟨nd_of_gf, Wob.nd_good_tgf⟩
/-- **RCA₀ derives: Kruskal's theorem for the terms over one constant, one symbol with one place and one with three places holds iff no sequence of canonical codes descends.** -/
theorem gf_nd_iff_prv : Prv RCA (gfSent ⟺ ndSent) := (dGgf.iff dNd).prv fun 𝔐 _ => gf_nd_model 𝔐
/-- **RCA₀ derives: the same case holds iff the canonical codes are a well-order.** -/
theorem gf_cod_iff_prv : Prv RCA (gfSent ⟺ codSent) := (dGgf.iff dWO).prv fun 𝔐 _ => ⟨fun w => { cod_lin with nd := no_descent_of_gf w }, fun w => Wob.nd_good_tgf (by
  have := w.nd
  unfold NoDescent at this
  simpa only [less_cod, Set.mem_setOf_eq] using this)⟩

end LogicUnity.CrossRepo.WeakBase.Uni
