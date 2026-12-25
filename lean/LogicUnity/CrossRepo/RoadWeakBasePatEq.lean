import LogicUnity.CrossRepo.RoadWeakBasePatIff
import LogicUnity.CrossRepo.RoadWeakBasePatSen

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 10: the equivalences in RCA₀

* **`gfPat_iff_prv`: RCA₀ derives `gfPat ⟺ gfSent`**: the patterns of the terms over c, g, f are well-quasi-ordered by covering iff Kruskal's theorem holds for these terms. `gfPat_nd_prv`: iff no sequence of canonical codes descends.
* **`foPat_iff_prv`: RCA₀ derives `foPat ⟺ foSent`**, the same for the terms over c, g, h, f.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatM
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 Ktc Kcn Uni

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem good_congr {T : 𝔐.N → Prop} {E E' : 𝔐.N → 𝔐.N → Prop} (h : ∀ s t, T s → T t → (E s t ↔ E' s t)) : GoodPairs {t | T t} E ↔ GoodPairs {t | T t} E' :=
  ⟨fun w F f d => let ⟨i, j, l, k⟩ := w F f d; ⟨i, j, l, (h _ _ (d i) (d j)).mp k⟩, fun w F f d => let ⟨i, j, l, k⟩ := w F f d; ⟨i, j, l, (h _ _ (d i) (d j)).mpr k⟩⟩
theorem foPat_model : (GoodPairs {t : 𝔐.N | Fou t} fun s t => CovM (W s) (W t)) ↔ GoodPairs {t : 𝔐.N | Fou t} Emb := good_congr fun _ _ => cov_iff_emb
theorem gfPat_model : (GoodPairs {t : 𝔐.N | Tgf t} fun s t => CovM (W s) (W t)) ↔ GoodPairs {t : 𝔐.N | Tgf t} Emb := good_congr fun _ _ a b => cov_iff_emb (gf_fo a) (gf_fo b)
end
/-- **RCA₀ derives: covering for the patterns of the terms over c, g, h, f is equivalent to Kruskal's theorem for these terms.** -/
theorem foPat_iff_prv : Prv RCA (foPat ⟺ foSent) := (dFoP.iff dGfo).prv fun _ _ => foPat_model
/-- **The same for the terms over c, g, f.** -/
theorem gfPat_iff_prv : Prv RCA (gfPat ⟺ gfSent) := (dGfP.iff dGgf).prv fun _ _ => gfPat_model
/-- **RCA₀ derives: covering for the patterns of the terms over c, g, f holds iff no sequence of canonical codes descends.** -/
theorem gfPat_nd_prv : Prv RCA (gfPat ⟺ ndSent) := (dGfP.iff dNd).prv fun 𝔐 _ => gfPat_model.trans (gf_nd_model 𝔐)
end LogicUnity.CrossRepo.WeakBase.PatM
