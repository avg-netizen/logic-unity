from port import r,X
s=open(X+'SwapOrdSen.lean').read()
a=s.index('/-- **From M to terms**'); b=s.index('/-! ### M as one class'); t=s[a:b]
t=r(t,'**From M to terms**: if no sequence in M descends, then each sequence of terms over c, g, h, f has','**From F to terms**: if no sequence in F descends, then each sequence of terms over c, g, h, k, f has')
for x,y in (('fo_of_mo','fu_of_ft'),('Mo (','Ft ('),('Fou','Fu'),('sig_noK','sig_all'),('top4','top5'),('quo_mem4','quo_mem5'),('V_quo4','V_quo5'),('(mo_V _)','(ft_V _)')): assert x in t,x; t=t.replace(x,y)
s='''import LogicUnity.CrossRepo.RoadWeakBaseFuUpVal

/-!
# WEAK BASE, the upper side for all terms over c, g, h, k, f, part 3: the sentences, and the derivation in RCA₀

`fuSent`: Kruskal's theorem for all terms over c, g (one place), h, k (two places), f (three places): each sequence of them has t_i embedded in t_j for some i < j. `ftSent`: no sequence in the system F (`Fto.Ft`) descends.
* **`Uni.ft_fu`: RCA₀ derives `ftSent ⟹ fuSent`.** **`Uni.fu_iff_ft`: RCA₀ derives `fuSent ⟺ ftSent`**, with `Uni.fu_ft_prv`.
* `Uni.fu_model`: the same in every model of RCA₀. `fu_of_ft`: the direction from F to the terms.

Nothing is stated about order types, or about the systems M_Γ and K.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ff
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0 Ktc Kcn Ksw
open Fto (Ft)

set_option autoImplicit false

'''+t+'''end LogicUnity.CrossRepo.WeakBase.Wob.Ff

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc

/-- **In every model of RCA₀**: Kruskal's theorem for all terms over c, g, h, k, f holds iff no sequence in F descends. -/
theorem fu_model (𝔐 : Model.{0}) [RCA0 𝔐] : GoodPairs {t : 𝔐.N | Fu t} Emb ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Fto.Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := ⟨Fto.ft_of_fu, Wob.Ff.fu_of_ft⟩
/-- **RCA₀ derives: if no sequence in F descends, then Kruskal's theorem holds for all terms over c, g, h, k, f.** -/
theorem ft_fu : Prv RCA (ftSent ⟹ fuSent) := prv_imp dFtN dGfu fun 𝔐 _ => (fu_model 𝔐).2
/-- **RCA₀ derives `fuSent ⟺ ftSent`.** -/
theorem fu_iff_ft : Prv RCA (fuSent ⟺ ftSent) := (dGfu.iff dFtN).prv fun 𝔐 _ => fu_model 𝔐

end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ft_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fu_iff_ft
'''
open('RoadWeakBaseFuUpSen.lean','w').write(s)
open('RoadWeakBaseFuUpSep.lean','w').write('''import LogicUnity.CrossRepo.RoadWeakBaseFuUpSen
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdBEnd

/-!
# WEAK BASE: Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from Kruskal's theorem for the terms over c, g, h, k, f, in ACA₀ with induction for all formulas

* **`full_fu`**: ACA₀ with induction for all formulas derives neither `fuSent ⟹ ktSent` nor `fuSent ⟹ kkSent`. No hypothesis.
* **`full_cov`**: nor does it derive KT(Σ) or `kkSent` from `covSent`, the covering of all recognized tapes, or from `ntSent`, since RCA₀ derives both from `fuSent`.
* `tft_fu`: `TFt` (ACA₀, induction for all formulas, transfinite induction along F for all formulas) derives `fuSent`, and neither `kkSent` nor `ktSent`.

From `Gts.OrdBG.full`, where the premise is the well-order of F, and `Uni.ft_fu`. "Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms. Nothing is stated about `ntSent ⟹ fuSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)

/-- **Transfinite induction along F for all formulas gives Kruskal's theorem for all terms over c, g, h, k, f, and not KT(Σ).** -/
theorem tft_fu : Prv TFt Uni.fuSent ∧ ¬ Prv TFt Uni.kkSent ∧ ¬ Prv TFt Uni.ktSent := ⟨tft_mp Uni.ft_fu tft_ft, tft_none (.inl rfl), tft_none (.inr rfl)⟩
/-- **ACA₀ with induction for all formulas derives neither KT(Σ) nor the well-order of K from Kruskal's theorem for all terms over c, g, h, k, f.** -/
theorem full_fu {ψ : Sentence} (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (Uni.fuSent ⟹ ψ) := fun p =>
  tft_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tft p).sound 𝔐 M) (tft_fu.1.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas derives neither KT(Σ) nor the well-order of K from the covering of all recognized tapes.** The same for `ntSent`. -/
theorem full_cov {φ ψ : Sentence} (hφ : φ = Uni.covSent ∨ φ = Uni.ntSent) (hψ : ψ = Uni.kkSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p => by
  have a : Prv TFt φ := by
    rcases hφ with rfl | rfl
    · exact tft_mp Uni.fu_cov_prv tft_fu.1
    · exact tft_mp Uni.covc_between.2.1 tft_fu.1
  exact tft_none hψ (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tft p).sound 𝔐 M) (a.sound 𝔐 M))
end LogicUnity.CrossRepo.WeakBase.Gts.OrdBG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.tft_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.full_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.OrdBG.full_cov
''')
