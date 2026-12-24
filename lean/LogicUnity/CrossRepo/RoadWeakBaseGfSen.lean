import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalSen
import LogicUnity.CrossRepo.GeminiWeakBaseAnyStepCover
import LogicUnity.CrossRepo.RoadWeakBaseLopSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilSen
import LogicUnity.CrossRepo.RoadWeakBaseGtsHilSen
import LogicUnity.CrossRepo.RoadWeakBaseKpiMain

/-!
# WEAK BASE: Kruskal's theorem for one constant and symbols with 1 and 3 places in place of KT(Σ)

`gfSent`: each sequence of terms over one constant c, g (one place) and f (three places) has t_i embedded in t_j for some i < j. RCA₀ derives `gfSent ⟹ ndSent` (`gf_nd_prv`: no sequence of canonical codes descends).

* **`nd_stp0WO_prv`: RCA₀ derives that `ndSent` is equivalent to `stp0WOSent`**: the canonical tapes over ε are well-ordered iff over every base step with a constant number of rows, not 0, the canonical tapes are.
* **`gf_stp0WO_prv`, `gf_stpWO_prv`**: so `gfSent` is enough for every base step, where `kt_stp0WO_prv` (Gemini) uses KT(Σ).
* `gf_phi_prv`, `gf_gam_prv`, `gf_pa_prv`, `gf_u2_prv`: what earlier modules derive from `ndSent`, now from `gfSent`.
* `kt_gf_prv`: KT(Σ) implies `gfSent`. **`pi1_gf`**: Π¹₁-CA₀ derives `gfSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn WoK Kpi
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (paSent dPa)
open LogicUnity.CrossRepo.WeakBase.Gts.Hil (u2Sent dU2)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- No descent of canonical codes, in every model of RCA₀: the statement of `ndSent`. -/
abbrev NdC (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)
/-- **If no sequence of canonical codes descends, the canonical tapes over each base step are a well-order.** -/
theorem tp_WO_of_nd (w : NdC 𝔐) (S : AnyStep.Base0 𝔐) : WO {U | AnyStep.Tp S U} (relSet (AnyStep.tLt S)) :=
  { AnyStep.tp_Lin S with
    nd := by
      rintro ⟨F, f, -, d⟩
      have d' (n : 𝔐.N) : AnyStep.tLt S (f.val (n + 1)) (f.val n) := mem_relSet.mp (d n)
      obtain ⟨G, g, h⟩ := AnyStep.sources (S := S) f fun n => by obtain ⟨-, q, -, k, -, e, -⟩ := d' n; exact ⟨q, k, e⟩
      refine src_code.mpr w ⟨G, g, fun n => (h n).1, fun n => ?_⟩
      have := d' n
      rw [← (h n).2, ← (h (n + 1)).2] at this
      exact (AnyStep.tLt_prt (h _).1 (h _).1).mp this }
/-- The same for the steps of `RoadWeakBaseBat*` (row 0 is given there). -/
theorem bat_WO_of_nd (w : NdC 𝔐) (S : Bat.Base 𝔐) : WO {U | Bat.Tp S U} (relSet (Bat.tLt S)) := by
  have a : AnyStep.Tp (AnyStep.Base0.ofBase S) = Bat.Tp S := by funext U; simp only [AnyStep.Tp, Bat.Tp, AnyStep.prt_ofBase]
  have b : AnyStep.tLt (AnyStep.Base0.ofBase S) = Bat.tLt S := by funext U V; simp only [AnyStep.tLt, Bat.tLt, AnyStep.prt_ofBase]
  rw [← a, ← b]; exact tp_WO_of_nd w _
/-- **If the canonical tapes over one base step are a well-order, no sequence of canonical codes descends.** -/
theorem nd_of_tp_WO (S : AnyStep.Base0 𝔐) (w : WO {U | AnyStep.Tp S U} (relSet (AnyStep.tLt S))) : NdC 𝔐 := by
  rintro ⟨F, f, c, d⟩
  obtain ⟨a, b, o, -⟩ := AnyStep.carry S
  obtain ⟨G, g, e⟩ := comp_fun (g := fun U => AnyStep.prt S (srcT U)) f a
  exact w.nd ⟨G, g, fun n => by rw [e]; exact b _ (c n), fun n => mem_relSet.mpr (by rw [e, e]; exact (o _ _ (c _) (c _)).1.mp (d n))⟩
end

/-- **RCA₀ derives: no sequence of canonical codes descends iff the canonical tapes over every base step with a constant number of rows, not 0, are a well-order.** -/
theorem nd_stp0WO_prv : Prv RCA (ndSent ⟺ stp0WOSent) := (dNd.iff dStp0WO).prv fun 𝔐 _ =>
  ⟨fun w _ _ => tp_WO_of_nd w _, fun w => by
    obtain ⟨X, h, e⟩ := st0_onto (AnyStep.eps 𝔐)
    exact nd_of_tp_WO _ (w X h)⟩
/-- `gfSent ⟹ stpWOSent`: the same for steps with two rows more, the form of `kt_stpWO_prv`. -/
theorem gf_stpWO_prv : Prv RCA (gfSent ⟹ stpWOSent) := prv_imp dGgf dStpWO fun _ _ w _ _ => bat_WO_of_nd (nd_of_gf w) _
/-- **RCA₀ derives: Kruskal's theorem for one constant and symbols with 1 and 3 places implies that over every base step the canonical tapes are a well-order.** -/
theorem gf_stp0WO_prv : Prv RCA (gfSent ⟹ stp0WOSent) := prv_imp dGgf dStp0WO fun _ _ w _ _ => tp_WO_of_nd (nd_of_gf w) _

/-- RCA₀ derives: the same case implies that no sequence of notations below φ(1,0,0,0) descends. -/
theorem gf_phi_prv : Prv RCA (gfSent ⟹ phiSent) := prv_imp dGgf dPhi fun _ _ w => phi_nd_cod (nd_of_gf w)
/-- RCA₀ derives: the same case implies that no sequence of notations below Γ₀ descends. -/
theorem gf_gam_prv : Prv RCA (gfSent ⟹ gamSent) := prv_imp dGgf dGam fun _ _ w => gam_of_phi (phi_nd_cod (nd_of_gf w))
/-- **RCA₀ derives: the same case implies that the usual Peano arithmetic derives no contradiction.** -/
theorem gf_pa_prv : Prv RCA (gfSent ⟹ paSent) := prv_imp dGgf dPa fun 𝔐 _ w ⟨_, hd, b⟩ => Gtz.pat_of_eps (eps_nd_cod (nd_of_gf w)) (Gtz.Hil.hder_bot hd b)
/-- **RCA₀ derives: the same case implies `u2Sent`**, no contradiction in the system with set variables of `RoadWeakBaseGtsHilSen`. -/
theorem gf_u2_prv : Prv RCA (gfSent ⟹ u2Sent) := prv_imp dGgf dU2 fun _ _ w ⟨_, hd, b⟩ => Gts.s_of_gam (gam_of_phi (phi_nd_cod (nd_of_gf w))) (Gts.Hil.hder_bot hd b)

/-- RCA₀ derives: KT(Σ) implies the case of one constant and symbols with 1 and 3 places. -/
theorem kt_gf_prv : Prv RCA (ktSent ⟹ gfSent) := prv_imp dKt dGgf fun _ _ w => good_sub w fun _ h => fu_tr (nt_fu (fo_nt (gf_fo h)))
/-- **Π¹₁-CA₀ derives Kruskal's theorem for one constant and symbols with 1 and 3 places.** -/
theorem pi1_gf : Prv PI1 gfSent := pi1_mp kt_gf_prv pi1_kt

end
end LogicUnity.CrossRepo.WeakBase.Uni

#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nd_stp0WO_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_stp0WO_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_stpWO_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_phi_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_gam_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_pa_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_u2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kt_gf_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.pi1_gf
