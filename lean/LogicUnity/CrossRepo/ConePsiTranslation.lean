import LogicUnity.CrossRepo.Gain2SvoExact
import LogicUnity.CrossRepo.Gain2Omega2Upper
import LogicUnity.CrossRepo.BOCalibrationEndpoint
import LogicUnity.CrossRepo.StepwiseCollapsingSemantics

/-!
# CONE: Translation of `gain 2 = psiS svoOmega 0` and Uniform Floor-Step Rule

Advances `ROADMAP.md` active target `CONE` on two fronts:

1. **Exact collapsing translation of `Gain2SvoExact.gain2_eq_psiS_svoOmega`:**
   - Proves `deriv_lt_omega2`, `epsilon_lt_omega2`, `band_lt_omega2`, and `sec_lt_omega2`:
     every finite-arity Veblen function `Sec m f α` over a normal positive function preserving
     `< Ω₂` also preserves `< Ω₂` (`ω₂`).
   - Concludes `Ω₁ < svoOmega ∧ svoOmega < Ω₂`, so `svoOmega` lies strictly below `Ω₂`.
   - Combines `Gain2SvoExact.gain2_eq_psiS_svoOmega` and `Gain2Omega2Upper.gain2_sandwich_omega2`:
     every `O13Gain2.psi t 0` (for arbitrary `t : O`) lies strictly below `psiS svoOmega 0`,
     while `psiS svoOmega 0 ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 < Ω₁`.
   - Verifies the single-level `StepwiseCollapsingSyntax.Primitive` properties of `t ↦ psiS t 0`
     (band `1 ≤ psiS t 0 < Ω₁`, additive principality, and `E (psiS t 0)`).

2. **Uniform floor-step rule (`FloorUpperRule`, `FloorLowerRule`, `ConeWitness`):**
   - Formulates the exact uniform-in-the-floor inductive rule taking a bound/witness for
     `BOCalibrationEndpoint.fundamentalGain m = gain (2^(m+1))` to the next floor `m + 1`.
   - Connects it directly to `BOCalibrationEndpoint.calibration_iff`, yielding both exact
     calibration (`HasRankRaw Named.bo target`) and exact refutation lemmas.
   - Instantiates the base case `m = 0` with `L 0 = U 0 = psiS svoOmega 0`.

Scope note: This file does NOT prove an inductive step from `gain (2^(m+1))` to `gain (2^(m+2))`;
it provides the verified translation of the `m = 0` collapse (`gain 2 = psiS svoOmega 0`) and
the uniform floor-step framework for `CONE`.
-/

namespace LogicUnity.CrossRepo.ConePsiTranslation

open Ordinal Order
open O6Gain2 (E)
open O13Gain2 (Ω band bandNormal bandE)
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  rangeHierarchy_limit higherDerivative higherDerivative_step)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec sec_zero)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (sec_normal sec_pos sec_eq_rangeHierarchy)
open LogicUnity.CrossRepo.Gain2SvoCollapse (HullS ReflectS psiS psiSSpec svoOmega band_pos
  psiS_sec_lt_psiS_svoOmega)
open LogicUnity.CrossRepo.Gain2SvoExact (gain2_eq_psiS_svoOmega svoOmega_E omega_lt_svoOmega)
open LogicUnity.CrossRepo.Gain2Omega2Upper (Ω₁ Ω₂ band2 psi0 psi1 omega1_lt_omega2
  omega2_pos lt_omega2_iff_card_lt iSup_lt_omega2 omega2Pow omega2Succ gain2_sandwich_omega2)
open LogicUnity.CrossRepo.BOCutSeries (gain)
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain calibration_iff
  bo_rank_exact_fundamental_gains)
open LogicUnity.TrackA.Raw (HasRankRaw hasRankRaw_unique)
open scoped Ordinal Cardinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Exact Cardinal & Collapsing Placement of `psiS svoOmega 0` -/

section Placement

private theorem add_lt_omega2 {x y : O} (hx : x < Ω₂) (hy : y < Ω₂) : x + y < Ω₂ := by
  rw [lt_omega2_iff_card_lt, card_add]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 2)
    (lt_omega2_iff_card_lt.mp hx) (lt_omega2_iff_card_lt.mp hy)

private theorem aleph0_lt_aleph2 : (ℵ₀ : Cardinal.{0}) < ℵ_ (2 : Ordinal.{0}) := by
  rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr (by norm_num)

private theorem iSup_nat_lt_omega2 {f : ℕ → O} (hf : ∀ n, f n < Ω₂) : (⨆ n, f n) < Ω₂ :=
  iSup_lt_omega2 (by rw [Cardinal.mk_nat]; simp) hf

private theorem iSup_iter_lt_omega2 {h : O → O} (hh : ∀ x < Ω₂, h x < Ω₂)
    {start : O} (hs : start < Ω₂) : (⨆ n : ℕ, h^[n] start) < Ω₂ :=
  iSup_nat_lt_omega2 fun n => by
    induction n with
    | zero => exact hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact hh _ ih

/-- If `up : O → O` is strictly monotone into `S`, then `enumOrd S α ≤ up α` for all `α`. -/
private theorem enumOrd_le_of_strictMono {S : Set O} {up : O → O}
    (hs : StrictMono up) (hmem : ∀ α, up α ∈ S) (α : O) : enumOrd S α ≤ up α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    exact enumOrd_le_of_forall_lt (hmem α) (fun a ha => (ih a ha).trans_lt (hs ha))

/-- Closure of `Ω₂` under `enumOrd` of any set that contains a fixed-point picker
preserving `< Ω₂`. -/
private theorem enumOrd_lt_omega2_of_picker {S : Set O} (pick : O → O)
    (hpick_ge : ∀ s, s ≤ pick s) (hpick_mem : ∀ s, pick s ∈ S)
    (hpick_lt : ∀ s < Ω₂, pick s < Ω₂)
    (hclosed : ∀ {c : O}, IsSuccLimit c → ∀ f : O → O, (∀ γ < c, f γ ∈ S) →
      (⨆ γ : Set.Iio c, f γ.1) ∈ S)
    {β : O} (hβ : β < Ω₂) : enumOrd S β < Ω₂ := by
  let up : O → O := fun α =>
    Ordinal.limitRecOn α (pick 0) (fun _ x => pick (x + 1))
      (fun c _ ih => ⨆ γ : Set.Iio c, ih γ.1 γ.2)
  have hup_zero : up 0 = pick 0 := limitRecOn_zero ..
  have hup_succ : ∀ α, up (α + 1) = pick (up α + 1) := fun α => limitRecOn_add_one ..
  have hup_lim : ∀ c, IsSuccLimit c → up c = ⨆ γ : Set.Iio c, up γ.1 :=
    fun c hl' => limitRecOn_limit _ _ _ _ hl'
  have hup_strict : StrictMono up := by
    intro a b hab
    induction b using Ordinal.limitRecOn with
    | zero => exact (not_lt_zero hab).elim
    | add_one c ih =>
      rw [hup_succ]
      rcases (lt_add_one_iff.mp hab).eq_or_lt with rfl | hac
      · exact (lt_add_one _).trans_le (hpick_ge _)
      · exact (ih hac).trans ((lt_add_one _).trans_le (hpick_ge _))
    | limit c hlim ih =>
      rw [hup_lim c hlim]
      have ha1 : a + 1 < c := hlim.add_one_lt hab
      exact (ih (a + 1) ha1 (lt_add_one a)).trans_le
        (Ordinal.le_iSup (fun γ : Set.Iio c => up γ.1) ⟨a + 1, ha1⟩)
  have hup_mem : ∀ α, up α ∈ S := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero => rw [hup_zero]; exact hpick_mem 0
    | add_one c _ => rw [hup_succ]; exact hpick_mem _
    | limit c hlim ih => rw [hup_lim c hlim]; exact hclosed hlim up ih
  have hup_lt : ∀ α < Ω₂, up α < Ω₂ := by
    intro α hα
    induction α using Ordinal.limitRecOn with
    | zero => rw [hup_zero]; exact hpick_lt 0 omega2_pos
    | add_one c ih =>
      rw [hup_succ]
      exact hpick_lt _ (omega2Succ (ih ((lt_add_one c).trans hα)))
    | limit c hlim ih =>
      rw [hup_lim c hlim]
      apply iSup_lt_omega2
      · rw [Cardinal.mk_Iio_ordinal]
        exact Cardinal.lift_lt.mpr (lt_omega2_iff_card_lt.mp hα)
      · intro γ; exact ih γ.1 γ.2 (γ.2.trans hα)
  exact (enumOrd_le_of_strictMono hup_strict hup_mem β).trans_lt (hup_lt β hβ)

/-- The derivative of any normal function preserving `< Ω₂` also preserves `< Ω₂`. -/
theorem deriv_lt_omega2 {h : O → O} (hn : IsNormal h)
    (hh : ∀ x < Ω₂, h x < Ω₂) {β : O} (hβ : β < Ω₂) : deriv h β < Ω₂ := by
  rw [Ordinal.deriv_eq_enumOrd hn]
  let pick (s : O) : O := ⨆ n : ℕ, h^[n] s
  refine enumOrd_lt_omega2_of_picker (S := Function.fixedPoints h) pick
    (fun s => Ordinal.le_iSup (fun n : ℕ => h^[n] s) 0)
    (fun s => by
      change h (pick s) = pick s
      refine le_antisymm ?_ hn.strictMono.le_apply
      rw [hn.map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      have : h (h^[n] s) = h^[n + 1] s := (Function.iterate_succ_apply' h n s).symm
      rw [this]
      exact Ordinal.le_iSup (fun m : ℕ => h^[m] s) (n + 1))
    (fun s hs => iSup_iter_lt_omega2 hh hs)
    (fun {c} hlim f hf => by
      haveI : Nonempty (Set.Iio c) := ⟨⟨0, hlim.pos⟩⟩
      show h (⨆ γ : Set.Iio c, f γ.1) = ⨆ γ : Set.Iio c, f γ.1
      rw [hn.map_iSup Ordinal.bddAbove_of_small]
      congr 1; funext γ; exact hf γ.1 γ.2)
    hβ

/-- Closure of `Ω₂` under `ε`-numbers: if `γ < Ω₂`, then `ε_ γ < Ω₂`. -/
theorem epsilon_lt_omega2 {γ : O} (hγ : γ < Ω₂) : ε_ γ < Ω₂ := by
  rw [epsilon_eq_deriv]
  exact deriv_lt_omega2 (isNormal_opow one_lt_omega0) (fun _ hx => omega2Pow hx) hγ

theorem band_lt_omega2 {i : O} (hi : i < Ω₂) : band i < Ω₂ :=
  epsilon_lt_omega2 (add_lt_omega2 omega1_lt_omega2 hi)

/-- Closure of `Ω₂` under `enumOrd` of the intersection of `< Ω₂`-many normal ranges
preserving `< Ω₂`. -/
private theorem enumOrd_inter_lt_omega2 {l : O} (hl : l < Ω₂) (g : O → O → O)
    (hn : ∀ j < l, IsNormal (g j)) (hbd : ∀ j < l, ∀ x < Ω₂, g j x < Ω₂)
    {β : O} (hβ : β < Ω₂) :
    enumOrd {z | ∀ j < l, z ∈ Set.range (g j)} β < Ω₂ := by
  let step (x : O) : O := ⨆ j : Set.Iio l, g j.1 x
  have hstep_lt : ∀ x < Ω₂, step x < Ω₂ := fun x hx =>
    iSup_lt_omega2 (by
      rw [Cardinal.mk_Iio_ordinal]
      exact Cardinal.lift_lt.mpr (lt_omega2_iff_card_lt.mp hl))
      (fun j => hbd j.1 j.2 x hx)
  let pick (s : O) : O := ⨆ n : ℕ, step^[n] s
  refine enumOrd_lt_omega2_of_picker (S := {z | ∀ j < l, z ∈ Set.range (g j)}) pick
    (fun s => Ordinal.le_iSup (fun n : ℕ => step^[n] s) 0)
    (fun s j hj => ⟨pick s, le_antisymm
      (by
        rw [(hn j hj).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le; intro n
        have h1 : g j (step^[n] s) ≤ step (step^[n] s) :=
          Ordinal.le_iSup (fun i : Set.Iio l => g i.1 (step^[n] s)) ⟨j, hj⟩
        rw [← Function.iterate_succ_apply' step n s] at h1
        exact h1.trans (Ordinal.le_iSup (fun m : ℕ => step^[m] s) (n + 1)))
      (hn j hj).strictMono.le_apply⟩)
    (fun s hs => iSup_iter_lt_omega2 hstep_lt hs)
    (fun {c} hlim f hf j hj => by
      haveI : Nonempty (Set.Iio c) := ⟨⟨0, hlim.pos⟩⟩
      choose y hy using fun γ : Set.Iio c => hf γ.1 γ.2 j hj
      refine ⟨⨆ γ : Set.Iio c, y γ, ?_⟩
      rw [(hn j hj).map_iSup Ordinal.bddAbove_of_small]
      congr 1; funext γ; exact hy γ)
    hβ

/-- Closure of `Ω₂` under `Sec m f α` for all finite arities `m : ℕ` and `α, β < Ω₂`. -/
theorem sec_lt_omega2 : ∀ (m : ℕ) {f : O → O}, IsNormal f → 0 < f 0 →
    (∀ x < Ω₂, f x < Ω₂) → ∀ {α : O}, α < Ω₂ → ∀ {β : O}, β < Ω₂ → Sec m f α β < Ω₂
  | 0, f, hn, hp, hbd, α, hα, β, hβ => by
    have hstep : ∀ γ, γ < Ω₂ → ∀ δ, δ < Ω₂ → veblenWith f γ δ < Ω₂ := by
      intro γ hγ
      induction γ using Ordinal.limitRecOn with
      | zero =>
        intro δ hδ
        rw [veblenWith_zero]; exact hbd δ hδ
      | add_one γ' ih =>
        intro δ hδ
        have hγ' : γ' < Ω₂ := (lt_add_one γ').trans hγ
        rw [veblenWith_add_one hn γ']
        exact deriv_lt_omega2 (isNormal_veblenWith hn γ') (fun x hx => ih hγ' x hx) hδ
      | limit γ' hlim ih =>
        intro δ hδ
        have hne : γ' ≠ 0 := hlim.pos.ne'
        have hrec : veblenWith f γ' δ =
            enumOrd (⋂ x : Set.Iio γ', Function.fixedPoints (veblenWith f x.1)) δ := by
          rw [veblenWith_of_ne_zero f hne,
            derivFamily_eq_enumOrd (fun x : Set.Iio γ' => isNormal_veblenWith hn x.1)]
        rw [hrec]
        let step (x : O) : O := ⨆ j : Set.Iio γ', veblenWith f j.1 x
        have hstep_lt : ∀ x < Ω₂, step x < Ω₂ := fun x hx =>
          iSup_lt_omega2 (by
            rw [Cardinal.mk_Iio_ordinal]
            exact Cardinal.lift_lt.mpr (lt_omega2_iff_card_lt.mp hγ))
            (fun j => ih j.1 j.2 (j.2.trans hγ) x hx)
        let pick (s : O) : O := ⨆ n : ℕ, step^[n] s
        refine enumOrd_lt_omega2_of_picker
          (S := ⋂ x : Set.Iio γ', Function.fixedPoints (veblenWith f x.1)) pick
          (fun s => Ordinal.le_iSup (fun n : ℕ => step^[n] s) 0)
          (fun s => Set.mem_iInter.mpr fun j => le_antisymm
            (by
              rw [(isNormal_veblenWith hn j.1).map_iSup Ordinal.bddAbove_of_small]
              apply Ordinal.iSup_le; intro n
              have h1 : veblenWith f j.1 (step^[n] s) ≤ step (step^[n] s) :=
                Ordinal.le_iSup (fun i : Set.Iio γ' => veblenWith f i.1 (step^[n] s)) j
              rw [← Function.iterate_succ_apply' step n s] at h1
              exact h1.trans (Ordinal.le_iSup (fun m : ℕ => step^[m] s) (n + 1)))
            (isNormal_veblenWith hn j.1).strictMono.le_apply)
          (fun s hs => iSup_iter_lt_omega2 hstep_lt hs)
          (fun {c} hc f' hf' => Set.mem_iInter.mpr fun j => by
            haveI : Nonempty (Set.Iio c) := ⟨⟨0, hc.pos⟩⟩
            show veblenWith f j.1 (⨆ β : Set.Iio c, f' β.1) = ⨆ β : Set.Iio c, f' β.1
            rw [(isNormal_veblenWith hn j.1).map_iSup Ordinal.bddAbove_of_small]
            congr 1; funext β
            exact Set.mem_iInter.mp (hf' β.1 β.2) j)
          hδ
    exact hstep α hα β hβ
  | m + 1, f, hn, hp, hbd, α, hα, β, hβ => by
    have hstep : ∀ γ, γ < Ω₂ → ∀ δ, δ < Ω₂ → Sec (m + 1) f γ δ < Ω₂ := by
      intro γ hγ
      induction γ using Ordinal.limitRecOn with
      | zero =>
        intro δ hδ
        rw [sec_zero (m + 1) hn hp]; exact hbd δ hδ
      | add_one γ' ih =>
        intro δ hδ
        have hγ' : γ' < Ω₂ := (lt_add_one γ').trans hγ
        have hprev : ∀ x < Ω₂, Sec (m + 1) f γ' x < Ω₂ := fun x hx => ih hγ' x hx
        have hdiag : ∀ ξ < Ω₂, Sec m (Sec (m + 1) f γ') ξ 0 < Ω₂ :=
          fun ξ hξ => sec_lt_omega2 m (sec_normal (m + 1) hn hp γ')
            (sec_pos (m + 1) hn hp γ') hprev hξ omega2_pos
        rw [RnSmallVeblenOrdinal.sec_succ_eq m hn hp γ']
        exact deriv_lt_omega2
          (RnSmallVeblenOrdinal.sec_diag_normal m (sec_normal (m + 1) hn hp γ')
            (sec_pos (m + 1) hn hp γ')) hdiag hδ
      | limit γ' hlim ih =>
        intro δ hδ
        have hrec : Sec (m + 1) f γ' δ =
            enumOrd {z | ∀ j < γ', z ∈ Set.range (Sec (m + 1) f j)} δ := by
          have e := congrFun (sec_eq_rangeHierarchy m hn hp γ') δ
          rw [rangeHierarchy_limit _ _ hlim] at e
          simpa [sec_eq_rangeHierarchy m hn hp] using e
        rw [hrec]
        exact enumOrd_inter_lt_omega2 hγ (Sec (m + 1) f)
          (fun j _ => sec_normal (m + 1) hn hp j)
          (fun j hj x hx => ih j hj (hj.trans hγ) x hx) hδ
    exact hstep α hα β hβ

/-- The Small Veblen Ordinal above `Ω₁` satisfies `Ω₁ < svoOmega < Ω₂`. -/
theorem svoOmega_between_omega1_omega2 : Ω₁ < svoOmega ∧ svoOmega < Ω₂ := by
  refine ⟨omega_lt_svoOmega, ?_⟩
  unfold svoOmega
  apply iSup_nat_lt_omega2
  intro m
  have h1 : (1 : O) < Ω₂ := (show (1 : O) < ω by norm_num).trans
    (omega0_lt_omega_one.trans omega1_lt_omega2)
  exact sec_lt_omega2 m bandNormal band_pos (fun _ hi => band_lt_omega2 hi) h1 omega2_pos

theorem svoOmega_ne_omega2 : svoOmega ≠ Ω₂ :=
  svoOmega_between_omega1_omega2.2.ne

/-- Exact single-level `StepwiseCollapsingSyntax.Primitive` properties for `t ↦ psiS t 0`:
it lands in `[1, Ω₁)` and is additively principal (in fact an `ε`-number). -/
theorem psiS_zero_primitive_laws (t : O) :
    (1 : O) ≤ psiS t 0 ∧ psiS t 0 < Ω₁ ∧ E (psiS t 0) ∧
      Ordinal.IsPrincipal (· + ·) (psiS t 0) := by
  have hs := psiSSpec t (omega_pos 1)
  have h1 : (1 : O) ≤ psiS t 0 := by simpa using Order.add_one_le_of_lt hs.1
  exact ⟨h1, hs.2.1, hs.2.2.e, hs.2.2.e ▸ isPrincipal_add_omega0_opow (psiS t 0)⟩

/-- Exact translated sandwich for `gain 2 = psiS svoOmega 0`:
strictly above every `O13Gain2.psi t 0` and strictly below `psi0 Ω₂ 0 < Ω₁`,
with collapsing index `Ω₁ < svoOmega < Ω₂`. -/
theorem psiS_svoOmega_translated_sandwich :
    fundamentalGain 0 = psiS svoOmega 0 ∧
    (∀ t : O, O13Gain2.psi t 0 < psiS svoOmega 0) ∧
    (∀ m : ℕ, psiS (Sec m band 1 0) 0 < psiS svoOmega 0) ∧
    psiS svoOmega 0 ≤ psi0 (psi1 (band2 (band2 1)) Ω₁) 0 ∧
    psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 ∧
    psi0 Ω₂ 0 < Ω₁ ∧
    Ω₁ < svoOmega ∧ svoOmega < Ω₂ ∧
    E (psiS svoOmega 0) ∧ E svoOmega := by
  have hg : fundamentalGain 0 = psiS svoOmega 0 := by
    change gain 2 = psiS svoOmega 0; exact gain2_eq_psiS_svoOmega
  have hs := gain2_sandwich_omega2
  have hE : E (psiS svoOmega 0) := (psiSSpec svoOmega (omega_pos 1)).2.2.e
  exact ⟨hg,
    fun t => by rw [← gain2_eq_psiS_svoOmega]; exact (hs t).1,
    fun m => psiS_sec_lt_psiS_svoOmega m,
    by rw [← gain2_eq_psiS_svoOmega]; exact (hs 0).2.1,
    (hs 0).2.2.1,
    (hs 0).2.2.2,
    svoOmega_between_omega1_omega2.1,
    svoOmega_between_omega1_omega2.2,
    hE,
    svoOmega_E⟩

/-- `psiS svoOmega 0` is strictly below `D₀(Ω₂) = psi0 Ω₂ 0`, so it is not equal to `psi0 Ω₂ 0`. -/
theorem psiS_svoOmega_lt_psi0_omega2 : psiS svoOmega 0 < psi0 Ω₂ 0 := by
  have h := psiS_svoOmega_translated_sandwich
  exact h.2.2.2.1.trans_lt h.2.2.2.2.1

theorem psiS_svoOmega_ne_psi0_omega2 : psiS svoOmega 0 ≠ psi0 Ω₂ 0 :=
  psiS_svoOmega_lt_psi0_omega2.ne

end Placement

/-! ### Section 2: Uniform Floor-Step Rule for `CONE` -/

section FloorRules

/-- A uniform-in-the-floor upper-bound induction rule for `fundamentalGain m = gain (2^(m+1))`. -/
structure FloorUpperRule (U : ℕ → O) : Prop where
  base : fundamentalGain 0 ≤ U 0
  step : ∀ m : ℕ, fundamentalGain m ≤ U m → fundamentalGain (m + 1) ≤ U (m + 1)

theorem FloorUpperRule.bound {U : ℕ → O} (h : FloorUpperRule U) :
    ∀ m : ℕ, fundamentalGain m ≤ U m
  | 0 => h.base
  | m + 1 => h.step m (h.bound m)

theorem FloorUpperRule.bo_le_iSup {U : ℕ → O} (h : FloorUpperRule U) {a : O}
    (hr : HasRankRaw Named.bo a) : a ≤ ⨆ m, U m := by
  have heq := hasRankRaw_unique bo_rank_exact_fundamental_gains hr
  rw [← heq]
  exact Ordinal.iSup_le fun m => (h.bound m).trans (Ordinal.le_iSup U m)

theorem FloorUpperRule.bo_le_target {U : ℕ → O} {target : O} (h : FloorUpperRule U)
    (ht : ∀ m, U m ≤ target) {a : O} (hr : HasRankRaw Named.bo a) : a ≤ target :=
  (h.bo_le_iSup hr).trans (Ordinal.iSup_le ht)

/-- A uniform-in-the-floor lower-bound (witness) induction rule for `fundamentalGain m`. -/
structure FloorLowerRule (L : ℕ → O) : Prop where
  base : L 0 ≤ fundamentalGain 0
  step : ∀ m : ℕ, L m ≤ fundamentalGain m → L (m + 1) ≤ fundamentalGain (m + 1)

theorem FloorLowerRule.bound {L : ℕ → O} (h : FloorLowerRule L) :
    ∀ m : ℕ, L m ≤ fundamentalGain m
  | 0 => h.base
  | m + 1 => h.step m (h.bound m)

theorem FloorLowerRule.iSup_le_bo {L : ℕ → O} (h : FloorLowerRule L) {a : O}
    (hr : HasRankRaw Named.bo a) : (⨆ m, L m) ≤ a := by
  have heq := hasRankRaw_unique bo_rank_exact_fundamental_gains hr
  rw [← heq]
  exact Ordinal.iSup_le fun m => (h.bound m).trans (Ordinal.le_iSup fundamentalGain m)

/-- Combined two-sided floor witness bracketing `fundamentalGain m` between `L m` and `U m`. -/
structure FloorWitnessRule (L U : ℕ → O) : Prop where
  base : L 0 ≤ fundamentalGain 0 ∧ fundamentalGain 0 ≤ U 0
  step : ∀ m : ℕ, (L m ≤ fundamentalGain m ∧ fundamentalGain m ≤ U m) →
    (L (m + 1) ≤ fundamentalGain (m + 1) ∧ fundamentalGain (m + 1) ≤ U (m + 1))

theorem FloorWitnessRule.bound {L U : ℕ → O} (h : FloorWitnessRule L U) :
    ∀ m : ℕ, L m ≤ fundamentalGain m ∧ fundamentalGain m ≤ U m
  | 0 => h.base
  | m + 1 => h.step m (h.bound m)

theorem FloorWitnessRule.toUpper {L U : ℕ → O} (h : FloorWitnessRule L U) :
    FloorUpperRule U :=
  ⟨h.base.2, fun m _ => (h.bound (m + 1)).2⟩

theorem FloorWitnessRule.toLower {L U : ℕ → O} (h : FloorWitnessRule L U) :
    FloorLowerRule L :=
  ⟨h.base.1, fun m _ => (h.bound (m + 1)).1⟩

/-- If uniform upper and lower floor rules bracket `fundamentalGain` below `target` and
cofinally inside `target`, then `HasRankRaw Named.bo target`. -/
theorem cone_calibration_of_rules {L U : ℕ → O} {target : O}
    (hU : FloorUpperRule U) (hL : FloorLowerRule L)
    (hUp : ∀ m, U m ≤ target) (hLow : ∀ x < target, ∃ m, x < L m) :
    HasRankRaw Named.bo target := by
  rw [calibration_iff]
  exact ⟨fun m => (hU.bound m).trans (hUp m), fun x hx =>
    let ⟨m, hm⟩ := hLow x hx
    ⟨m, hm.trans_le (hL.bound m)⟩⟩

/-- Refutation criterion: a single floor gain above `target` refutes `B = target`. -/
theorem cone_refute_of_gain_above {target : O} (h : ∃ m, target < fundamentalGain m) :
    ¬ HasRankRaw Named.bo target := by
  intro hr
  obtain ⟨m, hm⟩ := h
  exact hm.not_ge (((calibration_iff target).mp hr).1 m)

/-- Refutation criterion: a uniform upper bound strictly bounded below `target` refutes
`B = target`. -/
theorem cone_refute_of_upper_below {U : ℕ → O} {target : O} (hU : FloorUpperRule U)
    (h : ∃ x < target, ∀ m, U m ≤ x) : ¬ HasRankRaw Named.bo target := by
  intro hr
  obtain ⟨x, hx, hbd⟩ := h
  obtain ⟨m, hm⟩ := ((calibration_iff target).mp hr).2 x hx
  exact hm.not_ge ((hU.bound m).trans (hbd m))

/-- Verified base case `m = 0` for `CONE`: exact equality `fundamentalGain 0 = psiS svoOmega 0`. -/
theorem cone_base_exact_svo :
    psiS svoOmega 0 ≤ fundamentalGain 0 ∧ fundamentalGain 0 ≤ psiS svoOmega 0 := by
  have heq : fundamentalGain 0 = psiS svoOmega 0 := by
    change gain 2 = psiS svoOmega 0; exact gain2_eq_psiS_svoOmega
  exact ⟨heq.symm.le, heq.le⟩

/-- Verified base-case upper bound against `D₀(Ω₂) = psi0 Ω₂ 0`. -/
theorem cone_base_upper_psi0_omega2 : fundamentalGain 0 ≤ psi0 Ω₂ 0 := by
  change gain 2 ≤ psi0 Ω₂ 0
  rw [gain2_eq_psiS_svoOmega]
  exact psiS_svoOmega_lt_psi0_omega2.le

end FloorRules

#print axioms deriv_lt_omega2
#print axioms epsilon_lt_omega2
#print axioms band_lt_omega2
#print axioms sec_lt_omega2
#print axioms svoOmega_between_omega1_omega2
#print axioms psiS_zero_primitive_laws
#print axioms psiS_svoOmega_translated_sandwich
#print axioms psiS_svoOmega_lt_psi0_omega2
#print axioms cone_calibration_of_rules
#print axioms cone_refute_of_gain_above
#print axioms cone_refute_of_upper_below
#print axioms cone_base_exact_svo
#print axioms cone_base_upper_psi0_omega2

end LogicUnity.CrossRepo.ConePsiTranslation
