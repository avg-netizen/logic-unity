import LogicUnity.CrossRepo.Gain2VeblenCollapse

/-!
# Uniform `n`-Layer Ternary Veblen Collapse (`φ(ω, 0, Ω)`) Calibration of `O15Gain2.inner` and `BOCutSeries.gain 2`

Advances Front 1 (`Gain 2` / A-R1131 `Gain2VeblenCollapse`) unconditionally in ZFC by replacing
the fixed 2-layer `(vebΩ, gammaΩ)` hull with a uniform `n`-layer ternary-Veblen collapsing
function `psiT` above `Ω = ω₁` and calibrating the entire `O15Gain2.inner` loop
`dy nu mu n` by uniform induction on `n : ℕ`:

1. **Uniform `n`-layer hierarchy (`F n`, `FΩ n`, `vebΩn n`)**:
   - `F 0 x := ε_ x` (`FΩ 0 β = band β`, `vebΩn 0 α β = vebΩ α β`)
   - `F (n + 1) := deriv (fun α => veblenWith (F n) α 0)` (`FΩ 1 β = gammaΩ β = φ(1, 0, Ω + β)`,
     `FΩ n β = φ(n, 0, Ω + β)` for `n ≥ 1`)
   - `ternaryVeblenOmega := ⨆ n : ℕ, FΩ n 1` (`φ(ω, 0, Ω)`).
2. **Collapsing function `psiT` (`HullT`, `ReflectT`, `psiT`)**:
   Closed under `0`, `< a`, `Ω`, `+`, `ω^·`, and `vebΩn n α β` for all `n : ℕ`.
   Proves `psiV t a ≤ psiT t a`, `psiT_strictMono_of_hull`, and the limit law
   `psiT (⨆ n, FΩ n 1) 0 = ⨆ n, psiT (FΩ n 1) 0`.
3. **Parametric layer-boosting step (`woodTestT_layer_step`)**:
   Uniformly for every `n : ℕ` and `k ≥ 1`, if `C_iter k seed` satisfies `woodTestT (FΩ n)`,
   then `C_iter (k + 4) seed` satisfies `woodTestT (FΩ (n + 1))`.
4. **Headline unconditional ZFC lower bounds**:
   - `∀ n : ℕ, psiT (deriv (FΩ n) 0) 0 ≤ BOCutSeries.gain 2`
   - `psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2`
   - Strict separation past A-R1131:
     `howardThreshold < r KPRoot ≤ psiV (deriv gammaΩ 0) 0 ≤ psiT (deriv gammaΩ 0) 0 < psiT (FΩ 2 1) 0 < … < psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse

open Ordinal Order O6Gain2 O10Gain2 O13Gain2 O14Gain2 O15Gain2 Gain2VeblenCollapse
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open scoped Ordinal

/-! ### Section 1: Uniform `n`-layer ternary Veblen hierarchy above `Ω = ω₁` -/

noncomputable def F : ℕ → O → O
  | 0 => fun x => ε_ x
  | n + 1 => deriv (fun α => veblenWith (F n) α 0)

noncomputable def FΩ (n : ℕ) (β : O) : O := F n (Ω + β)

noncomputable def vebF (n : ℕ) (α β : O) : O := veblenWith (F n) α β

noncomputable def vebΩn (n : ℕ) (α β : O) : O := vebF n α (Ω + β)

noncomputable def ternaryVeblenOmega : O := ⨆ n : ℕ, FΩ n 1

theorem small_nfp_Omega {f : O → O} (hf : ∀ x < Ω, f x < Ω) {x : O} (hx : x < Ω) :
    nfp f x < Ω := by
  apply lt_of_le_of_lt (nfp_le (fun n => Ordinal.le_iSup (fun j : ℕ => f^[j] x) n))
  apply Ordinal.iSup_lt_omega_one; intro n
  induction n with
  | zero => exact hx
  | succ n ihn => rw [Function.iterate_succ_apply']; exact hf _ ihn

theorem closed_deriv_Omega {f : O → O} (hf : ∀ x < Ω, f x < Ω) :
    ∀ β < Ω, deriv f β < Ω := by
  intro β hβ
  induction β using Ordinal.limitRecOn with
  | zero => rw [deriv_zero_right]; exact small_nfp_Omega hf (omega_pos 1)
  | add_one β ihβ =>
    rw [deriv_add_one]
    exact small_nfp_Omega hf (omegaSucc (ihβ ((lt_add_one _).trans hβ)))
  | limit β lβ ihβ =>
    haveI : Countable (Set.Iio β) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hβ)
    rw [(isNormal_deriv f).apply_of_isSuccLimit lβ]
    exact Ordinal.iSup_lt_omega_one fun k => ihβ k k.2 (k.2.trans hβ)

theorem veblenWith_lt_Omega {f : O → O} (hfN : IsNormal f) (hfΩ : ∀ x < Ω, f x < Ω) :
    ∀ α < Ω, ∀ β < Ω, veblenWith f α β < Ω := by
  intro α hα
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
    · intro β hβ; rw [veblenWith_zero]; exact hfΩ β hβ
    · intro β hβ
      rw [Order.succ_eq_add_one, veblenWith_add_one hfN]
      exact closed_deriv_Omega (ih γ (lt_add_one γ) ((lt_add_one γ).trans hα)) β hβ
    · intro β hβ
      haveI : Countable (Set.Iio α) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hα)
      have hveb : veblenWith f α β = derivFamily (fun i : Set.Iio α => veblenWith f i.1) β := by
        rw [veblenWith_of_ne_zero f hlim.ne_bot]
      have small_nfpF {x : O} (hx : x < Ω) :
          nfpFamily (fun i : Set.Iio α => veblenWith f i.1) x < Ω := by
        apply lt_of_le_of_lt (nfpFamily_le (fun l => Ordinal.le_iSup
          (fun l : List (Set.Iio α) => l.foldr (fun i y => veblenWith f i.1 y) x) l))
        apply Ordinal.iSup_lt_omega_one; intro l
        induction l with
        | nil => exact hx
        | cons hd tl ihtl => exact ih hd.1 hd.2 (hd.2.trans hα) _ ihtl
      have hdf : ∀ b < Ω, derivFamily (fun i : Set.Iio α => veblenWith f i.1) b < Ω := by
        intro b hb
        induction b using Ordinal.limitRecOn with
        | zero => rw [derivFamily_zero]; exact small_nfpF (omega_pos 1)
        | add_one b ihb =>
          rw [derivFamily_add_one]
          exact small_nfpF (omegaSucc (ihb ((lt_add_one _).trans hb)))
        | limit b lb ihb =>
          haveI : Countable (Set.Iio b) := by
            apply Cardinal.mk_le_aleph0_iff.mp
            rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
            exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hb)
          rw [(isNormal_derivFamily _).apply_of_isSuccLimit lb]
          exact Ordinal.iSup_lt_omega_one fun k => ihb k k.2 (k.2.trans hb)
      rw [hveb]; exact hdf β hβ

theorem normal_Omega_eq {f : O → O} (hfN : IsNormal f) (hfΩ : ∀ x < Ω, f x < Ω) : f Ω = Ω := by
  refine le_antisymm ?_ (hfN.strictMono.id_le Ω)
  apply le_of_not_gt; intro h
  obtain ⟨y, hy, hm⟩ := pre hfN (omega_pos 1) h
  exact (hm _ (lt_add_one y)).not_ge (hfΩ _ (omegaSucc hy)).le

theorem F_props (n : ℕ) :
    IsNormal (F n) ∧ (∀ x, E (F n x)) ∧ (∀ x < Ω, F n x < Ω) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · change IsNormal (fun x => ε_ x)
      simp [← veblen_one_eq_epsilon, isNormal_veblen 1]
    · intro x
      change ω ^ (ε_ x) = ε_ x
      rw [← veblen_one_eq_epsilon]
      have := veblen_veblen_of_lt (o₁ := 0) (o₂ := 1) zero_lt_one x
      rw [veblen_zero_apply] at this
      exact this
    · intro x hx
      change ε_ x < Ω
      rw [← veblen_one_eq_epsilon]
      exact veblen_lt_Omega (one_lt_omega0.trans omega0_lt_omega_one) hx
  | succ n ih =>
    obtain ⟨hN, hE, hΩ⟩ := ih
    have hpos : 0 < F n 0 := ep (hE 0)
    have h0N : IsNormal (fun α => veblenWith (F n) α 0) := isNormal_veblenWith_zero hN hpos
    refine ⟨isNormal_deriv _, ?_, ?_⟩
    · intro x
      have hfp : veblenWith (F n) (F (n + 1) x) 0 = F (n + 1) x := deriv_fp h0N x
      have hpos' : 0 < F (n + 1) x := by
        rw [← hfp]
        exact hpos.trans_le (by
          rcases eq_zero_or_pos (F (n + 1) x) with h0 | hgt
          · rw [h0, veblenWith_zero]
          · rw [← veblenWith_veblenWith_of_lt hN hgt 0, veblenWith_zero]
            exact hN.monotone (zero_le (a := _)))
      have hfix0 : F n (F (n + 1) x) = F (n + 1) x := by
        have := veblenWith_veblenWith_of_lt hN hpos' 0
        rw [veblenWith_zero, hfp] at this
        exact this
      rw [← hfix0]; exact hE _
    · exact closed_deriv_Omega (fun α hα => veblenWith_lt_Omega hN hΩ α hα 0 (omega_pos 1))

theorem F_normal (n : ℕ) : IsNormal (F n) := (F_props n).1
theorem F_E (n : ℕ) (x : O) : E (F n x) := (F_props n).2.1 x
theorem F_pos (n : ℕ) (x : O) : 0 < F n x := ep (F_E n x)
theorem F_lt_Omega (n : ℕ) {x : O} (hx : x < Ω) : F n x < Ω := (F_props n).2.2 x hx
theorem F_Omega (n : ℕ) : F n Ω = Ω := normal_Omega_eq (F_normal n) (fun _ h => F_lt_Omega n h)

theorem FΩ_normal (n : ℕ) : IsNormal (FΩ n) :=
  (F_normal n).comp (isNormal_add_right Ω)

theorem FΩ_zero (n : ℕ) : FΩ n 0 = Ω := by
  rw [FΩ, add_zero, F_Omega]

theorem FΩ_ge_Omega (n : ℕ) (β : O) : Ω ≤ FΩ n β := by
  rw [← FΩ_zero n]; exact (FΩ_normal n).monotone (zero_le (a := _))

theorem FΩ_gt_Omega_of_pos (n : ℕ) {β : O} (hβ : 0 < β) : Ω < FΩ n β := by
  rw [← FΩ_zero n]; exact (FΩ_normal n).strictMono hβ

theorem FΩ_E (n : ℕ) (β : O) : E (FΩ n β) := F_E n (Ω + β)

theorem vebF_zero (n : ℕ) (β : O) : vebF n 0 β = F n β := by
  rw [vebF, veblenWith_zero]

theorem vebF_normal (n : ℕ) (α : O) : IsNormal (vebF n α) :=
  isNormal_veblenWith (F_normal n) α

theorem vebF_zero_normal (n : ℕ) : IsNormal (fun α => vebF n α 0) :=
  isNormal_veblenWith_zero (F_normal n) (F_pos n 0)

theorem vebF_vebF_of_lt (n : ℕ) {α₁ α₂ : O} (h : α₁ < α₂) (β : O) :
    vebF n α₁ (vebF n α₂ β) = vebF n α₂ β :=
  veblenWith_veblenWith_of_lt (F_normal n) h β

theorem vebF_mono_left (n : ℕ) {α₁ α₂ : O} (h : α₁ ≤ α₂) (β : O) :
    vebF n α₁ β ≤ vebF n α₂ β := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rw [← vebF_vebF_of_lt n hlt β]
    exact (vebF_normal n α₁).monotone ((vebF_normal n α₂).strictMono.id_le β)

theorem vebF_E (n : ℕ) (α β : O) : E (vebF n α β) := by
  rcases eq_zero_or_pos α with rfl | hpos
  · rw [vebF_zero]; exact F_E n β
  · have hfix : F n (vebF n α β) = vebF n α β := by
      simpa [vebF_zero] using vebF_vebF_of_lt n hpos β
    rw [← hfix]; exact F_E n _

theorem vebF_lt_Omega (n : ℕ) {α β : O} (hα : α < Ω) (hβ : β < Ω) : vebF n α β < Ω :=
  veblenWith_lt_Omega (F_normal n) (fun _ h => F_lt_Omega n h) α hα β hβ

theorem vebF_Omega_zero (n : ℕ) : vebF n Ω 0 = Ω :=
  normal_Omega_eq (vebF_zero_normal n) (fun _ h => vebF_lt_Omega n h (omega_pos 1))

theorem vebF_Omega_of_lt (n : ℕ) {α : O} (hα : α < Ω) : vebF n α Ω = Ω :=
  normal_Omega_eq (vebF_normal n α) (fun _ h => vebF_lt_Omega n hα h)

theorem vebF_ge_Omega_of_ge (n : ℕ) {α : O} (hα : Ω ≤ α) (β : O) : Ω ≤ vebF n α β :=
  hα.trans (left_le_veblenWith (F_normal n) (F_pos n 0) α β)

theorem vebF_gt_Omega_of_pos (n : ℕ) {α : O} (hα : Ω ≤ α) {β : O} (hβ : 0 < β) : Ω < vebF n α β :=
  (vebF_ge_Omega_of_ge n hα 0).trans_lt ((vebF_normal n α).strictMono hβ)

theorem vebΩn_zero_arg (n : ℕ) (β : O) : vebΩn n 0 β = FΩ n β := by
  rw [vebΩn, vebF_zero, FΩ]

theorem vebΩn_normal (n : ℕ) (α : O) : IsNormal (vebΩn n α) :=
  (vebF_normal n α).comp (isNormal_add_right Ω)

theorem vebΩn_ge_Omega (n : ℕ) (α β : O) : Ω ≤ vebΩn n α β :=
  le_self_add.trans ((vebF_normal n α).strictMono.id_le _)

theorem vebΩn_gt_Omega_of_pos (n : ℕ) (α : O) {β : O} (hβ : 0 < β) : Ω < vebΩn n α β :=
  (lt_add_of_pos_right Ω hβ).trans_le ((vebF_normal n α).strictMono.id_le _)

theorem vebΩn_E (n : ℕ) (α β : O) : E (vebΩn n α β) := vebF_E n α (Ω + β)

theorem F_succ_fix_vebF_zero (n : ℕ) (x : O) : vebF n (F (n + 1) x) 0 = F (n + 1) x :=
  deriv_fp (vebF_zero_normal n) x

theorem F_succ_fix_vebF (n : ℕ) {α x : O} (h : α < F (n + 1) x) :
    vebF n α (F (n + 1) x) = F (n + 1) x := by
  rw [← F_succ_fix_vebF_zero n x]
  exact vebF_vebF_of_lt n h 0

theorem vebF_fix_lower {m n : ℕ} (hmn : m < n) {α γ δ : O} (hα : α < vebF n γ δ) :
    vebF m α (vebF n γ δ) = vebF n γ δ := by
  induction n generalizing γ δ with
  | zero => omega
  | succ n ih =>
    have hfixFn : F (n + 1) (vebF (n + 1) γ δ) = vebF (n + 1) γ δ ∨
        ∃ x, vebF (n + 1) γ δ = F (n + 1) x := by
      rcases eq_zero_or_pos γ with rfl | hpos
      · exact Or.inr ⟨δ, vebF_zero (n + 1) δ⟩
      · left; simpa [vebF_zero] using vebF_vebF_of_lt (n + 1) hpos δ
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · rcases hfixFn with hfix | ⟨x, hx⟩
      · rw [← hfix] at hα ⊢; exact F_succ_fix_vebF m hα
      · rw [hx] at hα ⊢; exact F_succ_fix_vebF m hα
    · rcases hfixFn with hfix | ⟨x, hx⟩
      · have h0 : vebF (n + 1) γ δ = vebF n (F (n + 1) (vebF (n + 1) γ δ)) 0 := by
          rw [F_succ_fix_vebF_zero, hfix]
        rw [h0] at hα ⊢; exact ih hlt hα
      · have h0 : vebF (n + 1) γ δ = vebF n (F (n + 1) x) 0 := by
          rw [F_succ_fix_vebF_zero, hx]
        rw [h0] at hα ⊢; exact ih hlt hα

theorem vebΩn_fix_lower {m n : ℕ} (hmn : m < n) {α γ δ : O} (hα : α < vebΩn n γ δ) :
    vebF m α (vebΩn n γ δ) = vebΩn n γ δ :=
  vebF_fix_lower hmn hα

theorem FΩ_lt_FΩ_succ (n : ℕ) : FΩ n 1 < FΩ (n + 1) 1 := by
  have h1 : (1 : O) < FΩ (n + 1) 1 :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans (FΩ_gt_Omega_of_pos (n + 1) zero_lt_one)
  have hΩ1 : Ω + 1 < FΩ (n + 1) 1 :=
    isPrincipal_add_of_E (FΩ_E (n + 1) 1) (FΩ_gt_Omega_of_pos (n + 1) zero_lt_one) h1
  have hfix : F n (FΩ (n + 1) 1) = FΩ (n + 1) 1 := by
    have := F_succ_fix_vebF n (x := Ω + 1) ((omega_pos 1).trans (FΩ_gt_Omega_of_pos (n + 1) zero_lt_one))
    simpa [vebF_zero, FΩ] using this
  rw [FΩ, ← hfix]
  exact (F_normal n).strictMono hΩ1

theorem FΩ_one_strictMono : StrictMono (fun n : ℕ => FΩ n 1) :=
  strictMono_nat_of_lt_succ FΩ_lt_FΩ_succ

/-! ### Exact bridges to `Gain2VeblenCollapse` (`band`, `vebΩ`, `gammaΩ`) -/

theorem eq_of_isNormal_range_eq {f g : O → O} (hf : IsNormal f) (hg : IsNormal g)
    (hr : Set.range f = Set.range g) (x : O) : f x = g x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    apply le_antisymm
    · have hmem : g x ∈ Set.range f := hr ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      have hxy : x ≤ y := by
        by_contra! hlt
        have hgy : g y = g x := (ih y hlt).symm.trans hy
        exact hlt.ne (hg.strictMono.injective hgy)
      exact (hf.monotone hxy).trans_eq hy
    · have hmem : f x ∈ Set.range g := hr ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      have hxy : x ≤ y := by
        by_contra! hlt
        have hfy : f y = f x := (ih y hlt).trans hy
        exact hlt.ne (hf.strictMono.injective hfy)
      exact (hg.monotone hxy).trans_eq hy

theorem FΩ_zero_eq_band (β : O) : FΩ 0 β = band β := rfl

theorem vebF_zero_eq_veblen (α β : O) : vebF 0 α β = veblen (1 + α) β := by
  induction α using Ordinal.limitRecOn generalizing β with
  | zero =>
    rw [vebF_zero, add_zero, veblen_one_eq_epsilon]; rfl
  | add_one α ih =>
    rw [vebF, veblenWith_add_one (F_normal 0), ← add_assoc, veblen_add_one]
    congr 1; funext x; exact ih x
  | limit α lα ih =>
    have hne : α ≠ 0 := lα.ne_bot
    have h1ne : 1 + α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)
    rw [vebF, veblenWith_of_ne_zero (F 0) hne, veblen_of_ne_zero h1ne]
    apply eq_of_isNormal_range_eq (isNormal_derivFamily _) (isNormal_derivFamily _)
    ext x
    rw [mem_range_derivFamily (f := fun i : Set.Iio α => veblenWith (F 0) i.1)
          (fun i => isNormal_veblenWith (F_normal 0) i.1),
        mem_range_derivFamily (f := fun i : Set.Iio (1 + α) => veblen i.1)
          (fun i => isNormal_veblen i.1)]
    constructor
    · intro hx ⟨γ, hγ⟩
      rcases eq_zero_or_pos γ with rfl | hγpos
      · have h0 := hx ⟨0, lα.pos⟩
        rw [veblenWith_zero] at h0
        dsimp only; rw [veblen_zero_apply, ← h0]; exact F_E 0 x
      · have h1le : (1 : O) ≤ γ := by simpa using Order.add_one_le_of_lt hγpos
        have h1γ : 1 + (γ - 1) = γ := Ordinal.add_sub_cancel_of_le h1le
        have hsub_lt : γ - 1 < α := by
          have : 1 + (γ - 1) < 1 + α := by rwa [h1γ]
          exact (add_lt_add_iff_left 1).mp this
        have := hx ⟨γ - 1, hsub_lt⟩
        rw [show veblenWith (F 0) (γ - 1) x = vebF 0 (γ - 1) x from rfl, ih (γ - 1) hsub_lt x] at this
        dsimp only; rwa [h1γ] at this
    · intro hx ⟨δ, hδ⟩
      rw [show veblenWith (F 0) δ x = vebF 0 δ x from rfl, ih δ hδ x]
      exact hx ⟨1 + δ, Set.mem_Iio.mpr ((add_lt_add_iff_left 1).mpr hδ)⟩

theorem vebΩn_zero_eq_vebΩ (α β : O) : vebΩn 0 α β = vebΩ α β := by
  rw [vebΩn, vebF_zero_eq_veblen, vebΩ]

theorem FΩ_one_eq_gammaΩ (β : O) : FΩ 1 β = gammaΩ β := by
  rw [FΩ, F, gammaΩ]
  apply eq_of_isNormal_range_eq (isNormal_deriv _) (isNormal_deriv _)
  ext x
  rw [mem_range_deriv (isNormal_veblenWith_zero (F_normal 0) (F_pos 0 0)),
      mem_range_deriv veblen_zero_normal]
  have hveb : veblenWith (F 0) x 0 = veblen (1 + x) 0 := vebF_zero_eq_veblen x 0
  have hωε : ω < ε_ 0 := by
    have hE := F_E 0 0
    change ω ^ ε_ 0 = ε_ 0 at hE
    calc ω = ω ^ (1 : O) := (opow_one ω).symm
      _ < ω ^ ε_ 0 := (isNormal_opow one_lt_omega0).strictMono (big hE)
      _ = ε_ 0 := hE
  have add_one_of_ge_omega {y : O} (hy : ω ≤ y) : 1 + y = y := by
    have h1 : (1 : O) + ω = ω := by
      have := add_omega0_opow (a := 1) (b := 1) (by rw [opow_one]; exact one_lt_omega0)
      rwa [opow_one] at this
    rw [← Ordinal.add_sub_cancel_of_le hy, ← add_assoc, h1]
  rw [hveb]
  constructor
  · intro hx
    have hε : ε_ 0 ≤ x := by
      rw [← hx, ← veblen_one_eq_epsilon]
      exact veblen_mono_left le_self_add 0
    rwa [add_one_of_ge_omega (hωε.le.trans hε)] at hx
  · intro hx
    have hω : ω ≤ x := by
      by_contra! hlt
      rcases eq_zero_or_pos x with rfl | hpos
      · simp [veblen_zero_apply] at hx
      · have h1le : (1 : O) ≤ x := by simpa using Order.add_one_le_of_lt hpos
        have hε : ε_ 0 ≤ x := by
          rw [← hx, ← veblen_one_eq_epsilon]
          exact veblen_mono_left h1le 0
        exact (hlt.trans hωε).not_ge hε
    rwa [add_one_of_ge_omega hω]

/-! ### Section 2: `HullT`, interpolation, `ReflectT`, and collapsing function `psiT` -/

inductive HullT (a : O) : O → Prop
  | zero : HullT a 0
  | old {x : O} : x < a → HullT a x
  | top : HullT a Ω
  | add {x y : O} : HullT a x → HullT a y → HullT a (x + y)
  | exp {x : O} : HullT a x → HullT a (ω ^ x)
  | veb {n : ℕ} {α β : O} : HullT a α → HullT a β → HullT a (vebΩn n α β)

theorem HullT.up {a b t : O} (d : HullT a t) (h : a ≤ b) : HullT b t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ r s => exact .veb r s

theorem HullT.one {a : O} : HullT a 1 := by
  rw [← opow_zero (ω : O)]; exact .exp .zero

theorem HullT.FΩ_mem {a β : O} (n : ℕ) (h : HullT a β) : HullT a (FΩ n β) := by
  rw [← vebΩn_zero_arg]; exact .veb .zero h

theorem HullT.of_hullV {a t : O} (d : HullV a t) : HullT a t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old l
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ r s => rw [← vebΩn_zero_eq_vebΩ]; exact .veb r s
  | gam _ r => rw [← FΩ_one_eq_gammaΩ]; exact .FΩ_mem 1 r

private theorem finiteSupportT {f : ℕ → O} (m : Monotone f) {t : O}
    (d : HullT (⨆ n, f n) t) : ∃ n, HullT (f n) t := by
  induction d with
  | zero => exact ⟨0, .zero⟩
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | top => exact ⟨0, .top⟩
  | add _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .exp h⟩
  | veb _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .veb (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩

private theorem smallHullT {a : O} (h : a < Ω) : Set.Countable {t | HullT a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (s : Set O) :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ ⋃ n : ℕ, Set.image2 (vebΩn n) s s
  let f (n : ℕ) := step^[n] ({0} ∪ Set.Iio a ∪ {Ω})
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl l))
  have d (n : ℕ) : (f n).Countable := by
    induction n with
    | zero => exact ((Set.countable_singleton _).union c).union (Set.countable_singleton _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact ((ih.union (ih.image2 ih _)).union (ih.image _)).union
        (Set.countable_iUnion fun k => ih.image2 ih (vebΩn k))
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change HullT a z at hz
  induction hz with
  | zero => exact ⟨0, Or.inl (Or.inl rfl)⟩
  | old l => exact ⟨0, Or.inl (Or.inr l)⟩
  | top => exact ⟨0, Or.inr rfl⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  | @veb n _ _ _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, _, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩)

theorem oldHullT {a z : O} (e : E a) (d : HullT a z) (l : z < Ω) : z < a := by
  induction d with
  | zero => exact ep e
  | old b => exact b
  | top => exact False.elim l.false
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | veb _ _ _ _ => exact False.elim (l.not_ge (vebΩn_ge_Omega _ _ _))

theorem interpolateT {a z t : O} (_e : E a) (d : HullT a z) (p : 0 < t) (v : O)
    (l : z < v + ω ^ t) : ∃ y < t, HullT a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : HullT a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, HullT a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, p, .zero, b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction d generalizing v with
  | zero => exact ⟨0, p, .zero, (opow_pos _ omega0_pos).trans_le le_add_self⟩
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y, u, m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    have h : ω ^ Ω = Ω := bandZero ▸ bandE 0
    simpa only [h] using atom .top (u := v) (by rwa [h])
  | exp c _ => exact atom c l
  | @veb n α β cα cβ _ _ =>
    have h : ω ^ vebΩn n α β = vebΩn n α β := vebΩn_E n α β
    have hres := atom (.veb cα cβ) (u := v) (h.symm ▸ l)
    simpa only [h] using hres
  | @add x y _ _ r s =>
    rcases le_total x v with b | b
    · have k : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := s _ k
      exact ⟨w, m, c, by simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
        (add_lt_add_iff_left x).mpr g⟩
    have k : y < 0 + ω ^ t := by
      rw [zero_add]; exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt l)
    obtain ⟨i, u, c, f⟩ := r v (le_self_add.trans_lt l)
    obtain ⟨j, w, g, m⟩ := s _ k
    rw [zero_add] at m
    have inc {b d : O} (h : b ≤ d) : ω ^ (b + 1) ≤ ω ^ (d + 1) :=
      opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j, max_lt u w, by rcases le_total i j with h | h; rw [max_eq_right h]; exact g; rw [max_eq_left h]; exact c, ?_⟩
    have f' : x < v + ω ^ (max i j + 1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x - v < ω ^ (max i j + 1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q (m.trans_le (inc (le_max_right ..))))

structure InterpΦT (Φ : O → O) : Prop where
  normal : IsNormal Φ
  interp : ∀ {a z t v}, E a → HullT a z → 0 < t → z < Φ (v + ω ^ t) →
    ∃ y < t, HullT a y ∧ z < Φ (v + ω ^ (y + 1))

theorem interpΦT_id : InterpΦT id where
  normal := Order.IsNormal.id
  interp := fun e d p hz => interpolateT e d p _ hz

theorem interpΦT_vebΩn (n : ℕ) (α : O) : InterpΦT (vebΩn n α) where
  normal := vebΩn_normal n α
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < vebΩn n α (v + ω ^ (y + 1)) :=
      vebΩn_gt_Omega_of_pos n α (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
        vebΩn n α (v + ω ^ (y₁ + 1)) ≤ vebΩn n α (v + ω ^ (y₂ + 1)) :=
      (vebΩn_normal n α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ Ω + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ vebΩn n α (v + ω ^ (x + 1)) := (vebF_normal n α).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre ((vebΩn_normal n α).comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂,
        by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (vebΩn_E n α _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (vebΩn_E n α _) l⟩
    | @veb m α' β' cα' cβ' ihα' ihβ' =>
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hαlt : α' < vebΩn n α (v + ω ^ t) :=
          (left_le_veblenWith (F_normal m) (F_pos m 0) α' (Ω + β')).trans_lt hz
        have hβlt : β' < vebΩn n α (v + ω ^ t) :=
          (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
        obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihα' hαlt
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullT a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullT a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullT a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : α' < vebΩn n α (v + ω ^ (y + 1)) := l₁.trans_le (hmono (le_max_left ..))
        have l₂' : β' < vebΩn n α (v + ω ^ (y + 1)) := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebΩn, ← vebΩn_fix_lower hmn l₁']
        exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (vebΩn_E n α _) (hgt y) l₂')
      · rcases lt_trichotomy α' α with hlt | rfl | hgtα
        · have hβlt : β' < vebΩn m α (v + ω ^ t) :=
            (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
          obtain ⟨y, hy, hc, l⟩ := ihβ' hβlt
          refine ⟨y, hy, hc, ?_⟩
          rw [vebΩn, vebΩn, ← vebF_vebF_of_lt m hlt]
          exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (vebΩn_E m α _) (hgt y) l)
        · have hβlt : β' < v + ω ^ t := (vebΩn_normal m α').strictMono.lt_iff_lt.mp hz
          obtain ⟨y, hy, hc, l⟩ := interpolateT e cβ' p v hβlt
          exact ⟨y, hy, hc, (vebΩn_normal m α').strictMono l⟩
        · have hfix : vebF m α (vebΩn m α' β') = vebΩn m α' β' := vebF_vebF_of_lt m hgtα _
          have hlt2 : vebΩn m α' β' < Ω + v + ω ^ t := by
            rw [add_assoc]
            exact (vebF_normal m α).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateT e (.veb cα' cβ') p (Ω + v) hlt2
          refine ⟨y, hy, hc, ?_⟩
          rw [add_assoc] at l
          exact l.trans_le ((vebF_normal m α).strictMono.id_le _)
      · rcases le_or_gt (vebΩn m α' β') α with hle | hgtγ
        · refine ⟨0, p, .zero, ?_⟩
          have hlt0 : vebF n α 0 < vebΩn n α (v + ω ^ ((0 : O) + 1)) :=
            (vebF_normal n α).strictMono ((omega_pos 1).trans_le le_self_add)
          exact (hle.trans (left_le_veblenWith (F_normal n) (F_pos n 0) α 0)).trans_lt hlt0
        · have hfix : vebF n α (vebΩn m α' β') = vebΩn m α' β' := vebΩn_fix_lower hnm hgtγ
          have hlt2 : vebΩn m α' β' < Ω + v + ω ^ t := by
            rw [add_assoc]
            exact (vebF_normal n α).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateT e (.veb cα' cβ') p (Ω + v) hlt2
          refine ⟨y, hy, hc, ?_⟩
          rw [add_assoc] at l
          exact l.trans_le ((vebF_normal n α).strictMono.id_le _)

theorem interpΦT_FΩ (n : ℕ) : InterpΦT (FΩ n) := by
  have h : FΩ n = vebΩn n 0 := funext fun β => (vebΩn_zero_arg n β).symm
  rw [h]; exact interpΦT_vebΩn n 0

theorem interpΦT_vebF (n : ℕ) {α : O} (hα : Ω ≤ α) : InterpΦT (vebF n α) where
  normal := vebF_normal n α
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < vebF n α (v + ω ^ (y + 1)) :=
      vebF_gt_Omega_of_pos n hα (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
        vebF n α (v + ω ^ (y₁ + 1)) ≤ vebF n α (v + ω ^ (y₂ + 1)) :=
      (vebF_normal n α).monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ vebF n α (v + ω ^ (x + 1)) := (vebF_normal n α).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre ((vebF_normal n α).comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂,
        by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (vebF_E n α _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (vebF_E n α _) l⟩
    | @veb m α' β' cα' cβ' ihα' ihβ' =>
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hαlt : α' < vebF n α (v + ω ^ t) :=
          (left_le_veblenWith (F_normal m) (F_pos m 0) α' (Ω + β')).trans_lt hz
        have hβlt : β' < vebF n α (v + ω ^ t) :=
          (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
        obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihα' hαlt
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullT a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullT a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullT a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : α' < vebF n α (v + ω ^ (y + 1)) := l₁.trans_le (hmono (le_max_left ..))
        have l₂' : β' < vebF n α (v + ω ^ (y + 1)) := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebΩn, ← vebF_fix_lower hmn l₁']
        exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (vebF_E n α _) (hgt y) l₂')
      · rcases lt_trichotomy α' α with hlt | rfl | hgtα
        · have hβlt : β' < vebF m α (v + ω ^ t) :=
            (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
          obtain ⟨y, hy, hc, l⟩ := ihβ' hβlt
          refine ⟨y, hy, hc, ?_⟩
          rw [vebΩn, ← vebF_vebF_of_lt m hlt]
          exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (vebF_E m α _) (hgt y) l)
        · have hβlt : Ω + β' < v + ω ^ t := (vebF_normal m α').strictMono.lt_iff_lt.mp hz
          obtain ⟨y, hy, hc, l⟩ := interpolateT e (.add .top cβ') p v hβlt
          exact ⟨y, hy, hc, (vebF_normal m α').strictMono l⟩
        · have hfix : vebF m α (vebΩn m α' β') = vebΩn m α' β' := vebF_vebF_of_lt m hgtα _
          have hlt2 : vebΩn m α' β' < v + ω ^ t :=
            (vebF_normal m α).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateT e (.veb cα' cβ') p v hlt2
          exact ⟨y, hy, hc, l.trans_le ((vebF_normal m α).strictMono.id_le _)⟩
      · rcases le_or_gt (vebΩn m α' β') α with hle | hgtγ
        · refine ⟨0, p, .zero, ?_⟩
          have hlt0 : vebF n α 0 < vebF n α (v + ω ^ ((0 : O) + 1)) :=
            (vebF_normal n α).strictMono (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
          exact (hle.trans (left_le_veblenWith (F_normal n) (F_pos n 0) α 0)).trans_lt hlt0
        · have hfix : vebF n α (vebΩn m α' β') = vebΩn m α' β' := vebΩn_fix_lower hnm hgtγ
          have hlt2 : vebΩn m α' β' < v + ω ^ t :=
            (vebF_normal n α).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateT e (.veb cα' cβ') p v hlt2
          exact ⟨y, hy, hc, l.trans_le ((vebF_normal n α).strictMono.id_le _)⟩

/-! ### Section 2b: Reflection `ReflectT` and collapsing function `psiT` -/

def ReflectT (a t : O) : Prop :=
  E a ∧ ∀ ⦃z⦄, z < t → HullT a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectT b z
termination_by t

theorem reflectT_iff {a t : O} :
    ReflectT a t ↔ E a ∧ ∀ ⦃z⦄, z < t → HullT a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectT b z := by
  rw [ReflectT]

theorem ReflectT.e {a t : O} (h : ReflectT a t) : E a := (reflectT_iff.mp h).1

theorem ReflectT.sub {a t : O} (h : ReflectT a t) {z : O} (hz : z < t) (c : HullT a z) {x : O}
    (hx : x < a) : ∃ b, x < b ∧ b < a ∧ ReflectT b z :=
  (reflectT_iff.mp h).2 hz c hx

theorem ReflectT.down {a s t : O} (h : ReflectT a t) (hst : s ≤ t) : ReflectT a s :=
  reflectT_iff.mpr ⟨h.e, fun _ hz c _ hx => h.sub (hz.trans_le hst) c hx⟩

theorem ReflectT.toReflectV {a t : O} (h : ReflectT a t) : ReflectV a t := by
  induction t using WellFoundedLT.induction generalizing a with
  | ind t ih =>
    rw [reflectV_iff]
    refine ⟨h.e, fun z hz c x hx => ?_⟩
    obtain ⟨b, xb, ba, rb⟩ := h.sub hz (HullT.of_hullV c) hx
    exact ⟨b, xb, ba, ih z hz rb⟩

theorem existsCapT (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ ReflectT a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, HullT y.val u → ∃ b, y.val < b ∧ b < z.val ∧ ReflectT b u := by
      let s := {u | HullT y.val u ∧ u < t}
      haveI : Countable s := ((smallHullT y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaSucc (omegaPow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k + 1) j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_, low 0, Ordinal.iSup_lt_omega_one (fun n => (seq n).2), ?_⟩
    rw [reflectT_iff]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupportT m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

noncomputable def psiT (t x : O) : O := sInf {a | x < a ∧ ReflectT a t}

theorem psiTSpec (t : O) {x : O} (hx : x < Ω) :
    x < psiT t x ∧ psiT t x < Ω ∧ ReflectT (psiT t x) t := by
  obtain ⟨a, hxa, ha, hra⟩ := existsCapT t x hx
  have hmem : psiT t x ∈ {b | x < b ∧ ReflectT b t} := csInf_mem ⟨a, hxa, hra⟩
  exact ⟨hmem.1, (csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectT b t} from ⟨hxa, hra⟩)).trans_lt ha, hmem.2⟩

theorem leastT {a x t : O} (hx : x < a) (hr : ReflectT a t) : psiT t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectT b t} from ⟨hx, hr⟩)

theorem psiV_le_psiT (t : O) {x : O} (hx : x < Ω) : psiV t x ≤ psiT t x :=
  leastV (psiTSpec t hx).1 (psiTSpec t hx).2.2.toReflectV

theorem psiT_mono {s t x : O} (hst : s ≤ t) (hx : x < Ω) : psiT s x ≤ psiT t x :=
  leastT (psiTSpec t hx).1 ((psiTSpec t hx).2.2.down hst)

theorem psiT_strictMono_of_hull {s t x : O} (hst : s < t) (hx : x < Ω) (hs : HullT (psiT t x) s) :
    psiT s x < psiT t x := by
  have hspec := psiTSpec t hx
  obtain ⟨b, hxb, hba, hrb⟩ := hspec.2.2.sub hst hs hspec.1
  exact (leastT hxb hrb).trans_lt hba

theorem psiT_iSup_eq {t : ℕ → O} (ht : Monotone t) {x : O} (hx : x < Ω)
    (hstrict : StrictMono (fun n => psiT (t n) x)) :
    psiT (⨆ n, t n) x = ⨆ n, psiT (t n) x := by
  apply le_antisymm
  · let a := ⨆ n, psiT (t n) x
    have hlt_a (n : ℕ) : psiT (t n) x < a :=
      (hstrict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (fun j => psiT (t j) x) (n + 1))
    have hxa : x < a := (psiTSpec (t 0) hx).1.trans (hlt_a 0)
    apply leastT hxa
    rw [reflectT_iff]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      rw [(psiTSpec (t n) hx).2.2.e]
      exact Ordinal.le_iSup (fun j => psiT (t j) x) n
    · intro z hz hc y hy
      obtain ⟨j, hj⟩ := finiteSupportT hstrict.monotone hc
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hz
      let N := max (max j k) m
      have hsub := (psiTSpec (t N) hx).2.2.sub
        (hm.trans_le (ht (le_max_right ..)))
        (hj.up (hstrict.monotone ((le_max_left ..).trans (le_max_left ..))))
        (hk.trans_le (hstrict.monotone ((le_max_right ..).trans (le_max_left ..))))
      obtain ⟨b, hyb, hbN, hrb⟩ := hsub
      exact ⟨b, hyb, hbN.trans (hlt_a N), hrb⟩
  · exact Ordinal.iSup_le fun n => psiT_mono (Ordinal.le_iSup t n) hx

/-! ### Section 3: Generalized `HullT`-based lower semantics (`TestT`, `IsBaseT`, `StrongAllT`, `univT`, `woodTestT`) -/

section LowerSemanticsT

variable {α β : Type} {p q t w i : O} {P : Fam α} {L : Fam β}

structure TestT (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, Part r R P b w) →
    (∀ a, E a → p < a → ∀ z < t, HullT a z → ∃ q < a, ∃ w, z < w ∧ Part r R P q w) → R p t P

theorem TestT.project (A : TestT α) (d : A.R p t P) {Q} (l : Drop A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem TestT.weaken (A : TestT α) (d : A.R p t P) (h : p ≤ q) (k : w ≤ t) : A.R q w P := by
  have u : Part A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ z _ => ⟨p, h.trans_lt l, t, z.trans_le k, u⟩

def LiftT (A : TestT α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promoteT (A : TestT α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : TestT β where
  r := r
  refl := re
  R := LiftT A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part r (LiftT A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolateT e c k v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, bill v w, m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))), sub s (le_max_left ..) (le_max_right ..)⟩

def BaseT : Check O10Gain2.F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → ReflectT a t

def groundT : TestT O10Gain2.F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := BaseT
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) BaseT G q w) :
        ReflectT a w := by
      obtain ⟨J, j, k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [reflectT_iff]; refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa z hz f
    obtain ⟨b, h, k, r⟩ := (close qa v).sub j f l
    exact ⟨b, h, k, r⟩

def bodiesT : TestT B := promoteT groundT (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem throughT {x v w} (h : Branch x v w) (b : B) : bodiesT.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem viaT {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

theorem rollT (A : TestT α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (t + w * ((2 ^ n : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ n)
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa z hz _
  obtain ⟨j, h⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p, pa, _, h, sub j⟩

theorem riseT (A : TestT α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (d : LiftT A op p t L) : LiftT A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [O13Gain2.bill, opow_add_one]
  refine rollT A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

structure SchemeT (A : TestT α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (· = .z))

theorem nodesT {A : TestT α} {op : α → S → α} (m : SchemeT A op) (i : O)
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]; apply A.project (m.zero d)
    rintro x _ _ ⟨g, hg, y, _, rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine rollT A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y, lt_add_one_iff.mp k, m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w, hw, r⟩ := hv b bh
      exact ⟨w, hw, m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y, hy, b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonalT {A : TestT α} {op : α → S → α} (m : SchemeT A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesT m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y, hy, f, b⟩ := interpolateT e c (omega_pos 1) t hz
  have ya := plus e (oldHullT e f hy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

private theorem orbitT {G : Fam O10Gain2.F} (d : BaseT p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ ReflectT (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest, ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest, ht] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, _, h.le, ?_⟩
  simpa only [v, dy, Function.iterate_succ_apply'] using bound (2 ^ n + 1)

private theorem groveT : SchemeT groundT forest := by
  refine ⟨fun l h => le_trans l h, ?_, ?_, ?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest, ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change BaseT p (t + 1) _
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx; exact (orbitT d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ ReflectT b t := by
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, b⟩ := c _ (max_lt pa h)
    obtain ⟨l, r⟩ := orbitT d hg ((le_max_left ..).trans hx)
    exact ⟨_, b, ((le_max_right ..).trans hx).trans_lt l, r⟩
  rw [reflectT_iff]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y, hy, m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b, ba, yb, r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b, k, m, r⟩ := co x l
  exact ⟨b, m, k, r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRankT : bodiesT.R 0 Ω (one delta) := by
  change LiftT groundT (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonalT groveT r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, groundT.refl ..⟩

private theorem stemsT : SchemeT bodiesT body := by
  refine ⟨fun l h g => le_trans (l g) (h g), ?_, ?_, ?_⟩
  · intro x g v n b; rw [body.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body, ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := riseT groundT (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body, ht]; exact Ordinal.le_iSup _ n) d
  apply bodiesT.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, bodiesT.refl _ _⟩

def stageT0 : TestT D := promoteT bodiesT copy Branch (fun _ _ => .same _) throughT

structure IsBaseT (A : TestT D) : Prop where
  rel : A.r = Branch
  zero : A.R 0 Ω (one .z)
  succ : ∀ {p t P}, A.R p t P → A.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b)

theorem stageT0_isBaseT : IsBaseT stageT0 where
  rel := rfl
  zero := by
    change LiftT bodiesT copy _ _ _
    intro p v G _ r
    apply diagonalT stemsT r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, fun b => by rw [copy]⟩
  succ := fun d => riseT bodiesT copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d

def towerT (A : TestT D) (hrel : A.r = Branch) : ℕ → {B : TestT D // B.r = Branch}
  | 0 => ⟨A, hrel⟩
  | n + 1 => ⟨promoteT (towerT A hrel n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(towerT A hrel n).2]; exact viaT h u), rfl⟩

private theorem hangingT (A : TestT D) (hA : IsBaseT A) (n : ℕ) :
    SchemeT (towerT A hA.rel n).1 hang := by
  constructor
  · rw [(towerT A hA.rel n).2]; exact fun a b => chain a b
  · rw [(towerT A hA.rel n).2]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [(towerT A hA.rel n).2]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (towerT A hA.rel n).1.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact hA.succ d
    | succ n =>
      exact riseT (towerT A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerT A hA.rel n).2, request]; exact .lim (n := k) (.same _)) d
  apply (towerT A hA.rel n).1.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (towerT A hA.rel n).1.refl ..⟩

def StrongAllT (t : O) (u : D) : Prop :=
  ∀ (A : TestT D) (hA : IsBaseT A) (n : ℕ), (towerT A hA.rel n).1.R 0 t (one u)

theorem startAllT : StrongAllT Ω .z := by
  intro A hA n
  cases n with
  | zero => exact hA.zero
  | succ n =>
    change LiftT (towerT A hA.rel n).1 request _ _ _
    intro p v G _ r
    apply diagonalT (hangingT A hA n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    rw [(towerT A hA.rel n).2, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem runRankT {t : O} {u : D} (d : StrongAllT t u) : BaseT 0 t (one (run u)) := by
  have k : BaseT 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [reflectT_iff]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : LiftT bodiesT copy 0 t (one u) := d stageT0 stageT0_isBaseT 0
  have b : LiftT groundT (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRankT
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply groundT.project (groundT.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

theorem strongAllT_to_psiT {t : O} {u : D} (d : StrongAllT t u) :
    psiT t 0 ≤ ht (run (send u (.s .z)) .z) :=
  leastT (by simpa [ht] using grows (send u (.s .z)) .z)
    ((runRankT d).2 (by simpa [ht] using grows (send u (.s .z)) .z) (closed u .z .z 0))

theorem strongAllT_dy_nu_mu_to_gain2 {t : O} {n : ℕ} (d : StrongAllT t (dy nu mu n seed .z)) :
    psiT t 0 ≤ BOCutSeries.gain 2 := by
  calc psiT t 0 ≤ ht (run (send (dy nu mu n seed .z) (.s .z)) .z) := strongAllT_to_psiT d
    _ ≤ ht (run O15Gain2.inner .z) := projectRunV (branch_send_dy_nu_mu_inner n .z)
    _ ≤ O9Gain2.mass (ht (run O15Gain2.inner .z)) := O9Gain2.massStrict.id_le _
    _ = BOCutSeries.gain 2 := O15Gain2.blockExact.symm

def StrongAllFamT (p t : O) (G : Fam D) : Prop :=
  ∀ (A : TestT D) (hA : IsBaseT A) (n : ℕ), (towerT A hA.rel n).1.R p t G

def univT : TestT D where
  r := Branch
  refl := fun _ _ => .same _
  R := StrongAllFamT
  join := by
    intro p t G first co A hA n
    have liftPart {b w} (h : Part Branch StrongAllFamT G b w) :
        Part (towerT A hA.rel n).1.r (towerT A hA.rel n).1.R G b w := by
      obtain ⟨L, hL, s⟩ := h
      refine ⟨L, hL A hA n, ?_⟩
      intro x hx v hv; rw [(towerT A hA.rel n).2]; exact s hx hv
    obtain ⟨b, bp, w, h⟩ := first
    refine (towerT A hA.rel n).1.join ⟨b, bp, w, liftPart h⟩ ?_
    intro a e pa z hz hc
    obtain ⟨q, qa, w', zw', h'⟩ := co a e pa z hz hc
    exact ⟨q, qa, w', zw', liftPart h'⟩

theorem univT_isBaseT : IsBaseT univT where
  rel := rfl
  zero := startAllT
  succ := by
    intro p t P d A hA n
    cases n with
    | zero => exact hA.succ (d A hA 0)
    | succ n =>
      exact riseT (towerT A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerT A hA.rel n).2, request]; exact .lim (n := k) (.same _)) (d A hA (n + 1))

theorem univT_to_base {p t : O} {G : Fam D} (d : univT.R p t G) (A : TestT D) (hA : IsBaseT A) :
    A.R p t G := d A hA 0

theorem strongAllT_iff_univT {t : O} {u : D} : StrongAllT t u ↔ univT.R 0 t (one u) := Iff.rfl

def woodTestT (Φ : O → O) (hΦ : InterpΦT Φ) : TestT U where
  r := woodRel
  refl := fun _ _ _ => .same _
  R := fun p t L =>
    ∀ ⦃q β G⦄, p ≤ q → univT.R q (Φ β) G → univT.R q (Φ (bill β t)) (pair (fun v u => u v) G L)
  join := by
    intro p t P first co q β G pq d
    have sub {b w} (h : Part woodRel
        (fun p t L => ∀ ⦃q β G⦄, p ≤ q → univT.R q (Φ β) G →
          univT.R q (Φ (bill β t)) (pair (fun v u => u v) G L)) P b w)
        {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part univT.r univT.R (pair (fun v u => u v) G P) c (Φ (bill β w)) := by
      obtain ⟨L, hl, s⟩ := h
      refine ⟨_, hl bc (univT.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨v, hv, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, le v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univT.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (hΦ.normal.monotone (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u))))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := hΦ.interp e c k hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, Φ (bill β w),
      m.trans_le (hΦ.normal.monotone (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (add_one_le_of_lt j)))),
      sub s (le_max_left ..) (le_max_right ..)⟩

theorem woodSchemeT (Φ : O → O) (hΦ : InterpΦT Φ) : SchemeT (woodTestT Φ hΦ) wood where
  trans := fun h₁ h₂ v => chain (h₁ v) (h₂ v)
  lim := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P d q β G pq dG
    have aux (j : ℕ) : ∃ H, univT.R q (Φ (β + ω ^ t * (j : O))) H ∧
        ∀ v, G v → ∀ u, P u → H (u^[j] v) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨G, dG, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d pq hr, fun v hv u hu => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh v hv u hu, u, hu, rfl⟩
    have sub (n : ℕ) : Part univT.r univT.R
        (pair (fun v u => u v) G (pair wood P (· = .z))) q (Φ (β + ω ^ t * ((2 ^ n : ℕ) : O))) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨H, hr, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨u^[2 ^ n] v, hh v hv u hu, ?_⟩
      rw [wood]; exact .lim (n := n) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univT.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨j, hj⟩ := dyCof (hΦ.normal.comp ((isNormal_add_right β).comp
      (isNormal_mul_right (opow_pos t omega0_pos)))) hz
    exact ⟨q, qa, _, hj, sub j⟩

def queryTestT (Φ : O → O) (hΦ : InterpΦT Φ) : TestT D :=
  promoteT (woodTestT Φ hΦ) query Branch (fun _ _ => .same _) (fun h u => query_branch_mono h u)

theorem queryTestT_isBaseT (Φ : O → O) (hΦ : InterpΦT Φ) : IsBaseT (queryTestT Φ hΦ) where
  rel := rfl
  zero := by
    change LiftT (woodTestT Φ hΦ) query _ _ _
    intro p v G _ r
    apply diagonalT (woodSchemeT Φ hΦ) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    refine ⟨g, hg, fun w => ?_⟩
    rw [query]; exact .ask (.same _)
  succ := fun d => riseT (woodTestT Φ hΦ) query D.s (fun _ _ _ n _ => by
    rw [query]; exact .lim (n := n) (.same _)) d

theorem mu_step_woodTestT {Φ : O → O} (hΦ : InterpΦT Φ) (hΦE : ∀ β, E (Φ β))
    {p q β : O} {L : Fam U} {G : Fam D} (pq : p ≤ q)
    (hL : (woodTestT Φ hΦ).R p 0 L) (d : univT.R q (Φ β) G) :
    univT.R q (Φ (β + Φ β)) (pair (fun v u => mu u v) G L) := by
  have hq : LiftT (woodTestT Φ hΦ) query q (Φ β) G :=
    univT_to_base d (queryTestT Φ hΦ) (queryTestT_isBaseT Φ hΦ)
  have hqu : (woodTestT Φ hΦ).R q (O13Gain2.bill 0 (Φ β)) (pair query L G) :=
    hq le_rfl ((woodTestT Φ hΦ).weaken hL pq le_rfl)
  have hres := hqu le_rfl d
  have hbill : O13Gain2.bill β (O13Gain2.bill 0 (Φ β)) = β + Φ β := by
    rw [O13Gain2.bill, O13Gain2.bill, zero_add, hΦE β, hΦE β]
  rw [hbill] at hres
  apply univT.project hres
  rintro x _ _ ⟨v, hv, u, hu, rfl⟩
  exact ⟨query u v v, ⟨v, hv, query u v, ⟨u, hu, v, hv, rfl⟩, rfl⟩, .same _⟩

end LowerSemanticsT

/-! ### Section 4: Uniform `n`-layer Veblen fixed points and layer-boosting induction -/

section UniformLayerBoosting

/-- Next common fixed point of `vebF n γ` (`γ < α`) strictly above `β`. -/
noncomputable def nextVebWith (n : ℕ) (α β : O) : O :=
  Ordinal.nfpFamily (fun γ : Set.Iio α => vebF n γ.1) (β + 1)

theorem add_one_le_nextVebWith (n : ℕ) (α β : O) : β + 1 ≤ nextVebWith n α β :=
  Ordinal.le_nfpFamily _ _

theorem lt_nextVebWith (n : ℕ) (α β : O) : β < nextVebWith n α β :=
  (lt_add_one β).trans_le (add_one_le_nextVebWith n α β)

theorem vebF_nextVebWith {n : ℕ} {α β γ : O} (hγ : γ < α) :
    vebF n γ (nextVebWith n α β) = nextVebWith n α β := by
  haveI : Nonempty (Set.Iio α) := ⟨⟨γ, hγ⟩⟩
  have h1 : vebF n γ (nextVebWith n α β) ≤ nextVebWith n α β :=
    ((Ordinal.apply_le_nfpFamily (f := fun δ : Set.Iio α => vebF n δ.1)
      (fun δ => vebF_normal n δ.1)).mpr le_rfl) ⟨γ, hγ⟩
  exact le_antisymm h1 ((vebF_normal n γ).strictMono.id_le _)

theorem nextVebWith_E {n : ℕ} {α β : O} (hα : 0 < α) : E (nextVebWith n α β) := by
  have hfix : F n (nextVebWith n α β) = nextVebWith n α β := by
    rw [← vebF_zero n]; exact vebF_nextVebWith hα
  rw [← hfix]; exact F_E n _

theorem nextVebWith_le_of_fix {n : ℕ} {α β x : O} (hx : β + 1 ≤ x)
    (hfix : ∀ γ < α, vebF n γ x = x) : nextVebWith n α β ≤ x := by
  refine Ordinal.nfpFamily_le fun l => ?_
  induction l with
  | nil => exact hx
  | cons γ l ih =>
    simp only [List.foldr_cons]
    exact ((vebF_normal n γ.1).monotone ih).trans_eq (hfix γ.1 γ.2)

theorem nextVebWith_mono_left {n : ℕ} {α₁ α₂ : O} (h : α₁ ≤ α₂) (β : O) :
    nextVebWith n α₁ β ≤ nextVebWith n α₂ β :=
  nextVebWith_le_of_fix (add_one_le_nextVebWith n α₂ β) fun _ hγ =>
    vebF_nextVebWith (hγ.trans_le h)

theorem nextVebWith_mono_right {n : ℕ} (α : O) {β₁ β₂ : O} (h : β₁ ≤ β₂) :
    nextVebWith n α β₁ ≤ nextVebWith n α β₂ :=
  nextVebWith_le_of_fix ((add_le_add h le_rfl).trans (add_one_le_nextVebWith n α β₂))
    fun _ hγ => vebF_nextVebWith hγ

theorem nextVebWith_add_one_eq_nfp (n : ℕ) (α β : O) :
    nextVebWith n (α + 1) β = ⨆ k : ℕ, (vebF n α)^[k] (β + 1) := by
  refine le_antisymm ?_ ?_
  · refine nextVebWith_le_of_fix (Ordinal.le_iSup (fun k : ℕ => (vebF n α)^[k] (β + 1)) 0) ?_
    intro γ hγ
    refine le_antisymm ?_ ((vebF_normal n γ).strictMono.id_le _)
    rw [Order.IsNormal.map_iSup (vebF_normal n γ) Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun k => ?_
    have hγle : γ ≤ α := lt_add_one_iff.mp hγ
    calc vebF n γ ((vebF n α)^[k] (β + 1))
        ≤ vebF n α ((vebF n α)^[k] (β + 1)) := vebF_mono_left n hγle _
      _ = (vebF n α)^[k + 1] (β + 1) := (Function.iterate_succ_apply' (vebF n α) k (β + 1)).symm
      _ ≤ ⨆ j : ℕ, (vebF n α)^[j] (β + 1) := Ordinal.le_iSup _ (k + 1)
  · refine Ordinal.iSup_le fun k => ?_
    induction k with
    | zero => exact add_one_le_nextVebWith n (α + 1) β
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((vebF_normal n α).monotone ih).trans_eq (vebF_nextVebWith (lt_add_one α))

theorem nextVebWith_one_eq_nfp (n : ℕ) (β : O) :
    nextVebWith n 1 β = ⨆ k : ℕ, (F n)^[k] (β + 1) := by
  have h1 : (1 : O) = 0 + 1 := (zero_add 1).symm
  conv_lhs => rw [h1, nextVebWith_add_one_eq_nfp]
  congr 1; funext k; congr 1; funext x; exact vebF_zero n x

theorem nextVebWith_vebF {n : ℕ} {γ : O} (hγ : 0 < γ) (δ : O) :
    nextVebWith n γ (vebF n γ δ) = vebF n γ (δ + 1) := by
  dsimp only [vebF, nextVebWith]
  rw [Ordinal.veblenWith_of_ne_zero (F n) hγ.ne', Ordinal.derivFamily_add_one]
  rfl

theorem nextVebWith_le_iSup_of_limit {n : ℕ} {lam : O} (hpos : 0 < lam)
    (hlim : ∀ γ < lam, γ + 1 < lam) (β : O) :
    nextVebWith n lam β ≤ ⨆ γ : Set.Iio lam, vebF n γ.1 (β + 1) := by
  let L := ⨆ γ : Set.Iio lam, vebF n γ.1 (β + 1)
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hpos⟩⟩
  have h0 : β + 1 ≤ L :=
    ((vebF_normal n 0).strictMono.id_le _).trans
      (Ordinal.le_iSup (fun γ : Set.Iio lam => vebF n γ.1 (β + 1)) ⟨0, hpos⟩)
  refine nextVebWith_le_of_fix h0 fun γ hγ => ?_
  refine le_antisymm ?_ ((vebF_normal n γ).strictMono.id_le L)
  rw [Order.IsNormal.map_iSup (vebF_normal n γ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun δ => ?_
  rcases lt_or_ge γ δ.1 with hlt | hge
  · rw [vebF_vebF_of_lt n hlt]
    exact Ordinal.le_iSup (fun γ : Set.Iio lam => vebF n γ.1 (β + 1)) δ
  · have hsucc : γ + 1 < lam := hlim γ hγ
    have h1 : vebF n δ.1 (β + 1) ≤ vebF n (γ + 1) (β + 1) :=
      vebF_mono_left n (hge.trans (lt_add_one γ).le) _
    calc vebF n γ (vebF n δ.1 (β + 1))
        ≤ vebF n γ (vebF n (γ + 1) (β + 1)) := (vebF_normal n γ).monotone h1
      _ = vebF n (γ + 1) (β + 1) := vebF_vebF_of_lt n (lt_add_one γ) _
      _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => vebF n γ.1 (β + 1)) ⟨γ + 1, hsucc⟩

theorem exists_vebF_eq_of_fix {n : ℕ} {α x : O} (hα : 0 < α)
    (hfix : ∀ δ < α, vebF n δ x = x) : ∃ γ, vebF n α γ = x := by
  let S : Set O := {γ | x ≤ vebF n α γ}
  have hne : S.Nonempty := ⟨x, (vebF_normal n α).strictMono.id_le x⟩
  have hmem : x ≤ vebF n α (sInf S) := csInf_mem hne
  refine ⟨sInf S, le_antisymm ?_ hmem⟩
  generalize hγeq : sInf S = γ
  rw [hγeq] at hmem
  by_contra! hlt
  induction γ using Ordinal.limitRecOn with
  | zero =>
    have h0 : vebF n α 0 ≤ x := by
      dsimp only [vebF]
      rw [Ordinal.veblenWith_of_ne_zero (F n) hα.ne', Ordinal.derivFamily_zero]
      refine Ordinal.nfpFamily_le fun l => ?_
      induction l with
      | nil => exact zero_le (a := x)
      | cons δ l ihl =>
        simp only [List.foldr_cons]
        exact ((vebF_normal n δ.1).monotone ihl).trans_eq (hfix δ.1 δ.2)
    exact hlt.not_ge h0
  | add_one γ' _ =>
    have hlt' : vebF n α γ' < x := by
      by_contra! hge
      have hle' : sInf S ≤ γ' := csInf_le (OrderBot.bddBelow S) hge
      rw [hγeq] at hle'
      exact (lt_add_one γ').not_ge hle'
    have h1 : vebF n α (γ' + 1) ≤ x := by
      rw [← nextVebWith_vebF hα]
      exact nextVebWith_le_of_fix (add_one_le_of_lt hlt') hfix
    exact hlt.not_ge h1
  | limit γ' hlim _ =>
    obtain ⟨z, hz, hm⟩ := pre (vebF_normal n α) hlim.pos hlt
    have hgt : x < vebF n α (z + 1) := hm (z + 1) (lt_add_one z)
    have hle_z : sInf S ≤ z + 1 := csInf_le (OrderBot.bddBelow S) hgt.le
    rw [hγeq] at hle_z
    exact (hlim.add_one_lt hz).not_ge hle_z

/-- Interpolation for `nextVebWith n (α + ω ^ t) β` at `1 ≤ α`, `Ω ≤ β`, and `0 < t`. -/
theorem interpNextVebWith {n : ℕ} {α β t a z : O} (hα : 1 ≤ α) (hβ : Ω ≤ β) (ht : 0 < t)
    (e : E a) (d : HullT a z) (hz : z < nextVebWith n (α + ω ^ t) β) :
    ∃ y < t, HullT a y ∧ z < nextVebWith n (α + ω ^ (y + 1)) β := by
  have hαt_pos : 0 < α + ω ^ t := lt_of_lt_of_le zero_lt_one (hα.trans le_self_add)
  have hlam : ∀ γ < α + ω ^ t, γ + 1 < α + ω ^ t := by
    intro γ hγ
    by_cases hlim : ∀ y < t, y + 1 < t
    · obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_opow one_lt_omega0).strictMono (hlim y hy)))
    · push Not at hlim
      obtain ⟨s, hs, hle⟩ := hlim
      have ht_eq : t = s + 1 := le_antisymm hle (add_one_le_of_lt hs)
      rw [ht_eq, opow_add_one] at hγ ⊢
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos s omega0_pos)))
        omega0_pos hγ
      have hy1 : y + 1 < ω := by
        obtain ⟨k, rfl⟩ := lt_omega0.mp hy
        exact_mod_cast natCast_lt_omega0 (k + 1)
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos s omega0_pos)).strictMono hy1))
  have hΩ_lt (y : O) : Ω < nextVebWith n (α + ω ^ (y + 1)) β := hβ.trans_lt (lt_nextVebWith n _ β)
  have hE (y : O) : E (nextVebWith n (α + ω ^ (y + 1)) β) :=
    nextVebWith_E (lt_of_lt_of_le zero_lt_one (hα.trans le_self_add))
  have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
      nextVebWith n (α + ω ^ (y₁ + 1)) β ≤ nextVebWith n (α + ω ^ (y₂ + 1)) β :=
    nextVebWith_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) β
  have hlim_y (y : O) : ∀ γ < α + ω ^ (y + 1), γ + 1 < α + ω ^ (y + 1) := by
    intro γ hγ
    rw [opow_add_one] at hγ ⊢
    obtain ⟨w, hw, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos y omega0_pos)))
      omega0_pos hγ
    have hw1 : w + 1 < ω := by
      obtain ⟨k, rfl⟩ := lt_omega0.mp hw
      exact_mod_cast natCast_lt_omega0 (k + 1)
    exact (add_one_le_of_lt (hm (w + 1) (lt_add_one w))).trans_lt
      ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos y omega0_pos)).strictMono hw1))
  have hlt_of_lt_idx {y γ : O} (hγ : γ < α + ω ^ (y + 1)) :
      γ < nextVebWith n (α + ω ^ (y + 1)) β := by
    have hγ1 : γ + 1 < α + ω ^ (y + 1) := hlim_y y γ hγ
    calc γ < γ + 1 := lt_add_one γ
      _ ≤ vebF n (γ + 1) 0 := (vebF_zero_normal n).strictMono.id_le _
      _ ≤ vebF n (γ + 1) (nextVebWith n (α + ω ^ (y + 1)) β) :=
        (vebF_normal n _).monotone (zero_le (a := _))
      _ = nextVebWith n (α + ω ^ (y + 1)) β := vebF_nextVebWith hγ1
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, hlt_of_lt_idx ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ α + ω ^ (u + 1) := le_add_self
    · have hz' := hz.trans_le (nextVebWith_le_iSup_of_limit hαt_pos hlam β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      have hγ' : γ < α + ω ^ (y + 1) := hm (y + 1) (lt_add_one y)
      refine ⟨y, hy, .old (hy.trans (k.trans_lt hu)), ?_⟩
      calc u < vebF n γ (β + 1) := hltγ
        _ ≤ vebF n γ (nextVebWith n (α + ω ^ (y + 1)) β) :=
          (vebF_normal n γ).monotone (add_one_le_nextVebWith n _ β)
        _ = nextVebWith n (α + ω ^ (y + 1)) β := vebF_nextVebWith hγ'
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂,
      by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @veb m α' β' cα' cβ' ihα' ihβ' =>
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hαlt : α' < nextVebWith n (α + ω ^ t) β :=
        ((vebF_zero_normal m).strictMono.id_le α' |>.trans
          ((vebF_normal m α').monotone (zero_le (a := _)))).trans_lt hz
      have hβlt : β' < nextVebWith n (α + ω ^ t) β :=
        (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihα' hαlt
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullT a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullT a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullT a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : α' < nextVebWith n (α + ω ^ (y + 1)) β := l₁.trans_le (hmono (le_max_left ..))
      have l₂' : β' < nextVebWith n (α + ω ^ (y + 1)) β := l₂.trans_le (hmono (le_max_right ..))
      have hfix0 : vebF n 0 (nextVebWith n (α + ω ^ (y + 1)) β) =
          nextVebWith n (α + ω ^ (y + 1)) β :=
        vebF_nextVebWith (lt_of_lt_of_le zero_lt_one (hα.trans le_self_add))
      have hfixm : vebF m α' (nextVebWith n (α + ω ^ (y + 1)) β) =
          nextVebWith n (α + ω ^ (y + 1)) β := by
        rw [← hfix0]
        exact vebF_fix_lower hmn (by rwa [hfix0])
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebΩn, ← hfixm]
      exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
    · rcases lt_or_ge α' (α + ω ^ t) with hlt | hge
      · obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateT e cα' ht α hlt
        have hβlt : β' < nextVebWith m (α + ω ^ t) β :=
          (le_add_self.trans ((vebF_normal m α').strictMono.id_le _)).trans_lt hz
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullT a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullT a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullT a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : α' < α + ω ^ (y + 1) :=
          l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
        have l₂' : β' < nextVebWith m (α + ω ^ (y + 1)) β := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebΩn, ← vebF_nextVebWith l₁']
        exact (vebF_normal m α').strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
      · refine ⟨0, ht, .zero, ?_⟩
        have hle : vebΩn m α' β' ≤ β := by
          by_contra! hgt
          have hfix : ∀ δ < α + ω ^ t, vebF m δ (vebΩn m α' β') = vebΩn m α' β' :=
            fun δ hδ => vebF_vebF_of_lt m (hδ.trans_le hge) _
          exact hz.not_ge (nextVebWith_le_of_fix (add_one_le_of_lt hgt) hfix)
        exact hle.trans_lt (lt_nextVebWith m _ β)
    · rcases lt_or_ge (vebΩn m α' β') (α + ω ^ t) with hlt | hge
      · obtain ⟨y, hy, hc, l⟩ := interpolateT e (.veb cα' cβ') ht α hlt
        exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
      · refine ⟨0, ht, .zero, ?_⟩
        have hle : vebΩn m α' β' ≤ β := by
          by_contra! hgt
          have hfix : ∀ δ < α + ω ^ t, vebF n δ (vebΩn m α' β') = vebΩn m α' β' :=
            fun δ hδ => vebΩn_fix_lower hnm (hδ.trans_le hge)
          exact hz.not_ge (nextVebWith_le_of_fix (add_one_le_of_lt hgt) hfix)
        exact hle.trans_lt (lt_nextVebWith n _ β)

/-- Uniform `nextVebWith n`-advancing property on `U = D → D`. -/
def nextVebWoodT (n : ℕ) (γ : O) (p : O) (L : Fam U) : Prop :=
  ∀ ⦃q β G⦄, p ≤ q → Ω ≤ β → univT.R q β G →
    univT.R q (nextVebWith n γ β) (pair (fun v u => u v) G L)

theorem nextVebWoodT_to_woodTestT_vebΩn {n : ℕ} {α p : O} {L : Fam U} (hα : 0 < α)
    (hL : nextVebWoodT n α p L) :
    (woodTestT (vebΩn n α) (interpΦT_vebΩn n α)).R p 0 L := by
  intro q γ G pq d
  rw [O13Gain2.bill, opow_zero]
  have hres := hL pq (vebΩn_ge_Omega n α γ) d
  have heq : nextVebWith n α (vebΩn n α γ) = vebΩn n α (γ + 1) := by
    rw [vebΩn, vebΩn, ← add_assoc]
    exact nextVebWith_vebF hα (Ω + γ)
  rwa [heq] at hres

theorem nextVebWoodT_to_woodTestT_vebF {n : ℕ} {α p : O} {L : Fam U} (hα : Ω ≤ α)
    (hL : nextVebWoodT n α p L) :
    (woodTestT (vebF n α) (interpΦT_vebF n hα)).R p 0 L := by
  intro q γ G pq d
  have hα_pos : 0 < α := (omega_pos 1).trans_le hα
  rw [O13Gain2.bill, opow_zero]
  have hres := hL pq (vebF_ge_Omega_of_ge n hα γ) d
  rwa [nextVebWith_vebF hα_pos γ] at hres

/-- Derivative step on `nextVebWoodT`: `mu (mu ·)` advances `nextVebWoodT n α` to
`nextVebWoodT n (α + 1)` for every `n : ℕ` and `α ≥ 1`. -/
theorem nextVebWoodT_mu_mu {n : ℕ} {α p : O} {L : Fam U} (hα : 1 ≤ α)
    (hL : nextVebWoodT n α p L) :
    nextVebWoodT n (α + 1) p (pair (fun u _ => mu (mu u)) L (· = (D.z : D))) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  intro q β G pq hβ d
  let x₀ := nextVebWith n α β
  have hx₀_ge : β + 1 ≤ x₀ := add_one_le_nextVebWith n α β
  have hx₀_gt_Ω : Ω < x₀ := hβ.trans_lt (lt_nextVebWith n α β)
  obtain ⟨δ₀, hδ₀⟩ := exists_vebF_eq_of_fix (n := n) (x := x₀) hα_pos
    (fun δ hδ => vebF_nextVebWith hδ)
  have hstep1 : univT.R q x₀ (pair (fun v u => mu u v) G L) := by
    apply univT.project (hL pq hβ d)
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
  have hiter : ∃ g : ℕ → O, g 0 = x₀ ∧ (∀ k, vebF n α (g k) ≤ g (k + 1)) ∧
      (∀ k, g k ≤ g (k + 1)) ∧
      (∀ k, ∃ H, univT.R q (g k) H ∧ ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v)) := by
    rcases lt_or_ge α Ω with hαlt | hαge
    · have hΩlt : Ω < δ₀ := by
        by_contra! hle
        have h1 : x₀ ≤ Ω := by
          rw [← hδ₀]
          exact ((vebF_normal n α).monotone hle).trans_eq (vebF_Omega_of_lt n hαlt)
        exact hx₀_gt_Ω.not_ge h1
      let γ₀ := δ₀ - Ω
      have hγ₀ : vebΩn n α γ₀ = x₀ := by
        rw [vebΩn, Ordinal.add_sub_cancel_of_le hΩlt.le, hδ₀]
      let seq : ℕ → O := Nat.rec γ₀ (fun _ γ => γ + vebΩn n α γ)
      refine ⟨fun k => vebΩn n α (seq k), hγ₀, ?_, ?_, ?_⟩
      · intro k
        change vebF n α (vebΩn n α (seq k)) ≤ vebΩn n α (seq k + vebΩn n α (seq k))
        rw [vebΩn]
        exact (vebF_normal n α).monotone (le_add_self.trans le_add_self)
      · intro k
        change vebΩn n α (seq k) ≤ vebΩn n α (seq k + vebΩn n α (seq k))
        exact (interpΦT_vebΩn n α).normal.monotone le_self_add
      · intro k
        induction k with
        | zero =>
          refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
          change univT.R q (vebΩn n α γ₀) _
          rwa [hγ₀]
        | succ k ih =>
          obtain ⟨H, hr, hh⟩ := ih
          have hwt := nextVebWoodT_to_woodTestT_vebΩn hα_pos hL
          have hr' := mu_step_woodTestT (interpΦT_vebΩn n α) (vebΩn_E n α) pq hwt hr
          refine ⟨_, hr', fun v hv u hu => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
    · let seq : ℕ → O := Nat.rec δ₀ (fun _ δ => δ + vebF n α δ)
      refine ⟨fun k => vebF n α (seq k), hδ₀, ?_, ?_, ?_⟩
      · intro k
        change vebF n α (vebF n α (seq k)) ≤ vebF n α (seq k + vebF n α (seq k))
        exact (vebF_normal n α).monotone le_add_self
      · intro k
        change vebF n α (seq k) ≤ vebF n α (seq k + vebF n α (seq k))
        exact (vebF_normal n α).monotone le_self_add
      · intro k
        induction k with
        | zero =>
          refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
          change univT.R q (vebF n α δ₀) _
          rwa [hδ₀]
        | succ k ih =>
          obtain ⟨H, hr, hh⟩ := ih
          have hwt := nextVebWoodT_to_woodTestT_vebF hαge hL
          have hr' := mu_step_woodTestT (interpΦT_vebF n hαge) (vebF_E n α) pq hwt hr
          refine ⟨_, hr', fun v hv u hu => ?_⟩
          rw [Function.iterate_succ_apply']
          exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  obtain ⟨g, hg0, hgstep, hgmono, hguniv⟩ := hiter
  have hveb_le (k : ℕ) : (vebF n α)^[k] (β + 1) ≤ g k := by
    induction k with
    | zero => rw [hg0]; exact hx₀_ge
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((vebF_normal n α).monotone ih).trans (hgstep k)
  have hg_le_of_le {j k : ℕ} (h : j ≤ k) : g j ≤ g k := by
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hgmono m)
  have sub (m : ℕ) : Part univT.r univT.R
      (pair (fun v u => u v) G (pair (fun u _ => mu (mu u)) L (· = (D.z : D)))) q (g (2 ^ m - 1)) := by
    obtain ⟨H, hr, hh⟩ := hguniv (2 ^ m - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(mu u)^[2 ^ m] v, hpow ▸ hh v hv u hu, ?_⟩
    have h1 : Branch x ((mu u)^[2 ^ m] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := m) (.same _)
    exact chain h1 (mu_ge_wood_zero x (mu u) v)
  rw [nextVebWith_add_one_eq_nfp]
  refine univT.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q, qa, _, hk.trans_le ((hveb_le k).trans (hg_le_of_le hle)), sub (k + 1)⟩

/-- `nextVebTestT n` tests `C = U → U` as a Veblen-index transformer on `nextVebWoodT n`. -/
def nextVebTestT (n : ℕ) : TestT C where
  r := barkRel
  refl := fun _ _ _ _ => .same _
  R := fun p t K =>
    ∀ ⦃q α L⦄, p ≤ q → 1 ≤ α → nextVebWoodT n α q L →
      nextVebWoodT n (O13Gain2.bill α t) q (pair (fun u c => c u) L K)
  join := by
    intro p t P first co q α L pq hα hL q' β G qq' hβ d
    have sub {b w} (h : Part barkRel
        (fun p t K => ∀ ⦃q α L⦄, p ≤ q → 1 ≤ α → nextVebWoodT n α q L →
          nextVebWoodT n (O13Gain2.bill α t) q (pair (fun u c => c u) L K)) P b w)
        {c} (bc : b ≤ c) (qc : q' ≤ c) :
        Part univT.r univT.R (pair (fun v u => u v) G (pair (fun u c => c u) L P))
          c (nextVebWith n (O13Gain2.bill α w) β) := by
      obtain ⟨K, hk, s⟩ := h
      have hL' : nextVebWoodT n α c L := fun q'' β'' G'' cq'' hβ'' d'' =>
        hL (qq'.trans (qc.trans cq'')) hβ'' d''
      refine ⟨_, hk bc hα hL' le_rfl hβ (univT.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, y, hy, rfl⟩, rfl⟩
      obtain ⟨k, hkK, le⟩ := s (bc.trans hx) hy
      exact ⟨k u v, ⟨v, hv, k u, ⟨u, hu, k, hkK, rfl⟩, rfl⟩, le u v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univT.join ⟨q', le_rfl, _, sub h (bp.trans (pq.trans qq')) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q', qa, _, hz.trans_le (nextVebWith_mono_left (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u)))) β),
        sub h (bp.trans (pq.trans qq')) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpNextVebWith hα hβ k e c hz
    obtain ⟨b, ba, w, j, s⟩ := co a e ((pq.trans qq').trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, nextVebWith n (O13Gain2.bill α w) β,
      m.trans_le (nextVebWith_mono_left (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (add_one_le_of_lt j))) β),
      sub s (le_max_left ..) (le_max_right ..)⟩

theorem nextVebSchemeT (n : ℕ) : SchemeT (nextVebTestT n) bark where
  trans := fun h₁ h₂ u v => chain (h₁ u v) (h₂ u v)
  lim := fun _ _ _ k _ _ => by rw [bark]; exact .lim (n := k) (.same _)
  suc := fun _ _ _ k _ _ => by rw [bark]; exact .lim (n := k) (.same _)
  zero := by
    intro p t P d q α L pq hα hL q' β G qq' hβ dG
    have aux (j : ℕ) : ∃ M, nextVebWoodT n (α + ω ^ t * (j : O)) q' M ∧
        ∀ u, L u → ∀ c, P c → M (c^[j] u) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨L, fun q'' β'' G'' cq'' => hL (qq'.trans cq''), fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨M, hM, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d (pq.trans qq') (hα.trans le_self_add) hM, fun u hu c hc => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh u hu c hc, c, hc, rfl⟩
    have sub (m : ℕ) : Part univT.r univT.R
        (pair (fun v u => u v) G (pair (fun u c => c u) L (pair bark P (· = .z))))
        q' (nextVebWith n (α + ω ^ t * ((2 ^ m : ℕ) : O)) β) := by
      obtain ⟨M, hM, hh⟩ := aux (2 ^ m)
      refine ⟨_, hM le_rfl hβ dG, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c^[2 ^ m] u v, ⟨v, hv, c^[2 ^ m] u, hh u hu c hc, rfl⟩, ?_⟩
      rw [bark]; exact .lim (n := m) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univT.join ⟨q', le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    have hlam_pos : 0 < α + ω ^ t * ω := lt_of_lt_of_le zero_lt_one (hα.trans le_self_add)
    have hlam : ∀ γ < α + ω ^ t * ω, γ + 1 < α + ω ^ t * ω := by
      intro γ hγ
      obtain ⟨w, hw, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos)))
        omega0_pos hγ
      have hw1 : w + 1 < ω := by
        obtain ⟨k, rfl⟩ := lt_omega0.mp hw
        exact_mod_cast natCast_lt_omega0 (k + 1)
      exact (add_one_le_of_lt (hm (w + 1) (lt_add_one w))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos t omega0_pos)).strictMono hw1))
    have hz' := hz.trans_le (nextVebWith_le_iSup_of_limit hlam_pos hlam β)
    obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
    obtain ⟨j, hj⟩ := dyCof ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos))) hγ
    refine ⟨q', qa, _, ?_, sub j⟩
    calc z < vebF n γ (β + 1) := hltγ
      _ ≤ vebF n γ (nextVebWith n (α + ω ^ t * ((2 ^ j : ℕ) : O)) β) :=
        (vebF_normal n γ).monotone (add_one_le_nextVebWith n _ β)
      _ = nextVebWith n (α + ω ^ t * ((2 ^ j : ℕ) : O)) β := vebF_nextVebWith hj

def queryBNextVebT (n : ℕ) : TestT D :=
  promoteT (nextVebTestT n) queryB Branch (fun _ _ => .same _) (fun h c => queryB_branch_mono h c)

theorem queryBNextVebT_isBaseT (n : ℕ) : IsBaseT (queryBNextVebT n) where
  rel := rfl
  zero := by
    change LiftT (nextVebTestT n) queryB _ _ _
    intro p v G _ r
    apply diagonalT (nextVebSchemeT n) r
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨c, hc, fun u w => ?_⟩
    rw [queryB]; exact .ask (.same _)
  succ := fun d => riseT (nextVebTestT n) queryB D.s (fun _ _ _ k _ _ => by
    rw [queryB]; exact .lim (n := k) (.same _)) d

/-- `C_iter 1` (`nu mu`) satisfies `(nextVebTestT n).R 0 0 (one (C_iter 1))` for every `n : ℕ`. -/
theorem C1_nextVebTestT (n : ℕ) : (nextVebTestT n).R 0 0 (one (C_iter 1)) := by
  intro q α L _ hα hL q' β G qq' hβ dG
  rw [O13Gain2.bill, opow_zero]
  have hres := nextVebWoodT_mu_mu hα hL qq' hβ dG
  apply univT.project hres
  rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
  exact ⟨mu (mu u) v, ⟨v, hv, mu (mu u), ⟨u, hu, .z, rfl, rfl⟩, rfl⟩, C_double_le_succ 0 x u v⟩

theorem C_iter_nextVebTestT (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (nextVebTestT n).R 0 0 (one (C_iter k)) := by
  apply (nextVebTestT n).project (C1_nextVebTestT n)
  rintro x _ _ rfl
  exact ⟨C_iter 1, rfl, fun u w => C_iter_le_of_le hk x u w⟩

/-- Base case helper: `seed` advances `univT` by at least `+ 1`. -/
theorem woodTestT_id_seed : (woodTestT id interpΦT_id).R 0 0 (one seed) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero, id_eq]
  have hreq : univT.R q (O13Gain2.bill β β) (pair request G G) := by
    intro A hA m
    exact d A hA (m + 1) le_rfl (d A hA m)
  have hle : β + 1 ≤ O13Gain2.bill β β :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos β omega0_pos))
  apply univT.project (univT.weaken hreq le_rfl hle)
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨request v v, ⟨v, hv, v, hv, rfl⟩, ?_⟩
  change Branch x (request v v) (send v .z)
  rw [send]; exact .ask (.same _)

theorem mu_seed_stepT {q β : O} {G : Fam D} (d : univT.R q β G) :
    univT.R q (β + ω ^ (ω ^ β)) (pair (fun v u => mu u v) G (one seed)) := by
  have hq : LiftT (woodTestT id interpΦT_id) query q β G :=
    univT_to_base d (queryTestT id interpΦT_id) (queryTestT_isBaseT id interpΦT_id)
  have hqu := hq le_rfl ((woodTestT id interpΦT_id).weaken woodTestT_id_seed (zero_le (a := q)) le_rfl)
  rw [O13Gain2.bill, zero_add] at hqu
  have hres := hqu le_rfl d
  rw [O13Gain2.bill, id_eq] at hres
  apply univT.project hres
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  exact ⟨mu seed v, ⟨v, hv, query seed v, ⟨seed, rfl, v, hv, rfl⟩, rfl⟩, .same _⟩

/-- Base case (`n = 0`): `C_iter 1 seed` satisfies `(woodTestT (FΩ 0) (interpΦT_FΩ 0)).R 0 0`. -/
theorem C1_seed_woodTestT_FΩ_zero :
    (woodTestT (FΩ 0) (interpΦT_FΩ 0)).R 0 0 (one (C_iter 1 seed)) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero]
  let b := FΩ 0 β
  let f : O → O := fun y => y + ω ^ (ω ^ y)
  have hf_ge_succ (y : O) : y + 1 ≤ f y :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  have hf_ge_opow (y : O) : ω ^ y ≤ f y :=
    (opow_le_opow_right omega0_pos (right_le_opow y one_lt_omega0)).trans le_add_self
  have aux (k : ℕ) : ∃ H, univT.R q (f^[k] b) H ∧ ∀ g, G g → H ((mu seed)^[k] g) := by
    induction k with
    | zero => exact ⟨G, d, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, mu_seed_stepT hr, fun g hg => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu seed)^[k] g, hh g hg, seed, rfl, rfl⟩
  have hpow_le (k : ℕ) : (fun x : O => ω ^ x)^[k] (b + 1) ≤ f^[k + 1] b := by
    induction k with
    | zero => exact hf_ge_succ b
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (k + 1) b]
      exact (opow_le_opow_right omega0_pos ih).trans (hf_ge_opow _)
  have sub (m : ℕ) : Part univT.r univT.R
      (pair (fun v u => u v) G (one (C_iter 1 seed))) q (f^[2 ^ m] b) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ m)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    refine ⟨(mu seed)^[2 ^ m] g, hh g hg, ?_⟩
    have h1 : Branch x ((mu seed)^[2 ^ m] g) (wood (mu seed) .z g) := by
      rw [wood]; exact .lim (n := m) (.same _)
    have h2 : Branch x (wood (mu seed) .z g) (mu (mu seed) g) := mu_ge_wood_zero x (mu seed) g
    have h3 : Branch x (mu (mu seed) g) (C_iter 1 seed g) := C_double_le_succ 0 x seed g
    exact chain h1 (chain h2 h3)
  have hmono_iter : ∀ {j k : ℕ}, j ≤ k → f^[j] b ≤ f^[k] b := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => rw [Function.iterate_succ_apply']; exact ih.trans le_self_add
  have hF0_succ : FΩ 0 (β + 1) = Ordinal.nfp (fun x : O => ω ^ x) (b + 1) := by
    change Ordinal.epsilon (Ω + (β + 1)) = _
    rw [← add_assoc, Ordinal.epsilon_eq_deriv, Ordinal.deriv_add_one, ← Ordinal.epsilon_eq_deriv]
    rfl
  have hfold_eq : ∀ (l : List Unit),
      l.foldr (fun _ x => ω ^ x) (b + 1) = (fun x : O => ω ^ x)^[l.length] (b + 1) := by
    intro l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  rw [hF0_succ, Ordinal.nfp, Ordinal.nfpFamily]
  refine univT.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp hz
  rw [hfold_eq] at hl
  have hle : l.length + 1 ≤ 2 ^ (l.length + 1) := Nat.lt_two_pow_self.le
  exact ⟨q, qa, _, hl.trans_le ((hpow_le l.length).trans (hmono_iter hle)), sub (l.length + 1)⟩

/-- Any ordinal `β ≥ Ω` lies in `[FΩ n γ₀, FΩ n (γ₀ + 1))` for some `γ₀`. -/
theorem exists_FΩ_bracket (n : ℕ) {β : O} (hβ : Ω ≤ β) :
    ∃ γ₀, FΩ n γ₀ ≤ β ∧ β < FΩ n (γ₀ + 1) := by
  let S : Set O := {γ | β < FΩ n γ}
  have hne : S.Nonempty := ⟨β + 1, (lt_add_one β).trans_le ((FΩ_normal n).strictMono.id_le _)⟩
  have hmem : β < FΩ n (sInf S) := csInf_mem hne
  generalize hγeq : sInf S = γ₁
  rw [hγeq] at hmem
  induction γ₁ using Ordinal.limitRecOn with
  | zero =>
    rw [FΩ_zero] at hmem
    exact False.elim (hmem.not_ge hβ)
  | add_one γ₀ _ =>
    refine ⟨γ₀, ?_, hmem⟩
    by_contra! hgt
    have hle : sInf S ≤ γ₀ := csInf_le (OrderBot.bddBelow S) hgt
    rw [hγeq] at hle
    exact (lt_add_one γ₀).not_ge hle
  | limit γ₁ hlim _ =>
    obtain ⟨z, hz, hm⟩ := pre (FΩ_normal n) hlim.pos hmem
    have hgt : β < FΩ n (z + 1) := hm (z + 1) (lt_add_one z)
    have hle_z : sInf S ≤ z + 1 := csInf_le (OrderBot.bddBelow S) hgt
    rw [hγeq] at hle_z
    exact False.elim ((hlim.add_one_lt hz).not_ge hle_z)

/-- Step 1 of layer boosting: `(woodTestT (FΩ n)).R 0 0 (one (C_iter k seed))` (`1 ≤ k`)
yields `nextVebWoodT n 1 0 (one (C_iter (k + 1) seed))`. -/
theorem nextVebWoodT_of_woodTestT {n k : ℕ} (hk : 1 ≤ k)
    (hL : (woodTestT (FΩ n) (interpΦT_FΩ n)).R 0 0 (one (C_iter k seed))) :
    nextVebWoodT n 1 0 (one (C_iter (k + 1) seed)) := by
  intro q β G _ hβ d
  obtain ⟨γ₀, hγ₀_le, hγ₀_lt⟩ := exists_FΩ_bracket n hβ
  have d0 : univT.R q (FΩ n γ₀) G := univT.weaken d le_rfl hγ₀_le
  have h1_raw := hL (zero_le (a := q)) d0
  rw [O13Gain2.bill, opow_zero] at h1_raw
  have hstep1 : univT.R q (FΩ n (γ₀ + 1)) (pair (fun v u => mu u v) G (one (C_iter k seed))) := by
    apply univT.project h1_raw
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    exact ⟨C_iter k seed v, ⟨v, hv, C_iter k seed, rfl, rfl⟩, mu_ge_self x (C_iter k seed) v⟩
  let seq : ℕ → O := Nat.rec (γ₀ + 1) (fun _ γ => γ + FΩ n γ)
  have hF_le_step (j : ℕ) : F n (FΩ n (seq j)) ≤ FΩ n (seq (j + 1)) := by
    change F n (FΩ n (seq j)) ≤ F n (Ω + (seq j + FΩ n (seq j)))
    exact (F_normal n).monotone (le_add_self.trans le_add_self)
  have hF_mono : ∀ {i j : ℕ}, i ≤ j → FΩ n (seq i) ≤ FΩ n (seq j) := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact ih.trans ((FΩ_normal n).monotone le_self_add)
  have hiter_le (j : ℕ) : (F n)^[j] (β + 1) ≤ FΩ n (seq j) := by
    induction j with
    | zero => exact add_one_le_of_lt hγ₀_lt
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ((F_normal n).monotone ih).trans (hF_le_step j)
  have aux (j : ℕ) : ∃ H, univT.R q (FΩ n (seq j)) H ∧
      ∀ v, G v → H ((mu (C_iter k seed))^[j + 1] v) := by
    induction j with
    | zero =>
      exact ⟨pair (fun v u => mu u v) G (one (C_iter k seed)), hstep1,
        fun v hv => ⟨v, hv, C_iter k seed, rfl, rfl⟩⟩
    | succ j ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestT (interpΦT_FΩ n) (FΩ_E n) (zero_le (a := q)) hL hr
      refine ⟨_, hr', fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu (C_iter k seed))^[j + 1] v, hh v hv, C_iter k seed, rfl, rfl⟩
  have sub (m : ℕ) : Part univT.r univT.R
      (pair (fun v u => u v) G (one (C_iter (k + 1) seed))) q (FΩ n (seq (2 ^ m - 1))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ m - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    have hpow : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(mu (C_iter k seed))^[2 ^ m] v, hpow ▸ hh v hv, ?_⟩
    have b1 : Branch x ((mu (C_iter k seed))^[2 ^ m] v) (wood (mu (C_iter k seed)) .z v) := by
      rw [wood]; exact .lim (n := m) (.same _)
    have b2 : Branch x (wood (mu (C_iter k seed)) .z v) (mu (mu (C_iter k seed)) v) :=
      mu_ge_wood_zero x (mu (C_iter k seed)) v
    have b3 : Branch x (mu (mu (C_iter k seed)) v) (C_iter 1 (C_iter k seed) v) :=
      C_double_le_succ 0 x (C_iter k seed) v
    have b4 : Branch x (C_iter 1 (C_iter k seed) v) (C_iter k (C_iter k seed) v) :=
      C_iter_le_of_le hk x (C_iter k seed) v
    have b5 : Branch x (C_iter k (C_iter k seed) v) (C_iter (k + 1) seed v) :=
      C_double_le_succ k x seed v
    exact chain b1 (chain b2 (chain b3 (chain b4 b5)))
  rw [nextVebWith_one_eq_nfp]
  refine univT.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : j ≤ 2 ^ (j + 1) - 1 := by
    have : j + 1 ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q, qa, _, hj.trans_le ((hiter_le j).trans (hF_mono hle)), sub (j + 1)⟩

/-- Step 2 of layer boosting: `C_iter (k + 2) seed` advances any `t ≥ Ω` to `nextVebWith n t t`. -/
theorem C_iter_nextVebWith_diag {n k : ℕ} (hk : 1 ≤ k)
    (hW : nextVebWoodT n 1 0 (one (C_iter (k + 1) seed)))
    {q t : O} {G : Fam D} (ht : Ω ≤ t) (d : univT.R q t G) :
    univT.R q (nextVebWith n t t) (pair (fun v u => u v) G (one (C_iter (k + 2) seed))) := by
  have hq : LiftT (nextVebTestT n) queryB q t G :=
    univT_to_base d (queryBNextVebT n) (queryBNextVebT_isBaseT n)
  have hqc : (nextVebTestT n).R q (O13Gain2.bill 0 t) (pair queryB (one (C_iter k)) G) :=
    hq le_rfl ((nextVebTestT n).weaken (C_iter_nextVebTestT n hk) (zero_le (a := q)) le_rfl)
  let α₁ := O13Gain2.bill 1 (O13Gain2.bill 0 t)
  have h1 : nextVebWoodT n α₁ q
      (pair (fun u c => c u) (one (C_iter (k + 1) seed)) (pair queryB (one (C_iter k)) G)) :=
    hqc le_rfl le_rfl (fun q' β' G' _ => hW (zero_le (a := q')))
  have hres := h1 le_rfl ht d
  have ht_le : t ≤ α₁ := by
    dsimp only [α₁, O13Gain2.bill]
    rw [zero_add]
    exact ((right_le_opow t one_lt_omega0).trans (right_le_opow _ one_lt_omega0)).trans le_add_self
  have hres' := univT.weaken hres le_rfl (nextVebWith_mono_left ht_le t)
  apply univT.project hres'
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨queryB (C_iter k) v (C_iter (k + 1) seed) v,
    ⟨v, hv, queryB (C_iter k) v (C_iter (k + 1) seed),
      ⟨C_iter (k + 1) seed, rfl, queryB (C_iter k) v, ⟨C_iter k, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have hnu : queryB (C_iter k) v (C_iter (k + 1) seed) v =
      C_iter (k + 1) (C_iter (k + 1) seed) v := by
    have hsucc : C_iter (k + 1) = nu (C_iter k) := Function.iterate_succ_apply' nu k mu
    rw [hsucc, nu]
  rw [hnu]
  exact C_double_le_succ (k + 1) x seed v

/-- Step 3 of layer boosting: `(woodTestT (FΩ n)).R 0 0 (one (C_iter k seed))` (`1 ≤ k`)
yields `(woodTestT (FΩ (n + 1))).R 0 0 (one (C_iter (k + 3) seed))`. -/
theorem woodTestT_layer_step {n k : ℕ} (hk : 1 ≤ k)
    (hL : (woodTestT (FΩ n) (interpΦT_FΩ n)).R 0 0 (one (C_iter k seed))) :
    (woodTestT (FΩ (n + 1)) (interpΦT_FΩ (n + 1))).R 0 0 (one (C_iter (k + 3) seed)) := by
  have hW := nextVebWoodT_of_woodTestT hk hL
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero]
  let g : O → O := fun x => nextVebWith n x x
  have hg_ge_Omega : ∀ {x : O}, Ω ≤ x → Ω ≤ g x := fun hx => hx.trans (lt_nextVebWith n _ _).le
  have hg_succ_lt : ∀ {x : O}, Ω ≤ x → x + 1 < g x := by
    intro x hx
    have hE : E (g x) := nextVebWith_E ((omega_pos 1).trans_le hx)
    exact isPrincipal_add_of_E hE (lt_nextVebWith n x x)
      ((one_lt_omega0.trans omega0_lt_omega_one).trans_le (hg_ge_Omega hx))
  have hgg_ge_veb : ∀ {x : O}, Ω ≤ x → vebF n (x + 1) 0 ≤ g (g x) := by
    intro x hx
    calc vebF n (x + 1) 0
        ≤ vebF n (x + 1) (g (g x)) := (vebF_normal n _).monotone (zero_le (a := _))
      _ = g (g x) := vebF_nextVebWith (hg_succ_lt hx)
  have hiter_ge_Omega : ∀ j, Ω ≤ g^[j] (FΩ (n + 1) β) := by
    intro j
    induction j with
    | zero => exact FΩ_ge_Omega (n + 1) β
    | succ j ih => rw [Function.iterate_succ_apply']; exact hg_ge_Omega ih
  have aux (j : ℕ) : ∃ H, univT.R q (g^[j] (FΩ (n + 1) β)) H ∧
      ∀ v, G v → H ((C_iter (k + 2) seed)^[j] v) := by
    induction j with
    | zero => exact ⟨G, d, fun _ h => h⟩
    | succ j ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, C_iter_nextVebWith_diag hk hW (hiter_ge_Omega j) hr, fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(C_iter (k + 2) seed)^[j] v, hh v hv, C_iter (k + 2) seed, rfl, rfl⟩
  have hmono_g : ∀ {i j : ℕ}, i ≤ j → g^[i] (FΩ (n + 1) β) ≤ g^[j] (FΩ (n + 1) β) := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_nextVebWith n _ _).le
  have hfp_le (j : ℕ) :
      (fun x => vebF n x 0)^[j] (FΩ (n + 1) β + 1) ≤ g^[2 * (j + 1)] (FΩ (n + 1) β) := by
    induction j with
    | zero =>
      calc FΩ (n + 1) β + 1 ≤ g (FΩ (n + 1) β) := (hg_succ_lt (FΩ_ge_Omega (n + 1) β)).le
        _ ≤ g (g (FΩ (n + 1) β)) := (lt_nextVebWith n _ _).le
    | succ j ih =>
      have hstep : 2 * (j + 1 + 1) = 2 * (j + 1) + 2 := by omega
      rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      have h1 : vebF n ((fun x => vebF n x 0)^[j] (FΩ (n + 1) β + 1)) 0 ≤
          vebF n (g^[2 * (j + 1)] (FΩ (n + 1) β) + 1) 0 :=
        (vebF_zero_normal n).monotone (ih.trans (lt_add_one _).le)
      exact h1.trans (hgg_ge_veb (hiter_ge_Omega (2 * (j + 1))))
  have sub (m : ℕ) : Part univT.r univT.R
      (pair (fun v u => u v) G (one (C_iter (k + 3) seed))) q (g^[2 ^ m] (FΩ (n + 1) β)) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ m)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    refine ⟨(C_iter (k + 2) seed)^[2 ^ m] v, hh v hv, ?_⟩
    have b1 : Branch x ((C_iter (k + 2) seed)^[2 ^ m] v) (wood (C_iter (k + 2) seed) .z v) := by
      rw [wood]; exact .lim (n := m) (.same _)
    have b2 : Branch x (wood (C_iter (k + 2) seed) .z v) (mu (C_iter (k + 2) seed) v) :=
      mu_ge_wood_zero x (C_iter (k + 2) seed) v
    have b3 : Branch x (mu (C_iter (k + 2) seed) v)
        (C_iter (k + 2) (C_iter (k + 2) seed) v) :=
      C_iter_le_of_le (Nat.zero_le (k + 2)) x (C_iter (k + 2) seed) v
    have b4 : Branch x (C_iter (k + 2) (C_iter (k + 2) seed) v) (C_iter (k + 3) seed v) :=
      C_double_le_succ (k + 2) x seed v
    exact chain b1 (chain b2 (chain b3 b4))
  have hfold_eq : ∀ (f : O → O) (a : O) (l : List Unit),
      l.foldr (fun _ => f) a = f^[l.length] a := by
    intro f a l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  have hF_succ : FΩ (n + 1) (β + 1) =
      Ordinal.nfp (fun x => vebF n x 0) (FΩ (n + 1) β + 1) := by
    change Ordinal.deriv (fun α => vebF n α 0) (Ω + (β + 1)) = _
    rw [← add_assoc, Ordinal.deriv_add_one]
    rfl
  rw [hF_succ, Ordinal.nfp, Ordinal.nfpFamily]
  refine univT.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp hz
  rw [hfold_eq] at hl
  have hle : 2 * (l.length + 1) ≤ 2 ^ (l.length + 2) := by
    have : l.length + 1 ≤ 2 ^ (l.length + 1) := Nat.lt_two_pow_self.le
    rw [Nat.pow_succ]; omega
  exact ⟨q, qa, _, hl.trans_le ((hfp_le l.length).trans (hmono_g hle)), sub (l.length + 2)⟩

/-- **Uniform Layer-Boosting Induction**: for EVERY `n : ℕ`,
`C_iter (3 * n + 1) seed` satisfies `(woodTestT (FΩ n) (interpΦT_FΩ n)).R 0 0`. -/
theorem C_iter_woodTestT_FΩ (n : ℕ) :
    (woodTestT (FΩ n) (interpΦT_FΩ n)).R 0 0 (one (C_iter (3 * n + 1) seed)) := by
  induction n with
  | zero => exact C1_seed_woodTestT_FΩ_zero
  | succ n ih =>
    have hstep := woodTestT_layer_step (by omega : 1 ≤ 3 * n + 1) ih
    have hidx : 3 * n + 1 + 3 = 3 * (n + 1) + 1 := by omega
    rwa [hidx] at hstep

end UniformLayerBoosting

/-! ### Section 5: Headline lower bounds on `BOCutSeries.gain 2` and strict ternary-Veblen chain -/

section HeadlineResults

/-- For every `n : ℕ`, `dy nu mu (3 * n + 2) seed .z` has `StrongAllT (Ordinal.deriv (FΩ n) 0)`. -/
theorem dy_nu_mu_strongAllT_deriv_FΩ (n : ℕ) :
    StrongAllT (Ordinal.deriv (FΩ n) 0) (dy nu mu (3 * n + 2) seed .z) := by
  let seq : ℕ → O := Nat.rec 0 (fun _ β => β + FΩ n β)
  have hseq_mono : ∀ {i j : ℕ}, i ≤ j → FΩ n (seq i) ≤ FΩ n (seq j) := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans ((FΩ_normal n).monotone le_self_add)
  have hiter_le (k : ℕ) : (FΩ n)^[k] 0 ≤ FΩ n (seq k) := by
    induction k with
    | zero => exact zero_le (a := _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change FΩ n ((FΩ n)^[k] 0) ≤ FΩ n (seq k + FΩ n (seq k))
      exact (FΩ_normal n).monotone (ih.trans le_add_self)
  have aux (k : ℕ) : ∃ H, univT.R 0 (FΩ n (seq k)) H ∧
      H ((mu (C_iter (3 * n + 1) seed))^[k] .z) := by
    induction k with
    | zero =>
      refine ⟨one .z, ?_, rfl⟩
      change univT.R 0 (FΩ n 0) (one .z)
      rw [FΩ_zero]; exact startAllT
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestT (interpΦT_FΩ n) (FΩ_E n) le_rfl (C_iter_woodTestT_FΩ n) hr
      refine ⟨_, hr', ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu (C_iter (3 * n + 1) seed))^[k] .z, hh, C_iter (3 * n + 1) seed, rfl, rfl⟩
  have sub (m : ℕ) : Part univT.r univT.R
      (one (dy nu mu (3 * n + 2) seed .z)) 0 (FΩ n (seq (2 ^ m))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ m)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ rfl
    refine ⟨(mu (C_iter (3 * n + 1) seed))^[2 ^ m] .z, hh, ?_⟩
    have b1 : Branch x ((mu (C_iter (3 * n + 1) seed))^[2 ^ m] .z)
        (wood (mu (C_iter (3 * n + 1) seed)) .z .z) := by
      rw [wood]; exact .lim (n := m) (.same _)
    have b2 : Branch x (wood (mu (C_iter (3 * n + 1) seed)) .z .z)
        (mu (mu (C_iter (3 * n + 1) seed)) .z) :=
      mu_ge_wood_zero x (mu (C_iter (3 * n + 1) seed)) .z
    have b3 : Branch x (mu (mu (C_iter (3 * n + 1) seed)) .z)
        (C_iter 1 (C_iter (3 * n + 1) seed) .z) :=
      C_double_le_succ 0 x (C_iter (3 * n + 1) seed) .z
    have b4 : Branch x (C_iter 1 (C_iter (3 * n + 1) seed) .z)
        (C_iter (3 * n + 1) (C_iter (3 * n + 1) seed) .z) :=
      C_iter_le_of_le (by omega : 1 ≤ 3 * n + 1) x (C_iter (3 * n + 1) seed) .z
    have b5 : Branch x (C_iter (3 * n + 1) (C_iter (3 * n + 1) seed) .z)
        (C_iter (3 * n + 2) seed .z) :=
      C_double_le_succ (3 * n + 1) x seed .z
    have b6 : Branch x (C_iter (3 * n + 2) seed .z) (dy nu mu (3 * n + 2) seed .z) :=
      C_iter_le_of_le (Nat.lt_two_pow_self (n := 3 * n + 2)).le x seed .z
    exact chain b1 (chain b2 (chain b3 (chain b4 (chain b5 b6))))
  have hfold_eq : ∀ (l : List Unit), l.foldr (fun _ => FΩ n) 0 = (FΩ n)^[l.length] 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  rw [strongAllT_iff_univT, Ordinal.deriv_zero_right, Ordinal.nfp, Ordinal.nfpFamily]
  refine univT.join ⟨0, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp hz
  rw [hfold_eq] at hl
  have hle : l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
  exact ⟨0, qa, _, hl.trans_le ((hiter_le l.length).trans (hseq_mono hle)), sub l.length⟩

/-- For every `n : ℕ`, `psiT (Ordinal.deriv (FΩ n) 0) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_ge_psiT_deriv_FΩ (n : ℕ) :
    psiT (Ordinal.deriv (FΩ n) 0) 0 ≤ BOCutSeries.gain 2 :=
  strongAllT_dy_nu_mu_to_gain2 (dy_nu_mu_strongAllT_deriv_FΩ n)

theorem FΩ_one_lt_deriv_FΩ_zero (n : ℕ) : FΩ n 1 < Ordinal.deriv (FΩ n) 0 := by
  have hfix : FΩ n (Ordinal.deriv (FΩ n) 0) = Ordinal.deriv (FΩ n) 0 :=
    (Ordinal.mem_range_deriv (FΩ_normal n)).mp ⟨0, rfl⟩
  have h1 : (1 : O) < Ordinal.deriv (FΩ n) 0 := by
    calc (1 : O) < ω := one_lt_omega0
      _ < Ω := omega0_lt_omega_one
      _ = FΩ n 0 := (FΩ_zero n).symm
      _ ≤ FΩ n (Ordinal.deriv (FΩ n) 0) := (FΩ_normal n).monotone (zero_le (a := _))
      _ = Ordinal.deriv (FΩ n) 0 := hfix
  calc FΩ n 1 < FΩ n (Ordinal.deriv (FΩ n) 0) := (FΩ_normal n).strictMono h1
    _ = Ordinal.deriv (FΩ n) 0 := hfix

/-- For every `n : ℕ`, `psiT (FΩ n 1) 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_ge_psiT_FΩ_one (n : ℕ) :
    psiT (FΩ n 1) 0 ≤ BOCutSeries.gain 2 :=
  (psiT_mono (FΩ_one_lt_deriv_FΩ_zero n).le (omega_pos 1)).trans (gain2_ge_psiT_deriv_FΩ n)

/-- The collapsed finite-layer tower `n ↦ psiT (FΩ n 1) 0` is strictly increasing. -/
theorem psiT_FΩ_one_strictMono : StrictMono (fun n : ℕ => psiT (FΩ n 1) 0) :=
  strictMono_nat_of_lt_succ fun n =>
    psiT_strictMono_of_hull (FΩ_lt_FΩ_succ n) (omega_pos 1) (HullT.FΩ_mem n .one)

/-- `psiT ternaryVeblenOmega 0 = ⨆ n : ℕ, psiT (FΩ n 1) 0`. -/
theorem psiT_ternaryVeblenOmega_eq_iSup :
    psiT ternaryVeblenOmega 0 = ⨆ n : ℕ, psiT (FΩ n 1) 0 :=
  psiT_iSup_eq FΩ_one_strictMono.monotone (omega_pos 1) psiT_FΩ_one_strictMono

/-- **Headline Theorem**: `psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2`
(where `ternaryVeblenOmega = ⨆ n : ℕ, FΩ n 1`, i.e., `φ(ω, 0, Ω)`).
Unconditional in ZFC (only `propext`, `Classical.choice`, `Quot.sound`). -/
theorem gain2_ge_psiT_ternaryVeblenOmega :
    psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2 := by
  rw [psiT_ternaryVeblenOmega_eq_iSup]
  exact Ordinal.iSup_le gain2_ge_psiT_FΩ_one

/-- For every `n : ℕ`, `psiT (FΩ n 1) 0 < psiT ternaryVeblenOmega 0`. -/
theorem psiT_FΩ_one_lt_ternaryVeblenOmega (n : ℕ) :
    psiT (FΩ n 1) 0 < psiT ternaryVeblenOmega 0 := by
  rw [psiT_ternaryVeblenOmega_eq_iSup]
  exact (psiT_FΩ_one_strictMono (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun k : ℕ => psiT (FΩ k 1) 0) (n + 1))

private theorem add_eq_right_of_E {x y : O} (hE : E y) (hxy : x < y) : x + y = y := by
  refine le_antisymm ?_ le_add_self
  have hprin : Ordinal.IsPrincipal (· + ·) y := by
    rw [← hE]; exact Ordinal.isPrincipal_add_omega0_opow y
  by_contra! hgt
  have hlim : Order.IsSuccLimit y := by
    rw [← hE]; exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (ep hE).ne'
  obtain ⟨z, hz, hm⟩ := pre (isNormal_add_right x) hlim.pos hgt
  exact (hm (z + 1) (lt_add_one z)).not_ge (hprin hxy (hlim.add_one_lt hz)).le

theorem deriv_FΩ_zero_le_vebΩn_one_one (n : ℕ) :
    Ordinal.deriv (FΩ n) 0 ≤ vebΩn n 1 1 := by
  have hΩlt : Ω < vebΩn n 1 1 := vebΩn_gt_Omega_of_pos n 1 zero_lt_one
  have hadd : Ω + vebΩn n 1 1 = vebΩn n 1 1 := add_eq_right_of_E (vebΩn_E n 1 1) hΩlt
  have hfix : FΩ n (vebΩn n 1 1) = vebΩn n 1 1 := by
    change F n (Ω + vebΩn n 1 1) = vebΩn n 1 1
    rw [hadd, ← vebF_zero n, vebΩn]
    exact vebF_vebF_of_lt n zero_lt_one (Ω + 1)
  rw [Ordinal.deriv_zero_right, Ordinal.nfp, Ordinal.nfpFamily]
  refine Ordinal.iSup_le fun l => ?_
  induction l with
  | nil => exact zero_le (a := _)
  | cons _ l ih =>
    simp only [List.foldr_cons]
    exact ((FΩ_normal n).monotone ih).trans_eq hfix

theorem vebΩn_one_one_lt_FΩ_succ_one (n : ℕ) :
    vebΩn n 1 1 < FΩ (n + 1) 1 := by
  have hΩlt : Ω < FΩ (n + 1) 1 := FΩ_gt_Omega_of_pos (n + 1) zero_lt_one
  have h1lt : (1 : O) < FΩ (n + 1) 1 :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans hΩlt
  have hΩ1lt : Ω + 1 < FΩ (n + 1) 1 :=
    isPrincipal_add_of_E (FΩ_E (n + 1) 1) hΩlt h1lt
  have hfix : vebF n 1 (FΩ (n + 1) 1) = FΩ (n + 1) 1 :=
    F_succ_fix_vebF n h1lt
  rw [vebΩn, ← hfix]
  exact (vebF_normal n 1).strictMono hΩ1lt

/-- Strictly separates the new ternary-Veblen tower from the previous A-R1131 frontier
`psiV (deriv gammaΩ 0) 0`. -/
theorem psiV_deriv_gammaΩ_lt_psiT_FΩ_two :
    psiV (Ordinal.deriv gammaΩ 0) 0 < psiT (FΩ 2 1) 0 := by
  have h2 : Ordinal.deriv gammaΩ 0 = Ordinal.deriv (FΩ 1) 0 := by
    congr 1; funext β; exact (FΩ_one_eq_gammaΩ β).symm
  rw [h2]
  have h1 : psiV (Ordinal.deriv (FΩ 1) 0) 0 ≤ psiT (Ordinal.deriv (FΩ 1) 0) 0 :=
    psiV_le_psiT _ (omega_pos 1)
  have h3 : psiT (Ordinal.deriv (FΩ 1) 0) 0 ≤ psiT (vebΩn 1 1 1) 0 :=
    psiT_mono (deriv_FΩ_zero_le_vebΩn_one_one 1) (omega_pos 1)
  have h4 : psiT (vebΩn 1 1 1) 0 < psiT (FΩ 2 1) 0 :=
    psiT_strictMono_of_hull (vebΩn_one_one_lt_FΩ_succ_one 1) (omega_pos 1)
      (.veb (n := 1) .one .one)
  exact (h1.trans h3).trans_lt h4

/-- **Complete strict separation chain** extending A-R1131 (`gain2_strict_landmark_chain`)
past `psiV (deriv gammaΩ 0) 0`, through the entire infinite strictly increasing tower
`n ↦ psiT (FΩ n 1) 0`, up to `psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2`. -/
theorem gain2_ternary_strict_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (band Ω) 0 ∧
    psiV (band Ω) 0 < psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 < psiT (FΩ 2 1) 0 ∧
    (∀ n : ℕ, psiT (FΩ n 1) 0 < psiT (FΩ (n + 1) 1) 0) ∧
    (∀ n : ℕ, psiT (FΩ n 1) 0 < psiT ternaryVeblenOmega 0) ∧
    psiT ternaryVeblenOmega 0 ≤ BOCutSeries.gain 2 := by
  have hprev := gain2_strict_landmark_chain
  refine ⟨hprev.1, hprev.2.1, ?_, psiV_deriv_gammaΩ_lt_psiT_FΩ_two,
    fun n => psiT_FΩ_one_strictMono (Nat.lt_succ_self n),
    psiT_FΩ_one_lt_ternaryVeblenOmega,
    gain2_ge_psiT_ternaryVeblenOmega⟩
  exact hprev.2.2.1.trans (hprev.2.2.2.1.trans (hprev.2.2.2.2.1.trans
    (hprev.2.2.2.2.2.1.trans (hprev.2.2.2.2.2.2.1.trans
      (hprev.2.2.2.2.2.2.2.1.trans (hprev.2.2.2.2.2.2.2.2.1.trans
        hprev.2.2.2.2.2.2.2.2.2.1))))))

end HeadlineResults

end LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse

#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.C_iter_woodTestT_FΩ
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.dy_nu_mu_strongAllT_deriv_FΩ
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.gain2_ge_psiT_deriv_FΩ
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.gain2_ge_psiT_FΩ_one
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.psiT_FΩ_one_strictMono
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.psiT_ternaryVeblenOmega_eq_iSup
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.gain2_ge_psiT_ternaryVeblenOmega
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.psiV_deriv_gammaΩ_lt_psiT_FΩ_two
#print axioms LogicUnity.CrossRepo.Gain2TernaryVeblenCollapse.gain2_ternary_strict_chain
