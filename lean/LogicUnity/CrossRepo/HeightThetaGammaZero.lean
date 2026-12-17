import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.RnGammaZero
import LogicUnity.CrossRepo.RoadmapHeight
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import R1Calculator

/-!
# HEIGHT: Exact Level-1 `theta stdΩ 2 1`, Binary Veblen Calibration of `theta stdΩ 2 0`, and `bigTheta stdΩ 2 2 0 = Γ₀ < coreBound`

Advances `ROADMAP.md` active target **HEIGHT** (`coreBound = Wilken2021.oneInf stdΩ`
via `RoadmapHeight.internal_test`), continuing from `2026-12-17-HeightThetaTwoLevel.lean`:

1. **Cardinal closure of `stdΩ 1 = ω₁` and `stdΩ 2 = ω₂`:**
   - `opow_omega_lt_stdΩ_one`, `veblen_lt_stdΩ_one`, `gamma0_lt_stdΩ_one`, `mul_lt_stdΩ_succ`.
2. **Exact level-1 collapse `theta stdΩ 2 1`:**
   - `theta_std_two_one_lt_Omega1`: `∀ η < stdΩ 1, theta stdΩ 2 1 η = stdΩ 1 * ω ^ η`.
   - `theta_std_two_one_Omega1`: `theta stdΩ 2 1 (stdΩ 1) = stdΩ 1 * stdΩ 1`.
   - `theta_std_two_one_lt_sq_iff`: `theta stdΩ 2 1 ξ < stdΩ 1 * stdΩ 1 ↔ ξ < stdΩ 1`.
3. **Exact binary Veblen formula for `theta stdΩ 2 0` below `Ω₁ · Γ₀`:**
   - `theta_std_two_zero_veblen`:
     `∀ γ < Γ₀, ∀ α < stdΩ 1, theta stdΩ 2 0 (stdΩ 1 * γ + α) = veblen γ (veblenShift γ α)`.
   - Corollaries: `theta stdΩ 2 0 (stdΩ 1 * γ) = veblen γ 0` (`γ < Γ₀`),
     `theta stdΩ 2 0 (stdΩ 1 * 2) = veblen 2 0`,
     `theta stdΩ 2 0 (stdΩ 1 * ω) = veblen ω 0`,
     and `∀ α < veblen 2 0, theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α`.
4. **Exact Feferman–Schütte collapse and `coreBound` bridge:**
   - `theta_std_two_zero_Omega1_sq`: `theta stdΩ 2 0 (stdΩ 1 * stdΩ 1) = Γ₀`.
   - `bigTheta_std_two_two_zero_eq_gamma0`: `bigTheta stdΩ 2 2 0 = Γ₀`.
   - `bigTheta_std_two_two_zero_lt_coreBound`: `bigTheta stdΩ 2 2 0 < coreBound`.
   - `bigTheta_std_two_two_zero_lt_oneInf`: `bigTheta stdΩ 2 2 0 < oneInf stdΩ`.
5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightThetaGammaZero

open Classical Ordinal Cardinal Set
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.RnGammaZero (omega0_opow_veblen_of_pos veblen_pos_all
  veblen_succ_split veblen_limit_split gamma0_lt_unmarkedOrderType)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType_le_coreBound)
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### 1. Cardinal closure of `stdΩ 1 = ω₁` and `stdΩ 2 = ω₂` -/

theorem omega0_lt_stdΩ_one : (ω : O) < stdΩ 1 := by
  rw [← stdLadder.card_ord 0, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
  exact stdLadder.aleph0_lt 0

theorem opow_omega_lt_stdΩ_one {α : O} (h : α < stdΩ 1) : ω ^ α < stdΩ 1 := by
  have := isPrincipal_opow_ord (stdLadder.regular 0).aleph0_le
    (by rw [stdLadder.card_ord 0]; exact omega0_lt_stdΩ_one)
    (by rw [stdLadder.card_ord 0]; exact h)
  simpa [stdLadder.card_ord 0] using this

theorem mul_lt_stdΩ_succ {m : ℕ} {a b : O}
    (ha : a < stdΩ (m + 1)) (hb : b < stdΩ (m + 1)) : a * b < stdΩ (m + 1) := by
  have := isPrincipal_mul_ord (stdLadder.regular m).aleph0_le
    (by rw [stdLadder.card_ord m]; exact ha)
    (by rw [stdLadder.card_ord m]; exact hb)
  simpa [stdLadder.card_ord m] using this

theorem nfpFamily_lt_stdΩ_one {ι : Type} (hι : #ι < (stdΩ 1).card)
    {f : ι → O → O} (hf : ∀ i x, x < stdΩ 1 → f i x < stdΩ 1)
    {x : O} (hx : x < stdΩ 1) : nfpFamily f x < stdΩ 1 := by
  unfold nfpFamily
  apply Ordinal.iSup_lt_of_lt_cof
  · rw [stdLadder.cof_eq 0]
    have hlist : #(List ι) ≤ max ℵ₀ #ι := Cardinal.mk_list_le_max ι
    exact hlist.trans_lt (max_lt (stdLadder.aleph0_lt 0) hι)
  · intro l
    induction l with
    | nil => exact hx
    | cons i tl ih => exact hf i _ ih

theorem iSup_Iio_lt_stdΩ_one {α : O} (hα : α < stdΩ 1)
    {g : Set.Iio α → O} (hg : ∀ b : Set.Iio α, g b < stdΩ 1) :
    (⨆ b : Set.Iio α, g b) < stdΩ 1 := by
  haveI : Small.{0} (Set.Iio α) := small_Iio α
  let e : Set.Iio α ≃ Shrink.{0} (Set.Iio α) := equivShrink (Set.Iio α)
  have heq : (⨆ b : Set.Iio α, g b) = ⨆ b : Shrink.{0} (Set.Iio α), g (e.symm b) := by
    apply le_antisymm
    · refine ciSup_le' fun b => ?_
      have := Ordinal.le_iSup (fun b' : Shrink.{0} (Set.Iio α) => g (e.symm b')) (e b)
      simpa using this
    · refine ciSup_le' fun b => Ordinal.le_iSup g (e.symm b)
  rw [heq]
  apply Ordinal.iSup_lt_of_lt_cof
  · rw [stdLadder.cof_eq 0]
    have h1 : Cardinal.lift.{1} (#(Shrink.{0} (Set.Iio α))) = #(Set.Iio α) := by
      simp
    rw [Cardinal.mk_Iio_ordinal] at h1
    exact (Cardinal.lift_inj.1 h1).symm ▸ stdLadder.card_lt_of_lt hα
  · intro b
    exact hg (e.symm b)

theorem derivFamily_lt_stdΩ_one {ι : Type} (hι : #ι < (stdΩ 1).card)
    {f : ι → O → O} (hf : ∀ i x, x < stdΩ 1 → f i x < stdΩ 1)
    {α : O} (hα : α < stdΩ 1) : derivFamily f α < stdΩ 1 := by
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · rw [derivFamily_zero]
      exact nfpFamily_lt_stdΩ_one hι hf (stdLadder.pos 1)
    · rw [Order.succ_eq_add_one, derivFamily_add_one]
      have hβ : β < stdΩ 1 := (lt_add_one β).trans hα
      exact nfpFamily_lt_stdΩ_one hι hf (stdLadder.add_one_lt (ih β (lt_add_one β) hβ))
    · rw [derivFamily_limit _ hlim]
      exact iSup_Iio_lt_stdΩ_one hα fun ⟨β, hβ⟩ => ih β hβ (hβ.trans hα)

theorem veblen_lt_stdΩ_one {γ α : O} (hγ : γ < stdΩ 1) (hα : α < stdΩ 1) :
    veblen γ α < stdΩ 1 := by
  induction γ using Ordinal.lt_wf.induction generalizing α with
  | h γ ih =>
    rcases eq_or_ne γ 0 with rfl | hne
    · rw [veblen_zero_apply]
      exact opow_omega_lt_stdΩ_one hα
    · rw [veblen_of_ne_zero hne]
      haveI : Small.{0} (Set.Iio γ) := small_Iio γ
      let e : Set.Iio γ ≃ Shrink.{0} (Set.Iio γ) := equivShrink (Set.Iio γ)
      have hcard : #(Shrink.{0} (Set.Iio γ)) < (stdΩ 1).card := by
        have h1 : Cardinal.lift.{1} (#(Shrink.{0} (Set.Iio γ))) = #(Set.Iio γ) := by
          simp
        rw [Cardinal.mk_Iio_ordinal] at h1
        exact (Cardinal.lift_inj.1 h1).symm ▸ stdLadder.card_lt_of_lt hγ
      have hfn : derivFamily (fun i : Set.Iio γ => veblen i.1) α =
          derivFamily (fun i : Shrink.{0} (Set.Iio γ) => veblen (e.symm i).1) α := by
        have h1 : ∀ x, nfpFamily (fun i : Set.Iio γ => veblen i.1) x =
            nfpFamily (fun i : Shrink.{0} (Set.Iio γ) => veblen (e.symm i).1) x := by
          intro x
          apply le_antisymm
          · refine ciSup_le' fun l => ?_
            have hstep := Ordinal.le_iSup (fun l' : List (Shrink.{0} (Set.Iio γ)) =>
              List.foldr (fun i => veblen (e.symm i).1) x l') (l.map e)
            have hfold : List.foldr (fun i : Shrink.{0} (Set.Iio γ) => veblen (e.symm i).1) x (l.map e) =
                List.foldr (fun i : Set.Iio γ => veblen i.1) x l := by
              clear hstep
              induction l with
              | nil => rfl
              | cons a tl ihl =>
                dsimp only [List.map, List.foldr]
                rw [Equiv.symm_apply_apply, ihl]
            rwa [hfold] at hstep
          · refine ciSup_le' fun l => ?_
            have hstep := Ordinal.le_iSup (fun l' : List (Set.Iio γ) =>
              List.foldr (fun i => veblen i.1) x l') (l.map e.symm)
            have hfold : List.foldr (fun i : Set.Iio γ => veblen i.1) x (l.map e.symm) =
                List.foldr (fun i : Shrink.{0} (Set.Iio γ) => veblen (e.symm i).1) x l := by
              clear hstep
              induction l with
              | nil => rfl
              | cons a tl ihl =>
                dsimp only [List.map, List.foldr]
                rw [ihl]
            rwa [hfold] at hstep
        clear hα
        induction α using Ordinal.lt_wf.induction with
        | h α ihα =>
          rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
          · rw [derivFamily_zero, derivFamily_zero, h1]
          · rw [Order.succ_eq_add_one, derivFamily_add_one, derivFamily_add_one,
              ihα β (lt_add_one β), h1]
          · rw [derivFamily_limit _ hlim, derivFamily_limit _ hlim]
            congr 1; ext ⟨β, hβ⟩; exact ihα β hβ
      rw [hfn]
      exact derivFamily_lt_stdΩ_one hcard
        (fun i x hx => ih (e.symm i).1 (e.symm i).2 ((e.symm i).2.trans hγ) hx) hα

theorem veblen_le_veblen_left_local {a b : O} (h : a ≤ b) (c : O) : veblen a c ≤ veblen b c := by
  rcases h.lt_or_eq with hlt | rfl
  · exact (veblen_le_veblen_iff_right.2 (right_le_veblen b c)).trans_eq (veblen_veblen_of_lt hlt c)
  · exact le_rfl

theorem gamma0_lt_stdΩ_one : (Γ₀ : O) < stdΩ 1 := by
  rw [Ordinal.gamma_zero_eq_nfp]
  unfold nfp
  have hcard : #(PUnit.{1}) < (stdΩ 1).card := by
    simp
  exact nfpFamily_lt_stdΩ_one (ι := PUnit.{1}) hcard
    (fun _ x hx => veblen_lt_stdΩ_one hx (stdLadder.pos 1)) (stdLadder.pos 1)

theorem omega0_opow_gamma0_local : (ω : O) ^ (Γ₀ : O) = Γ₀ := by
  have hfix : veblen (Γ₀ : O) 0 = Γ₀ := Ordinal.veblen_gamma_zero 0
  have hpos : (0 : O) < Γ₀ := by
    rw [Ordinal.gamma_zero_eq_nfp]
    exact lt_nfp_iff.2 ⟨1, veblen_pos_all 0 0⟩
  simpa [hfix] using omega0_opow_veblen_of_pos hpos 0

theorem isSuccLimit_gamma0_local : Order.IsSuccLimit (Γ₀ : O) := by
  rw [← omega0_opow_gamma0_local]
  have hpos : (0 : O) < Γ₀ := by
    rw [Ordinal.gamma_zero_eq_nfp]
    exact lt_nfp_iff.2 ⟨1, veblen_pos_all 0 0⟩
  exact Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'

theorem omega0_lt_gamma0_local : (ω : O) < Γ₀ := by
  rw [Ordinal.gamma_zero_eq_nfp]
  have h1 : (ω : O) < veblen 1 0 := by
    have hω_le : (ω : O) ≤ veblen 1 0 := by
      have hfp := omega0_opow_veblen_of_pos zero_lt_one 0
      calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
        _ ≤ ω ^ veblen 1 0 := (isNormal_opow one_lt_omega0).monotone
            (Order.one_le_iff_pos.2 (veblen_pos_all 1 0))
        _ = veblen 1 0 := hfp
    have h1lt : (1 : O) < veblen 1 0 := one_lt_omega0.trans_le hω_le
    calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
      _ < ω ^ veblen 1 0 := (isNormal_opow one_lt_omega0).strictMono h1lt
      _ = veblen 1 0 := omega0_opow_veblen_of_pos zero_lt_one 0
  have hle : veblen 1 0 ≤ (fun α : O => veblen α 0)^[2] 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [veblen_zero_apply, opow_zero]
  exact lt_nfp_iff.2 ⟨2, h1.trans_le hle⟩

theorem veblen_lt_gamma0_of_lt {γ α : O} (hγ : γ < Γ₀) (hα : α < Γ₀) :
    veblen γ α < Γ₀ := by
  rw [Ordinal.gamma_zero_eq_nfp] at hγ hα ⊢
  obtain ⟨m, hm⟩ := lt_nfp_iff.1 hγ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hα
  let k := max m n
  have hmono : Monotone (fun i : ℕ => (fun ξ : O => veblen ξ 0)^[i] 0) :=
    monotone_nat_of_le_succ fun i => by
      rw [Function.iterate_succ_apply']
      exact left_le_veblen _ 0
  have hγk : γ < (fun ξ : O => veblen ξ 0)^[k] 0 := hm.trans_le (hmono (le_max_left m n))
  have hαk : α < (fun ξ : O => veblen ξ 0)^[k] 0 := hn.trans_le (hmono (le_max_right m n))
  refine lt_nfp_iff.2 ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  have h1 : α < veblen ((fun ξ : O => veblen ξ 0)^[k] 0) 0 :=
    hαk.trans_le (left_le_veblen _ 0)
  exact (veblen_lt_veblen_iff_right.2 h1).trans_eq (veblen_veblen_of_lt hγk 0)

/-! ### 2. Exact level-1 collapse `theta stdΩ 2 1` -/

theorem mul_nat_lt_of_principal_add {ξ a : O} (hP : IsPrincipal (· + ·) ξ)
    (ha : a < ξ) : ∀ n : ℕ, a * (n : O) < ξ
  | 0 => by simpa using (bot_le : (0 : O) ≤ a).trans_lt ha
  | n + 1 => by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact hP (mul_nat_lt_of_principal_add hP ha n) ha

theorem mul_omega_le_of_principal_add {ξ a : O} (hP : IsPrincipal (· + ·) ξ)
    (ha : a < ξ) : a * ω ≤ ξ := by
  rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
  intro b hb
  obtain ⟨n, rfl⟩ := lt_omega0.1 hb
  exact (mul_nat_lt_of_principal_add hP ha n).le

theorem isPrincipal_add_stdΩ1_mul_opow (η : O) :
    IsPrincipal (· + ·) (stdΩ 1 * ω ^ η) := by
  rcases eq_or_ne η 0 with rfl | hne
  · simpa using stdLadder.principal 1
  · have hgt : (1 : O) < ω ^ η := by
      have hpos : (0 : O) < η := pos_iff_ne_zero.2 hne
      simpa [opow_zero] using (isNormal_opow one_lt_omega0).strictMono hpos
    exact isPrincipal_add_mul_of_isPrincipal_add (stdΩ 1) hgt.ne' (isPrincipal_add_omega0_opow η)

theorem isPrincipal_add_stdΩ1_sq : IsPrincipal (· + ·) (stdΩ 1 * stdΩ 1) :=
  isPrincipal_add_mul_of_isPrincipal_add (stdΩ 1)
    (stdLadder.one_lt 0).ne' (stdLadder.principal 1)

/-- For every `η < Ω₁`, `ϑ²₁(η) = Ω₁ · ω^η`. -/
theorem theta_std_two_one_lt_Omega1 {η : O} (hη : η < stdΩ 1) :
    theta stdΩ 2 1 η = stdΩ 1 * ω ^ η := by
  induction η using Ordinal.lt_wf.induction with
  | h η ih =>
    have hlt2 : theta stdΩ 2 1 η < stdΩ 2 :=
      theta_lt_of_lt (by omega) stdLadder (hη.trans (stdLadder.lt_succ 1))
    apply le_antisymm
    · have hcand_lt : stdΩ 1 * ω ^ η < stdΩ 2 :=
        mul_lt_stdΩ_succ (stdLadder.lt_succ 1)
          ((opow_omega_lt_stdΩ_one hη).trans (stdLadder.lt_succ 1))
      refine theta_le_of_candidate (by omega) ⟨hcand_lt, fun x hx _ => ?_, Hull.lowΩ hη⟩
      have hclosed : ∀ y, C stdΩ 2 1 η (stdΩ 1 * ω ^ η) y → y < stdΩ 1 * ω ^ η := by
        intro y hy
        induction hy with
        | lowΩ h =>
          have h1 : (1 : O) ≤ ω ^ η := by
            simpa [opow_zero] using (isNormal_opow one_lt_omega0).monotone (bot_le : (0 : O) ≤ η)
          exact h.trans_le (by simpa using mul_le_mul_right h1 (stdΩ 1))
        | lowβ h => exact h
        | add _ _ ih1 ih2 => exact isPrincipal_add_stdΩ1_mul_opow η ih1 ih2
        | high hk hn _ _ _ => omega
        | @self ξ hξ _ _ =>
          rw [ih ξ hξ (hξ.trans hη)]
          exact mul_lt_mul_of_pos_left ((isNormal_opow one_lt_omega0).strictMono hξ)
            (stdLadder.pos 1)
      exact hclosed x hx
    · rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨ξ, rfl⟩ | hlim
      · rw [opow_zero, mul_one, theta_zero (by omega) stdLadder]
      · rw [Order.succ_eq_add_one] at hη ⊢
        have hξ : ξ < stdΩ 1 := (lt_add_one ξ).trans hη
        have hlt_ξ : theta stdΩ 2 1 ξ < stdΩ 2 :=
          theta_lt_of_lt (by omega) stdLadder (hξ.trans (stdLadder.lt_succ 1))
        have hstep : stdΩ 1 * ω ^ ξ < theta stdΩ 2 1 (ξ + 1) := by
          rw [← ih ξ (lt_add_one ξ) hξ]
          exact theta_lt_theta (by omega) (lt_add_one ξ) hlt2 (Hull.lowΩ hξ) hlt_ξ
        rw [opow_add, opow_one, ← mul_assoc]
        exact mul_omega_le_of_principal_add (theta_principal (by omega) stdLadder) hstep
      · have hnorm : Order.IsNormal (fun x : O => stdΩ 1 * ω ^ x) :=
          (isNormal_mul_right (stdLadder.pos 1)).comp (isNormal_opow (a := (ω : O)) one_lt_omega0)
        refine (Order.isNormal_iff.1 hnorm).2 η hlim _ fun ξ hξ => ?_
        have hξ1 : ξ < stdΩ 1 := hξ.trans hη
        have hlt_ξ : theta stdΩ 2 1 ξ < stdΩ 2 :=
          theta_lt_of_lt (by omega) stdLadder (hξ1.trans (stdLadder.lt_succ 1))
        rw [← ih ξ hξ hξ1]
        exact (theta_lt_theta (by omega) hξ hlt2 (Hull.lowΩ hξ1) hlt_ξ).le

/-- Lower bound for `ϑ²₁(ξ)` at every `ξ ≥ Ω₁`: `Ω₁² ≤ ϑ²₁(ξ)`. -/
theorem stdΩ1_sq_le_theta_std_two_one {ξ : O} (hξ : stdΩ 1 ≤ ξ) :
    stdΩ 1 * stdΩ 1 ≤ theta stdΩ 2 1 ξ := by
  rcases (theta_le (Ω := stdΩ) (n := 2) (m := 1) (by omega) (α := ξ)).lt_or_eq with hlt | heq
  · have hlim : Order.IsSuccLimit (stdΩ 1) := by
      rw [← stdLadder.card_ord 0]
      exact Cardinal.isSuccLimit_ord (stdLadder.regular 0).aleph0_le
    rw [mul_le_iff_of_isSuccLimit hlim]
    intro ζ hζ
    have hlt_ζ : theta stdΩ 2 1 ζ < stdΩ 2 :=
      theta_lt_of_lt (by omega) stdLadder (hζ.trans (stdLadder.lt_succ 1))
    have hstep : stdΩ 1 * ω ^ ζ < theta stdΩ 2 1 ξ := by
      rw [← theta_std_two_one_lt_Omega1 hζ]
      exact theta_lt_theta (by omega) (hζ.trans_le hξ) hlt (Hull.lowΩ hζ) hlt_ζ
    exact (mul_le_mul_right (Ordinal.right_le_opow ζ one_lt_omega0) (stdΩ 1)).trans hstep.le
  · rw [heq]
    exact (mul_lt_stdΩ_succ (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)).le

/-- Exact value `ϑ²₁(Ω₁) = Ω₁²`. -/
theorem theta_std_two_one_Omega1 : theta stdΩ 2 1 (stdΩ 1) = stdΩ 1 * stdΩ 1 := by
  apply le_antisymm
  · have hcand_lt : stdΩ 1 * stdΩ 1 < stdΩ 2 :=
      mul_lt_stdΩ_succ (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)
    have hΩ1_lt_sq : stdΩ 1 < stdΩ 1 * stdΩ 1 := by
      simpa using mul_lt_mul_of_pos_left (stdLadder.one_lt 0) (stdLadder.pos 1)
    refine theta_le_of_candidate (by omega)
      ⟨hcand_lt, fun x hx _ => ?_, Hull.lowβ hΩ1_lt_sq⟩
    have hclosed : ∀ y, C stdΩ 2 1 (stdΩ 1) (stdΩ 1 * stdΩ 1) y → y < stdΩ 1 * stdΩ 1 := by
      intro y hy
      induction hy with
      | lowΩ h => exact h.trans hΩ1_lt_sq
      | lowβ h => exact h
      | add _ _ ih1 ih2 => exact isPrincipal_add_stdΩ1_sq ih1 ih2
      | high hk hn _ _ _ => omega
      | @self ξ hξ _ _ =>
        rw [theta_std_two_one_lt_Omega1 hξ]
        exact mul_lt_mul_of_pos_left (opow_omega_lt_stdΩ_one hξ) (stdLadder.pos 1)
    exact hclosed x hx
  · exact stdΩ1_sq_le_theta_std_two_one le_rfl

theorem theta_std_two_one_lt_sq_iff {ξ : O} :
    theta stdΩ 2 1 ξ < stdΩ 1 * stdΩ 1 ↔ ξ < stdΩ 1 := by
  constructor
  · intro h
    by_contra hge
    have hle : stdΩ 1 * stdΩ 1 ≤ theta stdΩ 2 1 ξ := stdΩ1_sq_le_theta_std_two_one (not_lt.1 hge)
    exact not_lt_of_ge hle h
  · intro h
    rw [theta_std_two_one_lt_Omega1 h]
    exact mul_lt_mul_of_pos_left (opow_omega_lt_stdΩ_one h) (stdLadder.pos 1)

/-! ### 3. Exact `Hull` membership for `Ω₁ · γ` and binary Veblen shift -/

theorem hull_stdΩ1_mul {α β γ : O} (hβ : β < stdΩ 1) (hγ : γ < β) :
    C stdΩ 2 0 α β (stdΩ 1 * γ) := by
  induction γ using Ordinal.lt_wf.induction with
  | h γ ih =>
    rcases eq_or_ne γ 0 with rfl | hne
    · rw [mul_zero]; exact Hull.zero_mem stdLadder
    · let e := Ordinal.log ω γ
      have he_le : ω ^ e ≤ γ := Ordinal.opow_log_le_self ω hne
      have he_lt_β : e < β :=
        (Ordinal.right_le_opow e one_lt_omega0).trans_lt (he_le.trans_lt hγ)
      have he_lt_Ω1 : e < stdΩ 1 := he_lt_β.trans hβ
      let r := γ - ω ^ e
      have hdecomp : ω ^ e + r = γ := Ordinal.add_sub_cancel_of_le he_le
      have hr_lt : r < γ := by
        by_contra hge
        have hle_step : ω ^ e + γ ≤ γ :=
          (add_le_add le_rfl (not_lt.1 hge)).trans_eq hdecomp
        have hnat : ∀ n : ℕ, ω ^ e * (n : O) ≤ γ := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            push_cast
            have hcomm : ((n : O) + 1) = 1 + (n : O) := by
              exact_mod_cast Nat.add_comm n 1
            rw [hcomm, mul_add, mul_one]
            exact (add_le_add le_rfl ihn).trans hle_step
        have hω : ω ^ e * ω ≤ γ := by
          rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
          intro a ha
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
          exact hnat n
        have hlt_succ : γ < ω ^ e * ω := by
          simpa [opow_add, opow_one] using Ordinal.lt_opow_succ_log_self one_lt_omega0 γ
        exact hlt_succ.not_ge hω
      have hterm : C stdΩ 2 0 α β (stdΩ 1 * ω ^ e) := by
        rw [← theta_std_two_one_lt_Omega1 he_lt_Ω1]
        exact Hull.high (by omega) (by omega)
          (he_lt_Ω1.trans ((stdLadder.lt_succ 1).trans (stdLadder.lt_succ 2)))
          (Hull.lowβ he_lt_β)
      have hrest : C stdΩ 2 0 α β (stdΩ 1 * r) := ih r hr_lt (hr_lt.trans hγ)
      rw [← hdecomp, mul_add]
      exact Hull.add hterm hrest

/-- Fixed points of `veblen γ` plus finite offsets. -/
def isVeblenFixAddNat (γ α : O) : Prop :=
  ∃ ξ, veblen γ ξ = ξ ∧ ∃ k : ℕ, α = ξ + k

/-- Exact shift for `theta stdΩ 2 0 (stdΩ 1 * γ + α) = veblen γ (veblenShift γ α)`. -/
noncomputable def veblenShift (γ α : O) : O :=
  if isVeblenFixAddNat γ α then α + 1 else α

theorem le_veblenShift (γ α : O) : α ≤ veblenShift γ α := by
  unfold veblenShift
  split_ifs
  · exact (lt_add_one α).le
  · exact le_rfl

theorem veblenShift_le_add_one (γ α : O) : veblenShift γ α ≤ α + 1 := by
  unfold veblenShift
  split_ifs
  · exact le_rfl
  · exact (lt_add_one α).le

theorem isSuccLimit_of_veblen_fix {γ ξ : O} (hfix : veblen γ ξ = ξ) :
    Order.IsSuccLimit ξ := by
  have hP : IsPrincipal (· + ·) ξ := by
    rw [← hfix]
    rcases eq_or_ne γ 0 with rfl | hne
    · rw [veblen_zero_apply]; exact isPrincipal_add_omega0_opow ξ
    · rw [← omega0_opow_veblen_of_pos (pos_iff_ne_zero.2 hne) ξ]
      exact isPrincipal_add_omega0_opow _
  have h1 : (1 : O) < ξ := by
    have hpos : (0 : O) < ξ := by rw [← hfix]; exact veblen_pos_all γ ξ
    refine (Order.one_le_iff_pos.2 hpos).lt_of_ne ?_
    intro h
    have h1eq : veblen γ 1 = 1 := by simpa [← h] using hfix
    have hge : (ω : O) ≤ veblen γ 1 := by
      have := veblen_le_veblen_left_local (bot_le : (0 : O) ≤ γ) 1
      simpa [veblen_zero_apply] using this
    exact (one_lt_omega0.trans_le hge).ne h1eq.symm
  refine ⟨by rw [not_isMin_iff]; exact ⟨0, zero_lt_one.trans h1⟩, fun b hb => ?_⟩
  have hsucc : b + 1 < ξ := hP hb.lt h1
  have hcov : Order.succ b = ξ := hb.succ_eq
  rw [Order.succ_eq_add_one] at hcov
  exact hsucc.ne hcov

theorem not_isSuccLimit_add_one (a : O) : ¬ Order.IsSuccLimit (a + 1) := by
  intro h
  have hcov : a ⋖ a + 1 := by
    rw [← Order.succ_eq_add_one]
    exact Order.covBy_succ a
  exact h.2 a hcov

theorem veblenShift_add_one (γ α : O) : veblenShift γ (α + 1) = veblenShift γ α + 1 := by
  by_cases h : isVeblenFixAddNat γ α
  · obtain ⟨ξ, hfix, k, rfl⟩ := h
    have h1 : isVeblenFixAddNat γ (ξ + k) := ⟨ξ, hfix, k, rfl⟩
    have h2 : isVeblenFixAddNat γ (ξ + k + 1) :=
      ⟨ξ, hfix, k + 1, by push_cast; rw [add_assoc]⟩
    simp [veblenShift, h1, h2]
  · have h' : ¬ isVeblenFixAddNat γ (α + 1) := by
      rintro ⟨ξ, hfix, k, hk⟩
      cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at hk
        have hlim := isSuccLimit_of_veblen_fix hfix
        rw [← hk] at hlim
        exact not_isSuccLimit_add_one α hlim
      | succ k =>
        push_cast at hk
        rw [← add_assoc] at hk
        have heq : α = ξ + k := (Ordinal.add_right_cancel 1).1 (by simpa using hk)
        exact h ⟨ξ, hfix, k, heq⟩
    simp [veblenShift, h, h']

theorem veblenShift_strictMono (γ : O) : StrictMono (veblenShift γ) := by
  intro α β hαβ
  by_cases hα : isVeblenFixAddNat γ α
  · obtain ⟨ξ, hfix, k, rfl⟩ := hα
    have h1 : isVeblenFixAddNat γ (ξ + k) := ⟨ξ, hfix, k, rfl⟩
    by_cases hstep : ξ + k + 1 < β
    · have hsh : veblenShift γ (ξ + k) = ξ + k + 1 := by simp [veblenShift, h1]
      rw [hsh]
      exact hstep.trans_le (le_veblenShift γ β)
    · have hβ : β = ξ + k + 1 := le_antisymm (not_lt.1 hstep) (Order.add_one_le_of_lt hαβ)
      subst hβ
      rw [veblenShift_add_one]
      exact lt_add_one _
  · simp only [veblenShift, hα, if_false]
    exact hαβ.trans_le (le_veblenShift γ β)

theorem lt_veblen_veblenShift (γ α : O) : α < veblen γ (veblenShift γ α) := by
  by_cases hlt : α < veblen γ α
  · exact hlt.trans_le (veblen_le_veblen_iff_right.2 (le_veblenShift γ α))
  · have hfix : veblen γ α = α := le_antisymm (not_lt.1 hlt) (right_le_veblen γ α)
    have h1 : isVeblenFixAddNat γ α := ⟨α, hfix, 0, by simp⟩
    have hsh : veblenShift γ α = α + 1 := by simp [veblenShift, h1]
    rw [hsh]
    calc α = veblen γ α := hfix.symm
      _ < veblen γ (α + 1) := veblen_lt_veblen_iff_right.2 (lt_add_one α)

theorem veblenShift_zero (γ : O) : veblenShift γ 0 = 0 := by
  have h : ¬ isVeblenFixAddNat γ 0 := by
    rintro ⟨ξ, hfix, k, hk⟩
    have hpos : (0 : O) < ξ := by rw [← hfix]; exact veblen_pos_all γ ξ
    have hle : ξ ≤ 0 := by rw [hk]; exact le_self_add
    exact hpos.not_ge hle
  simp [veblenShift, h]

theorem veblenShift_lt_of_isSuccLimit {γ α L : O} (hL : Order.IsSuccLimit L) (hα : α < L) :
    veblenShift γ α < L :=
  (veblenShift_le_add_one γ α).trans_lt (hL.add_one_lt hα)

theorem veblenShift_lt_stdΩ_one {γ α : O} (hα : α < stdΩ 1) : veblenShift γ α < stdΩ 1 :=
  (veblenShift_le_add_one γ α).trans_lt (stdLadder.add_one_lt hα)


/-! ### 4. Exact binary Veblen formula `ϑ²₀(Ω₁ · γ + α) = φ(γ, veblenShift γ α)` -/

theorem isPrincipal_add_veblen (γ α : O) : IsPrincipal (· + ·) (veblen γ α) := by
  rcases eq_or_ne γ 0 with rfl | hne
  · rw [veblen_zero_apply]; exact isPrincipal_add_omega0_opow α
  · rw [← omega0_opow_veblen_of_pos (pos_iff_ne_zero.2 hne) α]
    exact isPrincipal_add_omega0_opow _

theorem isSuccLimit_veblen_of_pos {γ : O} (hγ : (0 : O) < γ) (α : O) :
    Order.IsSuccLimit (veblen γ α) := by
  rw [← omega0_opow_veblen_of_pos hγ α]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos_all γ α).ne'

theorem veblen_lt_of_lt_left {q γ η r : O} (hq : q < γ) (hr : r < veblen γ η) :
    veblen q r < veblen γ η :=
  (veblen_lt_veblen_iff_right.2 hr).trans_eq (veblen_veblen_of_lt hq η)

theorem veblen_zero_le_of_closed {γ T : O} (hγ : (0 : O) < γ) (hT : (0 : O) < T)
    (hclosed : ∀ δ < γ, ∀ β < T, veblen δ β < T) : veblen γ 0 ≤ T := by
  by_contra hlt
  have hTlt : T < veblen γ 0 := lt_of_not_ge hlt
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨γ', rfl⟩ | hlim
  · exact (lt_irrefl 0 hγ).elim
  · rw [Order.succ_eq_add_one] at hTlt hclosed
    rcases veblen_succ_split γ' 0 T hTlt with ⟨k, hk⟩ | ⟨ν, hν, _⟩
    · have hiter : ∀ n : ℕ, (veblen γ')^[n] 0 < T := by
        intro n
        induction n with
        | zero => exact hT
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed γ' (lt_add_one γ') _ ih
      exact (hiter k).not_gt hk
    · exact (not_lt_of_ge (bot_le : (0 : O) ≤ ν) hν).elim
  · rcases veblen_limit_split hlim 0 T hTlt with ⟨ξ, hξ, hTξ⟩ | ⟨ν, hν, _⟩
    · exact (hclosed ξ hξ 0 hT).not_gt hTξ
    · exact (not_lt_of_ge (bot_le : (0 : O) ≤ ν) hν).elim

theorem veblen_add_one_le_of_closed {γ η T : O} (hγ : (0 : O) < γ)
    (hTlim : Order.IsSuccLimit T) (hη : veblen γ η < T)
    (hclosed : ∀ δ < γ, ∀ β < T, veblen δ β < T) : veblen γ (η + 1) ≤ T := by
  by_contra hlt
  have hTlt : T < veblen γ (η + 1) := lt_of_not_ge hlt
  have hTpos : (0 : O) < T := (veblen_pos_all γ η).trans hη
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨γ', rfl⟩ | hlim
  · exact (lt_irrefl 0 hγ).elim
  · rw [Order.succ_eq_add_one] at hTlt hη hclosed
    rcases veblen_succ_split γ' (η + 1) T hTlt with ⟨k, hk⟩ | ⟨ν, hν, k, hk⟩
    · have hiter : ∀ n : ℕ, (veblen γ')^[n] 0 < T := by
        intro n
        induction n with
        | zero => exact hTpos
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed γ' (lt_add_one γ') _ ih
      exact (hiter k).not_gt hk
    · have hνle : ν ≤ η := Order.lt_add_one_iff.1 hν
      have hbase : veblen (γ' + 1) ν + 1 < T :=
        hTlim.add_one_lt ((veblen_le_veblen_iff_right.2 hνle).trans_lt hη)
      have hiter : ∀ n : ℕ, (veblen γ')^[n] (veblen (γ' + 1) ν + 1) < T := by
        intro n
        induction n with
        | zero => exact hbase
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed γ' (lt_add_one γ') _ ih
      exact (hiter k).not_gt hk
  · rcases veblen_limit_split hlim (η + 1) T hTlt with ⟨ξ, hξ, hTξ⟩ | ⟨ν, hν, ξ, hξ, hTξ⟩
    · exact (hclosed ξ hξ 0 hTpos).not_gt hTξ
    · have hνle : ν ≤ η := Order.lt_add_one_iff.1 hν
      have hbase : veblen γ ν + 1 < T :=
        hTlim.add_one_lt ((veblen_le_veblen_iff_right.2 hνle).trans_lt hη)
      exact (hclosed ξ hξ _ hbase).not_gt hTξ

theorem lt_veblen_zero_of_lt_gamma0 {γ : O} (hγ : γ < Γ₀) : γ < veblen γ 0 := by
  by_contra hge
  have hfix : veblen γ 0 = γ := le_antisymm (not_lt.1 hge) (left_le_veblen γ 0)
  have hiter_le : ∀ n : ℕ, (fun a => veblen a 0)^[n] 0 ≤ γ := by
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (veblen_le_veblen_left_local ih 0).trans_eq hfix
  rw [Ordinal.gamma_zero_eq_nfp] at hγ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hγ
  exact (hiter_le n).not_gt hn

/-- Exact quotient-and-remainder invariant below `Ω₁²`. -/
def DivModLt (B x : O) : Prop :=
  x < stdΩ 1 * stdΩ 1 → x / stdΩ 1 < B ∧ x % stdΩ 1 < B

theorem divModLt_of_lt {B x : O} (hB : B < stdΩ 1) (hx : x < B) : DivModLt B x := by
  intro _
  have hx1 : x < stdΩ 1 := hx.trans hB
  refine ⟨?_, ?_⟩
  · rw [Ordinal.div_eq_zero_of_lt hx1]
    exact (bot_le : (0 : O) ≤ x).trans_lt hx
  · rw [Ordinal.mod_eq_of_lt hx1]
    exact hx

theorem add_stdΩ_one_eq_self {a : O} (ha : a < stdΩ 1) : a + stdΩ 1 = stdΩ 1 := by
  apply le_antisymm _ le_add_self
  have hlim : Order.IsSuccLimit (stdΩ 1) := by
    rw [← stdLadder.card_ord 0]
    exact Cardinal.isSuccLimit_ord (stdLadder.regular 0).aleph0_le
  have hnorm : Order.IsNormal (fun x => a + x) := isNormal_add_right a
  have hP : IsPrincipal (· + ·) (stdΩ 1) := by
    rw [← stdLadder.card_ord 0]
    exact isPrincipal_add_ord (stdLadder.regular 0).aleph0_le
  exact (Order.isNormal_iff.1 hnorm).2 (stdΩ 1) hlim (stdΩ 1)
    fun b hb => (hP ha hb).le

theorem divModLt_add {B x y : O} (hB : B < stdΩ 1) (hP : IsPrincipal (· + ·) B)
    (hx : DivModLt B x) (hy : DivModLt B y) : DivModLt B (x + y) := by
  intro hxy
  have hxlt : x < stdΩ 1 * stdΩ 1 := le_self_add.trans_lt hxy
  have hylt : y < stdΩ 1 * stdΩ 1 := le_add_self.trans_lt hxy
  obtain ⟨hq1, hr1⟩ := hx hxlt
  obtain ⟨hq2, hr2⟩ := hy hylt
  have hdecomp_x : stdΩ 1 * (x / stdΩ 1) + x % stdΩ 1 = x := Ordinal.div_add_mod x (stdΩ 1)
  have hdecomp_y : stdΩ 1 * (y / stdΩ 1) + y % stdΩ 1 = y := Ordinal.div_add_mod y (stdΩ 1)
  rcases eq_or_ne (y / stdΩ 1) 0 with hq2z | hq2ne
  · have hy_eq : y = y % stdΩ 1 := by
      have h := hdecomp_y.symm
      rw [hq2z, mul_zero, zero_add] at h
      exact h
    have hxy_eq : x + y = stdΩ 1 * (x / stdΩ 1) + (x % stdΩ 1 + y % stdΩ 1) := by
      calc x + y = (stdΩ 1 * (x / stdΩ 1) + x % stdΩ 1) + y % stdΩ 1 := by
            rw [hdecomp_x, ← hy_eq]
        _ = stdΩ 1 * (x / stdΩ 1) + (x % stdΩ 1 + y % stdΩ 1) := add_assoc _ _ _
    have hrem_lt_B : x % stdΩ 1 + y % stdΩ 1 < B := hP hr1 hr2
    have hrem_lt : x % stdΩ 1 + y % stdΩ 1 < stdΩ 1 := hrem_lt_B.trans hB
    rw [hxy_eq]
    refine ⟨?_, ?_⟩
    · rw [Ordinal.mul_add_div _ (stdLadder.pos 1).ne', Ordinal.div_eq_zero_of_lt hrem_lt, add_zero]
      exact hq1
    · rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrem_lt]
      exact hrem_lt_B
  · have hq2pos : (0 : O) < y / stdΩ 1 := pos_iff_ne_zero.2 hq2ne
    have h1le : (1 : O) ≤ y / stdΩ 1 := Order.one_le_iff_pos.2 hq2pos
    have hr1_abs : x % stdΩ 1 + stdΩ 1 * (y / stdΩ 1) = stdΩ 1 * (y / stdΩ 1) := by
      have hsplit : (1 : O) + (y / stdΩ 1 - 1) = y / stdΩ 1 := Ordinal.add_sub_cancel_of_le h1le
      have hr1_add : x % stdΩ 1 + stdΩ 1 = stdΩ 1 := add_stdΩ_one_eq_self (hr1.trans hB)
      rw [← hsplit, mul_add, mul_one, ← add_assoc, hr1_add]
    have hxy_eq : x + y = stdΩ 1 * (x / stdΩ 1 + y / stdΩ 1) + y % stdΩ 1 := by
      calc x + y = (stdΩ 1 * (x / stdΩ 1) + x % stdΩ 1) + (stdΩ 1 * (y / stdΩ 1) + y % stdΩ 1) := by
            rw [hdecomp_x, hdecomp_y]
        _ = stdΩ 1 * (x / stdΩ 1) + (x % stdΩ 1 + stdΩ 1 * (y / stdΩ 1)) + y % stdΩ 1 := by
            simp only [add_assoc]
        _ = stdΩ 1 * (x / stdΩ 1) + stdΩ 1 * (y / stdΩ 1) + y % stdΩ 1 := by
            rw [hr1_abs]
        _ = stdΩ 1 * (x / stdΩ 1 + y / stdΩ 1) + y % stdΩ 1 := by
            rw [mul_add]
    have hq_lt_B : x / stdΩ 1 + y / stdΩ 1 < B := hP hq1 hq2
    have hr2_lt : y % stdΩ 1 < stdΩ 1 := hr2.trans hB
    rw [hxy_eq]
    refine ⟨?_, ?_⟩
    · rw [Ordinal.mul_add_div _ (stdLadder.pos 1).ne', Ordinal.div_eq_zero_of_lt hr2_lt, add_zero]
      exact hq_lt_B
    · rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr2_lt]
      exact hr2

theorem divModLt_of_hull_closed {A B : O} (hB : B < stdΩ 1) (hBpos : (0 : O) < B)
    (hP : IsPrincipal (· + ·) B) (hPow : ∀ ξ < B, ω ^ ξ < B)
    (hSelf : ∀ ξ < A, DivModLt B ξ → theta stdΩ 2 0 ξ < B) :
    ∀ x, C stdΩ 2 0 A B x → DivModLt B x := by
  intro x hx
  induction hx with
  | @lowΩ ξ h =>
    have hξ0 : ξ = 0 := by
      rw [stdΩ_zero] at h
      exact Order.lt_one_iff.1 h
    subst hξ0
    exact divModLt_of_lt hB hBpos
  | @lowβ ξ h => exact divModLt_of_lt hB h
  | add _ _ ih1 ih2 => exact divModLt_add hB hP ih1 ih2
  | @high k ξ hk hn _ _ ih =>
    have hk1 : k = 1 := by omega
    subst hk1
    intro hlt
    have hξ1 : ξ < stdΩ 1 := theta_std_two_one_lt_sq_iff.1 hlt
    have hξ_sq : ξ < stdΩ 1 * stdΩ 1 :=
      hξ1.trans (by simpa using mul_lt_mul_of_pos_left (stdLadder.one_lt 0) (stdLadder.pos 1))
    have hξB : ξ < B := by
      have := (ih hξ_sq).2
      rwa [Ordinal.mod_eq_of_lt hξ1] at this
    rw [theta_std_two_one_lt_Omega1 hξ1]
    refine ⟨?_, ?_⟩
    · have h0 : (0 : O) < stdΩ 1 := stdLadder.pos 1
      have hdiv : (stdΩ 1 * ω ^ ξ + 0) / stdΩ 1 = ω ^ ξ := by
        rw [Ordinal.mul_add_div _ (stdLadder.pos 1).ne', Ordinal.div_eq_zero_of_lt h0, add_zero]
      rw [add_zero] at hdiv
      rw [hdiv]
      exact hPow ξ hξB
    · have hmod : (stdΩ 1 * ω ^ ξ + 0) % stdΩ 1 = 0 := by
        rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (stdLadder.pos 1)]
      rw [add_zero] at hmod
      rw [hmod]
      exact hBpos
  | @self ξ hξ _ ih =>
    exact divModLt_of_lt hB (hSelf ξ hξ ih)

/-- Any `Ω₁ · γ + α` with `γ, α < Ω₁` is collapsed below `Ω₁` by `ϑ²₀`. -/
theorem theta_std_two_zero_lt_Omega1_of_mul_add {γ α : O}
    (hγ : γ < stdΩ 1) (hα : α < stdΩ 1) :
    theta stdΩ 2 0 (stdΩ 1 * γ + α) < stdΩ 1 := by
  let β₀ := max γ α + 1
  have hβ₀ : β₀ < stdΩ 1 := stdLadder.add_one_lt (max_lt hγ hα)
  refine theta_lt_of_mem_zero (by omega) stdLadder ⟨β₀, hβ₀, ?_⟩
  have hγβ : γ < β₀ := (le_max_left γ α).trans_lt (lt_add_one _)
  have hαβ : α < β₀ := (le_max_right γ α).trans_lt (lt_add_one _)
  exact Hull.add (hull_stdΩ1_mul hβ₀ hγβ) (Hull.lowβ hαβ)

/-- Exact binary Veblen formula for level-2 `ϑ²₀`:
    for every `γ < Γ₀` and `α < Ω₁`, `ϑ²₀(Ω₁ · γ + α) = φ(γ, veblenShift γ α)`. -/
theorem theta_std_two_zero_veblen :
    ∀ γ, γ < Γ₀ → ∀ α, α < stdΩ 1 →
      theta stdΩ 2 0 (stdΩ 1 * γ + α) = veblen γ (veblenShift γ α) := by
  intro γ
  induction γ using Ordinal.lt_wf.induction with
  | h γ ihγ =>
    intro hγ α
    induction α using Ordinal.lt_wf.induction with
    | h α ihα =>
      intro hα
      have hγΩ1 : γ < stdΩ 1 := hγ.trans gamma0_lt_stdΩ_one
      have harg_lt_sq : stdΩ 1 * γ + α < stdΩ 1 * stdΩ 1 := by
        have h1 : stdΩ 1 * γ + α < stdΩ 1 * (γ + 1) := by
          rw [mul_add, mul_one]
          exact (isNormal_add_right _).strictMono hα
        exact h1.trans (mul_lt_mul_of_pos_left (stdLadder.add_one_lt hγΩ1) (stdLadder.pos 1))
      have hTlt1 : theta stdΩ 2 0 (stdΩ 1 * γ + α) < stdΩ 1 :=
        theta_std_two_zero_lt_Omega1_of_mul_add hγΩ1 hα
      let B := veblen γ (veblenShift γ α)
      have hB_lt_Ω1 : B < stdΩ 1 := by
        change veblen γ (veblenShift γ α) < stdΩ 1
        exact veblen_lt_stdΩ_one hγΩ1 (veblenShift_lt_stdΩ_one hα)
      -- Upper bound: `theta stdΩ 2 0 (stdΩ 1 * γ + α) ≤ B`.
      have hUpper : theta stdΩ 2 0 (stdΩ 1 * γ + α) ≤ B := by
        have hmem_arg : C stdΩ 2 0 (stdΩ 1 * γ + α) B (stdΩ 1 * γ + α) := by
          have hγB : γ < B :=
            (lt_veblen_zero_of_lt_gamma0 hγ).trans_le (veblen_le_veblen_iff_right.2 bot_le)
          have hαB : α < B := lt_veblen_veblenShift γ α
          exact Hull.add (hull_stdΩ1_mul hB_lt_Ω1 hγB) (Hull.lowβ hαB)
        refine theta_le_of_candidate (by omega) ⟨hB_lt_Ω1, fun x hx hx1 => ?_, hmem_arg⟩
        rcases eq_or_ne γ 0 with rfl | hγne
        · -- `γ = 0`: any `x < Ω₁` in `C` never uses `high` (which outputs `≥ Ω₁`).
          have hcl0 : ∀ y, C stdΩ 2 0 (stdΩ 1 * 0 + α) B y → y < stdΩ 1 → y < B := by
            intro y hy
            induction hy with
            | @lowΩ ξ h =>
              intro _
              rw [stdΩ_zero] at h
              exact (Order.lt_one_iff.1 h ▸ veblen_pos_all 0 _)
            | lowβ h => intro _; exact h
            | add _ _ ih1 ih2 =>
              intro hsum
              have h1 : _ < stdΩ 1 := le_self_add.trans_lt hsum
              have h2 : _ < stdΩ 1 := le_add_self.trans_lt hsum
              exact isPrincipal_add_veblen 0 _ (ih1 h1) (ih2 h2)
            | @high k ξ hk hn _ _ _ =>
              intro hlt
              have hk1 : k = 1 := by omega
              subst hk1
              exact (hlt.not_ge (Omega_le_theta (by omega) stdLadder)).elim
            | @self ξ hξ _ ih =>
              intro _
              rw [mul_zero, zero_add] at hξ
              have hξ' : ξ < α := hξ
              have heq := ihα ξ hξ' (hξ'.trans hα)
              rw [mul_zero, zero_add] at heq
              rw [heq]
              exact veblen_lt_veblen_iff_right.2 (veblenShift_strictMono 0 hξ')
          exact hcl0 x hx hx1
        · -- `γ > 0`: `B` is an epsilon number, so `DivModLt B` is preserved by all `Hull` constructors.
          have hγpos : (0 : O) < γ := pos_iff_ne_zero.2 hγne
          have hPow : ∀ ξ < B, ω ^ ξ < B := by
            intro ξ hξ
            calc ω ^ ξ < ω ^ B := (isNormal_opow one_lt_omega0).strictMono hξ
              _ = B := omega0_opow_veblen_of_pos hγpos _
          have hSelf : ∀ ξ < stdΩ 1 * γ + α, DivModLt B ξ → theta stdΩ 2 0 ξ < B := by
            intro ξ hξ hdm
            have hξ_sq : ξ < stdΩ 1 * stdΩ 1 := hξ.trans harg_lt_sq
            obtain ⟨hqB, hrB⟩ := hdm hξ_sq
            set q := ξ / stdΩ 1
            set r := ξ % stdΩ 1
            have hdecomp : stdΩ 1 * q + r = ξ := Ordinal.div_add_mod ξ (stdΩ 1)
            have hrΩ1 : r < stdΩ 1 := Ordinal.mod_lt ξ (stdLadder.pos 1).ne'
            have hq_le : q ≤ γ := by
              by_contra hgt
              have hle1 : γ + 1 ≤ q := Order.add_one_le_of_lt (lt_of_not_ge hgt)
              have hge : stdΩ 1 * γ + α < stdΩ 1 * q + r := by
                have h1 : stdΩ 1 * γ + α < stdΩ 1 * (γ + 1) := by
                  rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hα
                exact h1.trans_le ((mul_le_mul_right hle1 (stdΩ 1)).trans le_self_add)
              rw [hdecomp] at hge
              exact hξ.not_gt hge
            rcases hq_le.lt_or_eq with hqlt | hqeq
            · rw [← hdecomp, ihγ q hqlt (hqlt.trans hγ) r hrΩ1]
              have hrsh : veblenShift q r < B :=
                veblenShift_lt_of_isSuccLimit (isSuccLimit_veblen_of_pos hγpos _) hrB
              exact veblen_lt_of_lt_left hqlt hrsh
            · rw [hqeq] at hdecomp
              have hrα : r < α := by
                rw [← hdecomp] at hξ
                exact lt_of_add_lt_add_left hξ
              rw [← hdecomp, ihα r hrα hrΩ1]
              exact veblen_lt_veblen_iff_right.2 (veblenShift_strictMono γ hrα)
          have hdm := divModLt_of_hull_closed hB_lt_Ω1 (veblen_pos_all γ _)
            (isPrincipal_add_veblen γ _) hPow hSelf x hx
          have hx_sq : x < stdΩ 1 * stdΩ 1 :=
            hx1.trans (by simpa using mul_lt_mul_of_pos_left (stdLadder.one_lt 0) (stdLadder.pos 1))
          have := (hdm hx_sq).2
          rwa [Ordinal.mod_eq_of_lt hx1] at this
      -- Lower bound: `B ≤ T`.
      set T := theta stdΩ 2 0 (stdΩ 1 * γ + α) with hTdef
      have hTpos : (0 : O) < T := by
        have h1 : (1 : O) ≤ T := by
          rw [hTdef, ← stdΩ_zero]
          exact Omega_le_theta (by omega) stdLadder
        exact zero_lt_one.trans_le h1
      -- Helper: any `δ < γ` with `δ < T` and `β < T` gives `veblen δ β < T`.
      have hStep_lt_gamma : ∀ δ < γ, δ < T → ∀ β < T, veblen δ β < T := by
        intro δ hδ hδT β hβT
        have hβΩ1 : β < stdΩ 1 := hβT.trans hTlt1
        have hlt_arg : stdΩ 1 * δ + β < stdΩ 1 * γ + α := by
          have h1 : stdΩ 1 * δ + β < stdΩ 1 * (δ + 1) := by
            rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hβΩ1
          have h2 : stdΩ 1 * (δ + 1) ≤ stdΩ 1 * γ :=
            mul_le_mul_right (Order.add_one_le_of_lt hδ) (stdΩ 1)
          exact h1.trans_le (h2.trans le_self_add)
        have hmem : C stdΩ 2 0 (stdΩ 1 * γ + α) T (stdΩ 1 * δ + β) :=
          Hull.add (hull_stdΩ1_mul hTlt1 hδT) (Hull.lowβ hβT)
        have hltT : theta stdΩ 2 0 (stdΩ 1 * δ + β) < T :=
          theta_lt_theta (by omega) hlt_arg hTlt1 hmem
            (theta_std_two_zero_lt_Omega1_of_mul_add (hδ.trans hγΩ1) hβΩ1)
        rw [ihγ δ hδ (hδ.trans hγ) β hβΩ1] at hltT
        exact (veblen_le_veblen_iff_right.2 (le_veblenShift δ β)).trans_lt hltT
      -- Show `∀ δ ≤ γ, δ < T` by transfinite induction on `δ`.
      have hle_lt_T : ∀ δ, δ ≤ γ → δ < T := by
        intro δ
        induction δ using Ordinal.lt_wf.induction with
        | h δ ihδ =>
          intro hδγ
          rcases eq_or_ne δ 0 with rfl | hδne
          · exact hTpos
          · have hδpos : (0 : O) < δ := pos_iff_ne_zero.2 hδne
            have hclosed_δ : ∀ δ' < δ, ∀ β < T, veblen δ' β < T := fun δ' hδ' =>
              hStep_lt_gamma δ' (hδ'.trans_le hδγ) (ihδ δ' hδ' (hδ'.le.trans hδγ))
            have hveb_le : veblen δ 0 ≤ T := veblen_zero_le_of_closed hδpos hTpos hclosed_δ
            exact (lt_veblen_zero_of_lt_gamma0 (hδγ.trans_lt hγ)).trans_le hveb_le
      have hγT : γ < T := hle_lt_T γ le_rfl
      have hClosed_gamma : ∀ δ < γ, ∀ β < T, veblen δ β < T :=
        fun δ hδ => hStep_lt_gamma δ hδ (hle_lt_T δ hδ.le)
      -- Helper: if `α' < α` and `α' < T`, then `veblen γ (veblenShift γ α') < T`.
      have hStep_alpha : ∀ α' < α, α' < T → veblen γ (veblenShift γ α') < T := by
        intro α' hα' hα'T
        have hlt_arg : stdΩ 1 * γ + α' < stdΩ 1 * γ + α := (isNormal_add_right _).strictMono hα'
        have hmem : C stdΩ 2 0 (stdΩ 1 * γ + α) T (stdΩ 1 * γ + α') :=
          Hull.add (hull_stdΩ1_mul hTlt1 hγT) (Hull.lowβ hα'T)
        have hltT : theta stdΩ 2 0 (stdΩ 1 * γ + α') < T :=
          theta_lt_theta (by omega) hlt_arg hTlt1 hmem
            (theta_std_two_zero_lt_Omega1_of_mul_add hγΩ1 (hα'.trans hα))
        rwa [ihα α' hα' (hα'.trans hα)] at hltT
      -- Helper: `T` cannot be a fixed point of `veblen γ` with `T ≤ α`.
      have hNoFix : T ≤ α → veblen γ T ≠ T := by
        intro hTle hTfix
        have hTpow : ∀ ξ < T, ω ^ ξ < T := by
          intro ξ hξ
          calc ω ^ ξ < ω ^ T := (isNormal_opow one_lt_omega0).strictMono hξ
            _ ≤ veblen γ T := by
              rw [← veblen_zero_apply]
              exact veblen_le_veblen_left_local bot_le T
            _ = T := hTfix
        have hTlim : Order.IsSuccLimit T := isSuccLimit_of_veblen_fix hTfix
        have hSelfT : ∀ ξ < stdΩ 1 * γ + α, DivModLt T ξ → theta stdΩ 2 0 ξ < T := by
          intro ξ hξ hdm
          have hξ_sq : ξ < stdΩ 1 * stdΩ 1 := hξ.trans harg_lt_sq
          obtain ⟨hqT, hrT⟩ := hdm hξ_sq
          set q := ξ / stdΩ 1
          set r := ξ % stdΩ 1
          have hdecomp : stdΩ 1 * q + r = ξ := Ordinal.div_add_mod ξ (stdΩ 1)
          have hrΩ1 : r < stdΩ 1 := Ordinal.mod_lt ξ (stdLadder.pos 1).ne'
          have hq_le : q ≤ γ := by
            by_contra hgt
            have hle1 : γ + 1 ≤ q := Order.add_one_le_of_lt (lt_of_not_ge hgt)
            have hge : stdΩ 1 * γ + α < stdΩ 1 * q + r := by
              have h1 : stdΩ 1 * γ + α < stdΩ 1 * (γ + 1) := by
                rw [mul_add, mul_one]; exact (isNormal_add_right _).strictMono hα
              exact h1.trans_le ((mul_le_mul_right hle1 (stdΩ 1)).trans le_self_add)
            rw [hdecomp] at hge
            exact hξ.not_gt hge
          rcases hq_le.lt_or_eq with hqlt | hqeq
          · rw [← hdecomp, ihγ q hqlt (hqlt.trans hγ) r hrΩ1]
            have hrsh : veblenShift q r < T := veblenShift_lt_of_isSuccLimit hTlim hrT
            have := veblen_lt_of_lt_left hqlt (hrsh.trans_eq hTfix.symm)
            rwa [hTfix] at this
          · rw [hqeq] at hdecomp
            have hrα : r < α := hrT.trans_le hTle
            rw [← hdecomp, ihα r hrα hrΩ1]
            have hrsh : veblenShift γ r < T := veblenShift_lt_of_isSuccLimit hTlim hrT
            exact (veblen_lt_veblen_iff_right.2 hrsh).trans_eq hTfix
        have hdmT := divModLt_of_hull_closed hTlt1 hTpos (theta_principal (by omega) stdLadder)
          hTpow hSelfT (stdΩ 1 * γ + α) (self_mem (by omega) hTlt1)
        have hrem : (stdΩ 1 * γ + α) % stdΩ 1 < T := (hdmT harg_lt_sq).2
        rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hα] at hrem
        exact hrem.not_ge hTle
      -- Show `∀ ξ < α, ξ < T` by induction on `ξ`.
      have hlt_alpha_T : ∀ ξ, ξ < α → ξ < T := by
        intro ξ
        induction ξ using Ordinal.lt_wf.induction with
        | h ξ ihξ =>
          intro hξα
          rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨ζ, rfl⟩ | hlim
          · exact hTpos
          · rw [Order.succ_eq_add_one] at hξα ⊢
            have hζα : ζ < α := (lt_add_one ζ).trans hξα
            have hζT : ζ < T := ihξ ζ (lt_add_one ζ) hζα
            have hstep : veblen γ (veblenShift γ ζ) < T := hStep_alpha ζ hζα hζT
            exact (Order.add_one_le_of_lt (lt_veblen_veblenShift γ ζ)).trans_lt hstep
          · have hle : ξ ≤ T := by
              by_contra hgt
              have hTltξ : T < ξ := lt_of_not_ge hgt
              exact (ihξ T hTltξ (hTltξ.trans hξα)).false
            rcases hle.lt_or_eq with hlt | heq
            · exact hlt
            · exfalso
              have hTfix : veblen γ T = T := by
                apply le_antisymm _ (right_le_veblen γ T)
                rw [← heq]
                refine (Order.isNormal_iff.1 (isNormal_veblen γ)).2 ξ hlim ξ fun ζ hζ => ?_
                have hζα : ζ < α := hζ.trans hξα
                have hζT : ζ < T := ihξ ζ hζ hζα
                have hstep := hStep_alpha ζ hζα hζT
                rw [← heq] at hstep
                exact ((veblen_le_veblen_iff_right.2 (le_veblenShift γ ζ)).trans_lt hstep).le
              exact hNoFix (heq ▸ hξα.le) hTfix
      -- Now deduce `B = veblen γ (veblenShift γ α) ≤ T`.
      have hStep_succ : ∀ η, veblen γ η < T → veblen γ (η + 1) ≤ T := by
        intro η hη
        rcases eq_or_ne γ 0 with rfl | hγne
        · rw [veblen_zero_apply] at hη ⊢
          rw [opow_add, opow_one]
          exact mul_omega_le_of_principal_add (theta_principal (by omega) stdLadder) hη
        · have hγpos : (0 : O) < γ := pos_iff_ne_zero.2 hγne
          have hTlim : Order.IsSuccLimit T := by
            have h1T : (1 : O) < T := by
              have hge : (ω : O) ≤ veblen γ η := by
                have := (veblen_le_veblen_left_local (Order.one_le_iff_pos.2 hγpos) 0).trans
                  (veblen_le_veblen_iff_right.2 (bot_le : (0 : O) ≤ η))
                have hω1 : (ω : O) ≤ veblen 1 0 := by
                  have h0 : (0 : O) < veblen 1 0 := veblen_pos_all 1 0
                  have hfp : ω ^ veblen 1 0 = veblen 1 0 := omega0_opow_veblen_of_pos zero_lt_one 0
                  calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
                    _ ≤ ω ^ veblen 1 0 := (isNormal_opow one_lt_omega0).monotone
                        (Order.one_le_iff_pos.2 h0)
                    _ = veblen 1 0 := hfp
                exact hω1.trans this
              exact (one_lt_omega0.trans_le hge).trans hη
            refine ⟨by rw [not_isMin_iff]; exact ⟨0, hTpos⟩, fun b hb => ?_⟩
            have hsucc : b + 1 < T := theta_principal (by omega) stdLadder hb.lt h1T
            have hcov : Order.succ b = T := hb.succ_eq
            rw [Order.succ_eq_add_one] at hcov
            exact hsucc.ne hcov
          exact veblen_add_one_le_of_closed hγpos hTlim hη hClosed_gamma
      have hLower : B ≤ T := by
        change veblen γ (veblenShift γ α) ≤ T
        rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨α', rfl⟩ | hlim
        · rw [veblenShift_zero]
          rcases eq_or_ne γ 0 with rfl | hγne
          · rw [veblen_zero_apply, opow_zero, hTdef, ← stdΩ_zero]
            exact Omega_le_theta (by omega) stdLadder
          · exact veblen_zero_le_of_closed (pos_iff_ne_zero.2 hγne) hTpos hClosed_gamma
        · rw [Order.succ_eq_add_one] at hα hStep_alpha hlt_alpha_T ⊢
          rw [veblenShift_add_one]
          have hα'T : α' < T := hlt_alpha_T α' (lt_add_one α')
          exact hStep_succ (veblenShift γ α') (hStep_alpha α' (lt_add_one α') hα'T)
        · have hle_α : veblen γ α ≤ T := by
            refine (Order.isNormal_iff.1 (isNormal_veblen γ)).2 α hlim T fun α' hα' => ?_
            have hstep := hStep_alpha α' hα' (hlt_alpha_T α' hα')
            exact ((veblen_le_veblen_iff_right.2 (le_veblenShift γ α')).trans_lt hstep).le
          by_cases hsh : isVeblenFixAddNat γ α
          · obtain ⟨ξ, hfix, k, hk⟩ := hsh
            cases k with
            | zero =>
              simp only [Nat.cast_zero, add_zero] at hk
              have hfixα : veblen γ α = α := by rwa [← hk] at hfix
              have hshift_eq : veblenShift γ α = α + 1 := by
                simp [veblenShift, isVeblenFixAddNat]
                exact ⟨α, hfixα, 0, by simp⟩
              rw [hshift_eq]
              have hlt_T : veblen γ α < T := by
                rcases hle_α.lt_or_eq with hlt | heq
                · exact hlt
                · exfalso
                  have hTα : T = α := heq.symm.trans hfixα
                  exact hNoFix hTα.le (by rw [hTα]; exact hfixα)
              exact hStep_succ α hlt_T
            | succ k =>
              exfalso
              push_cast at hk
              rw [← add_assoc] at hk
              rw [hk] at hlim
              exact not_isSuccLimit_add_one (ξ + k) hlim
          · have hshift_eq : veblenShift γ α = α := by simp [veblenShift, hsh]
            rw [hshift_eq]
            exact hle_α
      exact le_antisymm hUpper hLower

/-- Clean corollary at multiples of `Ω₁`: `ϑ²₀(Ω₁ · γ) = φ(γ, 0)` for all `γ < Γ₀`. -/
theorem theta_std_two_zero_mul {γ : O} (hγ : γ < Γ₀) :
    theta stdΩ 2 0 (stdΩ 1 * γ) = veblen γ 0 := by
  have h := theta_std_two_zero_veblen γ hγ 0 (stdLadder.pos 1)
  simpa [add_zero, veblenShift_zero] using h

/-- Concrete specialization: `ϑ²₀(Ω₁ · 2) = φ(2, 0)`. -/
theorem theta_std_two_zero_mul_two :
    theta stdΩ 2 0 (stdΩ 1 * 2) = veblen 2 0 :=
  theta_std_two_zero_mul ((Ordinal.natCast_lt_omega0 2).trans omega0_lt_gamma0_local)

/-- Concrete specialization: `ϑ²₀(Ω₁ · ω) = φ(ω, 0)`. -/
theorem theta_std_two_zero_mul_omega :
    theta stdΩ 2 0 (stdΩ 1 * ω) = veblen ω 0 :=
  theta_std_two_zero_mul omega0_lt_gamma0_local

/-- Exact formula `veblen 1 α = ε_ α`. -/
theorem veblen_one_eq_epsilon (α : O) : veblen 1 α = ε_ α := by
  rw [← zero_add (1 : O), veblen_add_one, veblen_zero]
  exact (Ordinal.epsilon_eq_deriv α).symm

/-- Exact epsilon-number formula below `φ(2, 0)`: `ϑ²₀(Ω₁ + α) = ε_α` for all `α < φ(2, 0)`. -/
theorem theta_std_two_zero_Omega1_add_lt_phi20 {α : O} (hα : α < veblen 2 0) :
    theta stdΩ 2 0 (stdΩ 1 + α) = ε_ α := by
  have h1Γ : (1 : O) < Γ₀ := one_lt_omega0.trans omega0_lt_gamma0_local
  have h2Γ : (2 : O) < Γ₀ := (Ordinal.natCast_lt_omega0 2).trans omega0_lt_gamma0_local
  have h0Γ : (0 : O) < Γ₀ := zero_lt_one.trans h1Γ
  have hαΩ1 : α < stdΩ 1 :=
    (hα.trans (veblen_lt_gamma0_of_lt h2Γ h0Γ)).trans gamma0_lt_stdΩ_one
  have hno : ¬ isVeblenFixAddNat 1 α := by
    rintro ⟨ξ, hfix, k, rfl⟩
    have hge : veblen 2 0 ≤ ξ := by
      have h2eq : (2 : O) = 1 + 1 := by norm_num
      rw [h2eq]
      by_contra hlt
      rcases veblen_succ_split 1 0 ξ (lt_of_not_ge hlt) with ⟨n, hn⟩ | ⟨ν, hν, _⟩
      · have hle : ∀ m : ℕ, (veblen 1)^[m] 0 ≤ ξ := by
          intro m
          induction m with
          | zero => exact bot_le
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact (veblen_le_veblen_iff_right.2 ihm).trans_eq hfix
        exact (hle n).not_gt hn
      · exact (not_lt_of_ge (bot_le : (0 : O) ≤ ν) hν).elim
    exact (hge.trans le_self_add).not_gt hα
  have hsh : veblenShift 1 α = α := by simp [veblenShift, hno]
  have h := theta_std_two_zero_veblen 1 h1Γ α hαΩ1
  rw [mul_one, hsh, veblen_one_eq_epsilon] at h
  exact h

/-! ### 5. Exact Feferman–Schütte collapse `Θ²₂(0) = ϑ²₀(Ω₁²) = Γ₀` and `HEIGHT` bridge -/

/-- `Ω₁² ∈ C²₀(0, 0)`, hence `ϑ²₀(Ω₁²) < Ω₁`. -/
theorem theta_std_two_zero_Omega1_sq_lt_Omega1 :
    theta stdΩ 2 0 (stdΩ 1 * stdΩ 1) < stdΩ 1 := by
  refine theta_lt_of_mem_zero (by omega) stdLadder ⟨0, stdLadder.pos 1, ?_⟩
  have h0 : C stdΩ 2 0 0 0 0 := Hull.zero_mem stdLadder
  have hΩ1 : C stdΩ 2 0 0 0 (stdΩ 1) := by
    have hhigh := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (k := 1)
      (α := 0) (β := 0) (by omega) (by omega) (stdLadder.pos 3) h0
    rw [theta_zero (Ω := stdΩ) (n := 2) (m := 1) (by omega) stdLadder] at hhigh
    exact hhigh
  have hsq : C stdΩ 2 0 0 0 (theta stdΩ 2 1 (stdΩ 1)) :=
    Hull.high (by omega) (by omega)
      ((stdLadder.lt_succ 1).trans (stdLadder.lt_succ 2)) hΩ1
  rwa [theta_std_two_one_Omega1] at hsq

/-- `ϑ²₀(Ω₁²) = Γ₀`. -/
theorem theta_std_two_zero_Omega1_sq :
    theta stdΩ 2 0 (stdΩ 1 * stdΩ 1) = Γ₀ := by
  have hΓ_lt_Ω1 : Γ₀ < stdΩ 1 := gamma0_lt_stdΩ_one
  have hΓ_pos : (0 : O) < Γ₀ := (zero_lt_one.trans one_lt_omega0).trans omega0_lt_gamma0_local
  have hΓ_pow : ∀ ξ < Γ₀, ω ^ ξ < Γ₀ := by
    intro ξ hξ
    calc ω ^ ξ < ω ^ Γ₀ := (isNormal_opow one_lt_omega0).strictMono hξ
      _ = Γ₀ := omega0_opow_gamma0_local
  have hΓ_principal : IsPrincipal (· + ·) Γ₀ := by
    rw [← omega0_opow_gamma0_local]; exact isPrincipal_add_omega0_opow Γ₀
  have hΓ_lim : Order.IsSuccLimit Γ₀ := isSuccLimit_gamma0_local
  apply le_antisymm
  · -- Upper bound: `theta stdΩ 2 0 (Ω₁²) ≤ Γ₀`.
    have hmem_sq : C stdΩ 2 0 (stdΩ 1 * stdΩ 1) Γ₀ (stdΩ 1 * stdΩ 1) := by
      have h0 : C stdΩ 2 0 (stdΩ 1 * stdΩ 1) Γ₀ 0 := Hull.zero_mem stdLadder
      have hΩ1_mem : C stdΩ 2 0 (stdΩ 1 * stdΩ 1) Γ₀ (stdΩ 1) := by
        have hhigh := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (k := 1)
          (α := stdΩ 1 * stdΩ 1) (β := Γ₀) (by omega) (by omega) (stdLadder.pos 3) h0
        rw [theta_zero (Ω := stdΩ) (n := 2) (m := 1) (by omega) stdLadder] at hhigh
        exact hhigh
      have hsq : C stdΩ 2 0 (stdΩ 1 * stdΩ 1) Γ₀ (theta stdΩ 2 1 (stdΩ 1)) :=
        Hull.high (by omega) (by omega)
          ((stdLadder.lt_succ 1).trans (stdLadder.lt_succ 2)) hΩ1_mem
      rwa [theta_std_two_one_Omega1] at hsq
    refine theta_le_of_candidate (by omega) ⟨hΓ_lt_Ω1, fun x hx hx1 => ?_, hmem_sq⟩
    have hSelfΓ : ∀ ξ < stdΩ 1 * stdΩ 1, DivModLt Γ₀ ξ → theta stdΩ 2 0 ξ < Γ₀ := by
      intro ξ hξ hdm
      obtain ⟨hqΓ, hrΓ⟩ := hdm hξ
      set q := ξ / stdΩ 1
      set r := ξ % stdΩ 1
      have hdecomp : stdΩ 1 * q + r = ξ := Ordinal.div_add_mod ξ (stdΩ 1)
      have hrΩ1 : r < stdΩ 1 := Ordinal.mod_lt ξ (stdLadder.pos 1).ne'
      rw [← hdecomp, theta_std_two_zero_veblen q hqΓ r hrΩ1]
      exact veblen_lt_gamma0_of_lt hqΓ (veblenShift_lt_of_isSuccLimit hΓ_lim hrΓ)
    have hdm := divModLt_of_hull_closed hΓ_lt_Ω1 hΓ_pos hΓ_principal hΓ_pow hSelfΓ x hx
    have hx_sq : x < stdΩ 1 * stdΩ 1 :=
      hx1.trans (by simpa using mul_lt_mul_of_pos_left (stdLadder.one_lt 0) (stdLadder.pos 1))
    have := (hdm hx_sq).2
    rwa [Ordinal.mod_eq_of_lt hx1] at this
  · -- Lower bound: `Γ₀ ≤ theta stdΩ 2 0 (Ω₁²)`.
    set T := theta stdΩ 2 0 (stdΩ 1 * stdΩ 1) with hTdef
    have hTlt1 : T < stdΩ 1 := theta_std_two_zero_Omega1_sq_lt_Omega1
    have hTpos : (0 : O) < T := by
      have h1 : (1 : O) ≤ T := by
        rw [hTdef, ← stdΩ_zero]
        exact Omega_le_theta (by omega) stdLadder
      exact zero_lt_one.trans_le h1
    have hiter_lt_Γ : ∀ n : ℕ, (fun a => veblen a 0)^[n] 0 < Γ₀ := by
      intro n
      induction n with
      | zero => exact hΓ_pos
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact veblen_lt_gamma0_of_lt ih hΓ_pos
    have hiter_lt_T : ∀ n : ℕ, (fun a => veblen a 0)^[n] 0 < T := by
      intro n
      induction n with
      | zero => exact hTpos
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set g := (fun a => veblen a 0)^[n] 0
        have hgΓ : g < Γ₀ := hiter_lt_Γ n
        have hgΩ1 : g < stdΩ 1 := hgΓ.trans hΓ_lt_Ω1
        have hlt_sq : stdΩ 1 * g < stdΩ 1 * stdΩ 1 :=
          mul_lt_mul_of_pos_left hgΩ1 (stdLadder.pos 1)
        have hmem : C stdΩ 2 0 (stdΩ 1 * stdΩ 1) T (stdΩ 1 * g) :=
          hull_stdΩ1_mul hTlt1 ih
        have hltT : theta stdΩ 2 0 (stdΩ 1 * g) < T := by
          have harg_lt : theta stdΩ 2 0 (stdΩ 1 * g) < stdΩ 1 := by
            simpa [add_zero] using theta_std_two_zero_lt_Omega1_of_mul_add hgΩ1 (stdLadder.pos 1)
          exact theta_lt_theta (by omega) hlt_sq hTlt1 hmem harg_lt
        rwa [theta_std_two_zero_mul hgΓ] at hltT
    rw [Ordinal.gamma_zero_eq_nfp]
    by_contra hlt
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 (lt_of_not_ge hlt)
    exact (hiter_lt_T n).not_gt hn

/-- Exact collapse `bigTheta stdΩ 2 2 0 = Γ₀`. -/
theorem bigTheta_std_two_two_zero_eq_gamma0 :
    bigTheta stdΩ 2 2 0 = Γ₀ := by
  have h1 : bigTheta stdΩ 2 2 0 = theta stdΩ 2 0 (bigTheta stdΩ 2 2 1) :=
    bigTheta_of_lt (Ω := stdΩ) (n := 2) (k := 2) (j := 0) (by omega)
  have h2 : bigTheta stdΩ 2 2 1 = (theta stdΩ 2 1)^[2] 0 :=
    bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)
  rw [h1, h2]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [theta_zero (by omega) stdLadder, theta_std_two_one_Omega1, theta_std_two_zero_Omega1_sq]

/-- Unconditional `HEIGHT` milestone: `Θ²₂(0) = Γ₀ < coreBound`. -/
theorem bigTheta_std_two_two_zero_lt_coreBound :
    bigTheta stdΩ 2 2 0 < coreBound := by
  rw [bigTheta_std_two_two_zero_eq_gamma0]
  exact gamma0_lt_unmarkedOrderType.trans_le unmarkedOrderType_le_coreBound

/-- Strict placement below `oneInf stdΩ`: `Θ²₂(0) < oneInf stdΩ`. -/
theorem bigTheta_std_two_two_zero_lt_oneInf :
    bigTheta stdΩ 2 2 0 < oneInf stdΩ := by
  have hsq_lt_Ω2 : stdΩ 1 * stdΩ 1 < stdΩ 2 :=
    mul_lt_stdΩ_succ (stdLadder.lt_succ 1) (stdLadder.lt_succ 1)
  have hstep : bigTheta stdΩ 2 2 0 < bigTheta stdΩ 2 3 0 := by
    have h02 : bigTheta stdΩ 2 2 0 = theta stdΩ 2 0 (bigTheta stdΩ 2 2 1) :=
      bigTheta_of_lt (Ω := stdΩ) (n := 2) (k := 2) (j := 0) (by omega)
    have h03 : bigTheta stdΩ 2 3 0 = theta stdΩ 2 0 (bigTheta stdΩ 2 3 1) :=
      bigTheta_of_lt (Ω := stdΩ) (n := 2) (k := 3) (j := 0) (by omega)
    have h12 : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
      rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [theta_zero (by omega) stdLadder, theta_std_two_one_Omega1]
    have h13 : bigTheta stdΩ 2 3 1 = theta stdΩ 2 1 (stdΩ 1 * stdΩ 1) := by
      rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 3) (j := 1) (by omega)]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [theta_zero (by omega) stdLadder, theta_std_two_one_Omega1]
    have hlt_arg : stdΩ 1 * stdΩ 1 < theta stdΩ 2 1 (stdΩ 1 * stdΩ 1) :=
      lt_theta (by omega) stdLadder hsq_lt_Ω2
    rw [h02, h03, h12, h13]
    have hT3_lt : theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1)) < stdΩ 1 := by
      refine theta_lt_of_mem_zero (by omega) stdLadder ⟨0, stdLadder.pos 1, ?_⟩
      have h0 : C stdΩ 2 0 0 0 0 := Hull.zero_mem stdLadder
      have hΩ1 : C stdΩ 2 0 0 0 (stdΩ 1) := by
        have hhigh := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (k := 1)
          (α := 0) (β := 0) (by omega) (by omega) (stdLadder.pos 3) h0
        rw [theta_zero (Ω := stdΩ) (n := 2) (m := 1) (by omega) stdLadder] at hhigh
        exact hhigh
      have hsq : C stdΩ 2 0 0 0 (stdΩ 1 * stdΩ 1) := by
        have hhigh := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (k := 1)
          (α := 0) (β := 0) (by omega) (by omega)
          ((stdLadder.lt_succ 1).trans (stdLadder.lt_succ 2)) hΩ1
        rwa [theta_std_two_one_Omega1] at hhigh
      exact Hull.high (by omega) (by omega) (hsq_lt_Ω2.trans (stdLadder.lt_succ 2)) hsq
    have hmem : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))
        (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))) (stdΩ 1 * stdΩ 1) := by
      have h0 : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))
          (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))) 0 := Hull.zero_mem stdLadder
      have hΩ1_mem : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))
          (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))) (stdΩ 1) := by
        have hhigh := Hull.high (Ω := stdΩ) (n := 2) (m := 0) (k := 1)
          (α := theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))
          (β := theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1)))
          (by omega) (by omega) (stdLadder.pos 3) h0
        rw [theta_zero (Ω := stdΩ) (n := 2) (m := 1) (by omega) stdLadder] at hhigh
        exact hhigh
      have hsq : C stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))
          (theta stdΩ 2 0 (theta stdΩ 2 1 (stdΩ 1 * stdΩ 1))) (theta stdΩ 2 1 (stdΩ 1)) :=
        Hull.high (by omega) (by omega)
          ((stdLadder.lt_succ 1).trans (stdLadder.lt_succ 2)) hΩ1_mem
      rwa [theta_std_two_one_Omega1] at hsq
    exact theta_lt_theta (by omega) hlt_arg hT3_lt hmem theta_std_two_zero_Omega1_sq_lt_Omega1
  have hle_sup : bigTheta stdΩ 2 3 0 ≤ thetaSup stdΩ 2 0 :=
    le_ciSup Ordinal.bddAbove_of_small 3
  have hle_inf : thetaSup stdΩ 2 0 ≤ oneInf stdΩ :=
    le_ciSup Ordinal.bddAbove_of_small 1
  exact hstep.trans_le (hle_sup.trans hle_inf)

/-! ### 6. `< ε₀` sanity checks via `R1Calculator` (`by decide`) -/

section R1SanityChecks

open R1Calculator

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd nOne.1 1 (.oadd .zero 1 .zero), by decide⟩

/-- `R1Calculator` verification of `endpoint` and `intervalCheck` below `ε₀`. -/
theorem r1_sanity_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem r1_sanity_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1_sanity_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1_sanity_interval_one_one : intervalCheck nOne nOne = true := by decide
theorem r1_sanity_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide

end R1SanityChecks

end LogicUnity.CrossRepo.HeightThetaGammaZero

#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_one_lt_Omega1
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_one_Omega1
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_veblen
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_mul
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_mul_two
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_mul_omega
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_Omega1_add_lt_phi20
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.theta_std_two_zero_Omega1_sq
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.bigTheta_std_two_two_zero_eq_gamma0
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightThetaGammaZero.bigTheta_std_two_two_zero_lt_oneInf
